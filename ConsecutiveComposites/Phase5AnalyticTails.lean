module

public import ConsecutiveComposites.Phase45Assembly

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Phase-5 Analytic Tails (`Phase5AnalyticTails.lean`, ZERO External Compute Certificates)

Uses ONLY `lemmaW_b_analytic`, `inner_primes_le_sieve`, `lemmaK_a_collisions`/`lemmaK_b`,
and `AtomicLiteratureHyp` (specifically `dusart_2010_thm6_9` + `montgomery_vaughan_1973`)
to push the pure-analytic tail cutoff down from `100,000` to:
- `k ≥ 3,200` for all `l ≥ 5` (`odd_ge5_analytic_ge_3200`)
- `k ≥ 4,200` for cubes `l = 3` (`cube_analytic_ge_4200`)
- `k ≥ 18,500` for fourth powers `l = 4` (`fourth_analytic_ge_18500`)

Also proves the two exact `l ≥ 5` collision budgets needed for `Phase5SizeBoundDischarge`:
- `collisionCount_le_34_four_primes_ge5` (`|S| = 4`, `R ≤ 34`)
- `collisionCount_le_78_five_primes_ge5` (`|S| = 5`, `R ≤ 78`)
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. Universal `l ≥ 5` Collision Budgets (`|S| = 4 -> R ≤ 34`, `|S| = 5 -> R ≤ 78`) -/

private theorem choose4_mul_24 (J : ℕ) :
    J.choose 4 * 24 = J * (J - 1) * (J - 2) * (J - 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose J 4
  have hfac : Nat.factorial 4 = 24 := by decide
  rw [hfac, mul_comm] at h
  rw [← h]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  ring

private theorem choose5_mul_120 (J : ℕ) :
    J.choose 5 * 120 = J * (J - 1) * (J - 2) * (J - 3) * (J - 4) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose J 5
  have hfac : Nat.factorial 5 = 120 := by decide
  rw [hfac, mul_comm] at h
  rw [← h]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  ring

private theorem l1BallCount_mono_N_local {J N1 N2 : ℕ} (hN : N1 ≤ N2) :
    l1BallCount J N1 ≤ l1BallCount J N2 := by
  unfold l1BallCount
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose i hN))

private theorem choose4_18 : (18 : ℕ).choose 4 = 3060 := by decide

private theorem l1BallCount_18_gt_odd_ge5 {l : ℕ} (hl : 5 ≤ l) (hodd : Odd l) :
    l ^ 4 < l1BallCount ((l - 1) / 2) 18 := by
  rcases hodd with ⟨J, rfl⟩
  have hJ_eq : (2 * J + 1 - 1) / 2 = J := by omega
  rw [hJ_eq]
  have hJ2 : 2 ≤ J := by omega
  by_cases hJ4 : J ≤ 4
  · interval_cases J <;> decide
  · have hJ5 : 5 ≤ J := by omega
    have hterm : 2 ^ 4 * (18 : ℕ).choose 4 * J.choose 4 ≤ l1BallCount J 18 := by
      unfold l1BallCount
      exact Finset.single_le_sum (f := fun i => 2 ^ i * (18 : ℕ).choose i * J.choose i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hJ_lb : (J - 3) ^ 4 ≤ J.choose 4 * 24 := by
      rw [choose4_mul_24]
      have h1 : J - 3 ≤ J := by omega
      have h2 : J - 3 ≤ J - 1 := by omega
      have h3 : J - 3 ≤ J - 2 := by omega
      have hp : (J - 3) ^ 4 = (J - 3) * (J - 3) * (J - 3) * (J - 3) := by ring
      rw [hp]; gcongr
    have hl_le : 2 * J + 1 ≤ 6 * (J - 3) := by omega
    have hl4_le : (2 * J + 1) ^ 4 ≤ 1296 * (J - 3) ^ 4 := by
      have h1 : (2 * J + 1) ^ 4 ≤ (6 * (J - 3)) ^ 4 := Nat.pow_le_pow_left hl_le 4
      have h2 : (6 * (J - 3)) ^ 4 = 1296 * (J - 3) ^ 4 := by ring
      omega
    have hpos : 0 < (J - 3) ^ 4 := pow_pos (by omega) 4
    have hmul_lt : 24 * (2 * J + 1) ^ 4 < 24 * (2 ^ 4 * (18 : ℕ).choose 4 * J.choose 4) := by
      rw [choose4_18]
      calc
        24 * (2 * J + 1) ^ 4 ≤ 24 * (1296 * (J - 3) ^ 4) := Nat.mul_le_mul_left _ hl4_le
        _ = (24 * 1296) * (J - 3) ^ 4 := by ring
        _ < (2 ^ 4 * 3060) * (J - 3) ^ 4 := Nat.mul_lt_mul_of_pos_right (by decide) hpos
        _ ≤ (2 ^ 4 * 3060) * (J.choose 4 * 24) := Nat.mul_le_mul_left _ hJ_lb
        _ = 24 * (2 ^ 4 * 3060 * J.choose 4) := by ring
    have hlt_term : (2 * J + 1) ^ 4 < 2 ^ 4 * (18 : ℕ).choose 4 * J.choose 4 :=
      Nat.lt_of_mul_lt_mul_left hmul_lt
    omega

/-- **4-Prime Collision Budget for ALL odd `l ≥ 5` (`collisionCount_le_34_four_primes_ge5`)**:
For every odd `l ≥ 5` and any `4`-element subset `S`, `collisionCount l M (primesBelowFinset k \ S) ≤ 34`. -/
theorem collisionCount_le_34_four_primes_ge5 {l k m : ℕ} [NeZero l] {M S : Finset ℕ}
    (hl : 5 ≤ l) (hodd : Odd l) (hk : 2 ≤ k) (hm : k ^ l < m) (hS : S.card = 4)
    (hM_win : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hM_rough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p) :
    collisionCount l M (primesBelowFinset k \ S) ≤ 34 := by
  have hex := exists_disjoint_sameType_pairs l M (primesBelowFinset k \ S)
  dsimp only at hex
  rcases hex with ⟨hR_le, x, y, hxM, hyM, htau, hx_inj, hy_inj, hxy_disj⟩
  let N' := ∑ τ : (primesBelowFinset k \ S : Finset ℕ) → ZMod l,
    (typeFiber l M (primesBelowFinset k \ S) τ).card / 2
  have hball : l1BallCount ((l - 1) / 2) N' ≤ l ^ 4 := by
    have h := lemmaK_b (S := S) (by omega) hk hm hM_win hM_rough x y hxM hyM htau hx_inj hy_inj hxy_disj
    rwa [hS] at h
  have hN'_lt : N' < 18 := by
    by_contra hge
    have hle := l1BallCount_mono_N_local (J := (l - 1) / 2) (by omega : 18 ≤ N')
    have hgt := l1BallCount_18_gt_odd_ge5 hl hodd
    omega
  omega

private theorem choose5_40 : (40 : ℕ).choose 5 = 658008 :=
  Nat.eq_of_mul_eq_mul_right (by decide : 0 < 120) (by rw [choose5_mul_120])

private theorem l1BallCount_40_gt_odd_ge5 {l : ℕ} (hl : 5 ≤ l) (hodd : Odd l) :
    l ^ 5 < l1BallCount ((l - 1) / 2) 40 := by
  rcases hodd with ⟨J, rfl⟩
  have hJ_eq : (2 * J + 1 - 1) / 2 = J := by omega
  rw [hJ_eq]
  have hJ2 : 2 ≤ J := by omega
  by_cases hJ4 : J ≤ 4
  · interval_cases J <;> decide
  · have hJ5 : 5 ≤ J := by omega
    have hterm : 2 ^ 5 * (40 : ℕ).choose 5 * J.choose 5 ≤ l1BallCount J 40 := by
      unfold l1BallCount
      exact Finset.single_le_sum (f := fun i => 2 ^ i * (40 : ℕ).choose i * J.choose i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hJ_lb : (J - 4) ^ 5 ≤ J.choose 5 * 120 := by
      rw [choose5_mul_120]
      have h1 : J - 4 ≤ J := by omega
      have h2 : J - 4 ≤ J - 1 := by omega
      have h3 : J - 4 ≤ J - 2 := by omega
      have h4 : J - 4 ≤ J - 3 := by omega
      have hp : (J - 4) ^ 5 = (J - 4) * (J - 4) * (J - 4) * (J - 4) * (J - 4) := by ring
      rw [hp]; gcongr
    have hl_le : 2 * J + 1 ≤ 11 * (J - 4) := by omega
    have hl5_le : (2 * J + 1) ^ 5 ≤ 161051 * (J - 4) ^ 5 := by
      have h1 : (2 * J + 1) ^ 5 ≤ (11 * (J - 4)) ^ 5 := Nat.pow_le_pow_left hl_le 5
      have h2 : (11 * (J - 4)) ^ 5 = 161051 * (J - 4) ^ 5 := by ring
      omega
    have hpos : 0 < (J - 4) ^ 5 := pow_pos (by omega) 5
    have hmul_lt : 120 * (2 * J + 1) ^ 5 < 120 * (2 ^ 5 * (40 : ℕ).choose 5 * J.choose 5) := by
      rw [choose5_40]
      calc
        120 * (2 * J + 1) ^ 5 ≤ 120 * (161051 * (J - 4) ^ 5) := Nat.mul_le_mul_left _ hl5_le
        _ = (120 * 161051) * (J - 4) ^ 5 := by ring
        _ < (2 ^ 5 * 658008) * (J - 4) ^ 5 := Nat.mul_lt_mul_of_pos_right (by decide) hpos
        _ ≤ (2 ^ 5 * 658008) * (J.choose 5 * 120) := Nat.mul_le_mul_left _ hJ_lb
        _ = 120 * (2 ^ 5 * 658008 * J.choose 5) := by ring
    have hlt_term : (2 * J + 1) ^ 5 < 2 ^ 5 * (40 : ℕ).choose 5 * J.choose 5 :=
      Nat.lt_of_mul_lt_mul_left hmul_lt
    omega

/-- **5-Prime Collision Budget for ALL odd `l ≥ 5` (`collisionCount_le_78_five_primes_ge5`)**:
For every odd `l ≥ 5` and any `5`-element subset `S`, `collisionCount l M (primesBelowFinset k \ S) ≤ 78`. -/
theorem collisionCount_le_78_five_primes_ge5 {l k m : ℕ} [NeZero l] {M S : Finset ℕ}
    (hl : 5 ≤ l) (hodd : Odd l) (hk : 2 ≤ k) (hm : k ^ l < m) (hS : S.card = 5)
    (hM_win : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hM_rough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p) :
    collisionCount l M (primesBelowFinset k \ S) ≤ 78 := by
  have hex := exists_disjoint_sameType_pairs l M (primesBelowFinset k \ S)
  dsimp only at hex
  rcases hex with ⟨hR_le, x, y, hxM, hyM, htau, hx_inj, hy_inj, hxy_disj⟩
  let N' := ∑ τ : (primesBelowFinset k \ S : Finset ℕ) → ZMod l,
    (typeFiber l M (primesBelowFinset k \ S) τ).card / 2
  have hball : l1BallCount ((l - 1) / 2) N' ≤ l ^ 5 := by
    have h := lemmaK_b (S := S) (by omega) hk hm hM_win hM_rough x y hxM hyM htau hx_inj hy_inj hxy_disj
    rwa [hS] at h
  have hN'_lt : N' < 40 := by
    by_contra hge
    have hle := l1BallCount_mono_N_local (J := (l - 1) / 2) (by omega : 40 ≤ N')
    have hgt := l1BallCount_40_gt_odd_ge5 hl hodd
    omega
  omega

/-! ## 2. Tight `j = 5` Log Bounds & General Analytic Box Lemma -/

private theorem log_lo_pow {x : ℝ} (_hx : 0 < x) {a b : ℕ} (hb : 0 < b)
    (hpow : (2 : ℝ) ^ a ≤ x ^ b) :
    ((a : ℝ) / (b : ℝ)) * Real.log 2 ≤ Real.log x := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ a) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, div_le_iff₀ hb_pos]
  linarith

private theorem log_hi_pow {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b)
    (hpow : x ^ b ≤ (2 : ℝ) ^ a) :
    Real.log x ≤ ((a : ℝ) / (b : ℝ)) * Real.log 2 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlog := Real.log_le_log (pow_pos hx b) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ hb_pos]
  linarith

private theorem tight_j5_constants :
    let S : Finset ℕ := {2, 3, 5, 7, 11}
    let δ : ℝ := ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))
    let η : ℝ := Real.log (1 / δ)
    let lam : ℝ := ∑ p ∈ S, Real.log p / ((p : ℝ) - 1)
    let θ : ℝ := ∑ p ∈ S, Real.log p
    (1.5653 : ℝ) < η ∧ η < (1.5742 : ℝ) ∧
    (2.2070 : ℝ) < lam ∧ lam < (2.2125 : ℝ) ∧
    θ < (7.7582 : ℝ) := by
  intro S δ η lam θ
  have hl2_lo : (0.6931471 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (0.6931472 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl3_lo := log_lo_pow (x := 3) (by norm_num) (a := 19) (b := 12) (by decide) (by norm_num)
  have hl3_hi := log_hi_pow (x := 3) (by norm_num) (a := 27) (b := 17) (by decide) (by norm_num)
  have hl5_lo := log_lo_pow (x := 5) (by norm_num) (a := 58) (b := 25) (by decide) (by norm_num)
  have hl5_hi := log_hi_pow (x := 5) (by norm_num) (a := 7) (b := 3) (by decide) (by norm_num)
  have hl7_lo := log_lo_pow (x := 7) (by norm_num) (a := 14) (b := 5) (by decide) (by norm_num)
  have hl7_hi := log_hi_pow (x := 7) (by norm_num) (a := 59) (b := 21) (by decide) (by norm_num)
  have hl11_lo := log_lo_pow (x := 11) (by norm_num) (a := 83) (b := 24) (by decide) (by norm_num)
  have hl11_hi := log_hi_pow (x := 11) (by norm_num) (a := 45) (b := 13) (by decide) (by norm_num)
  have hδ_val : δ = 16 / 77 := by dsimp [δ, S]; norm_num
  have hη_eq : η = Real.log 7 + Real.log 11 - 4 * Real.log 2 := by
    dsimp [η]; rw [hδ_val]
    have h1 : (1 : ℝ) / (16 / 77) = (7 * 11 : ℝ) / (2 ^ 4) := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  have hlam_eq : lam = Real.log 2 + Real.log 3 / 2 + Real.log 5 / 4 +
      Real.log 7 / 6 + Real.log 11 / 10 := by
    dsimp [lam, S]; norm_num; ring
  have hθ_eq : θ = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 := by
    dsimp [θ, S]; norm_num; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hη_eq]; linarith
  · rw [hη_eq]; linarith
  · rw [hlam_eq]; linarith
  · rw [hlam_eq]; linarith
  · rw [hθ_eq]; linarith

/-- General analytic box exclusion lemma using `S = {2, 3, 5, 7, 11}`, sieve primes `P`,
and Dusart 2010 Theorem 6.9 (`hLit.dusart_2010_thm6_9`). -/
theorem analytic_box_j5 (hLit : AtomicLiteratureHyp)
    {P : Finset ℕ} {dP L_lo L_hi : ℝ} {R k_lo k_hi : ℕ}
    (hk_lo_200 : 200 ≤ k_lo)
    (hP_pos : 1 ≤ P.card) (hP_prime : ∀ p ∈ P, Nat.Prime p) (hP_lt50 : ∀ p ∈ P, p < 50)
    (hdP : ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) = dP)
    (hL_lo_pos : 0 < L_lo) (hL_lo : L_lo ≤ Real.log (k_lo : ℝ))
    (hL_hi : Real.log (k_hi : ℝ) ≤ L_hi)
    (hs_box : dP + (1 / L_lo) * (1 + 1.2762 / L_lo) +
        (((2 ^ P.card + R + 11 : ℕ) : ℝ) / (k_lo : ℝ)) < 0.95)
    (hrhs_box : dP * (L_hi + 1.5742) +
        (1 + 1.2762 / L_lo) * (1 + 1.5742 / L_lo) +
        ((((2 ^ P.card + R + 11 : ℕ) : ℝ) * (L_hi + 1.5742) +
          5.5 * L_hi + 1 + 2.2125 + 7.7582) / (k_lo : ℝ)) < 3.7723)
    {a b l k : ℕ} (hl : 3 ≤ l) [NeZero l] (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1) (hk1 : k_lo ≤ k) (hk2 : k ≤ k_hi) (ha : k ^ l < a)
    (hR_bound : ∀ M : Finset ℕ,
      (∀ x ∈ M, a ≤ x ∧ x ≤ a + k - 1) →
      (∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p) →
      collisionCount l M (primesBelowFinset k \ ({2, 3, 5, 7, 11} : Finset ℕ)) ≤ R) :
    ¬ IsPerfectPower l (compositeProd a b) := by
  intro hpow
  let S : Finset ℕ := {2, 3, 5, 7, 11}
  have hS_card : S.card = 5 := by decide
  have hS_sub : S ⊆ primesBelowFinset k := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      exact mem_primesBelowFinset.mpr ⟨by omega, by decide⟩
  have hT_win := compositeBlock_to_roughDeletedWindow hblk hk_eq
    (by have : k ≤ k ^ l := Nat.le_self_pow (by omega) k; omega) hpow
  let T := (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime
  let M := Finset.Icc a (a + k - 1) \ T
  have hm1 : 1 ≤ a := by have := pow_pos (by omega : 0 < k) l; omega
  have hM_win : ∀ x ∈ M, a ≤ x ∧ x ≤ a + k - 1 :=
    fun x hx => Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
  have hM_rough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p :=
    roughDeleted_rough_dvd hm1 hT_win
  have hT_sub : T ⊆ Finset.Icc a (a + k - 1) := by
    intro p hp; have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1; rw [Finset.mem_Icc]; omega
  have hM_card : M.card = k - T.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, Nat.card_Icc]; omega
  have hT_le_k : T.card ≤ k := by
    have := Finset.card_le_card hT_sub; rw [Nat.card_Icc] at this; omega
  have hM_le_k : M.card ≤ k := by omega
  have hD_eq : k - M.card = T.card := by rw [hM_card]; exact Nat.sub_sub_self hT_le_k
  have hR_le : collisionCount l M (primesBelowFinset k \ S) ≤ R := hR_bound M hM_win hM_rough
  -- Bound T.card via inner_primes_le_sieve
  have hP_lt_a : ∀ p ∈ P, p < a := by
    intro p hp
    have hp50 := hP_lt50 p hp
    have hpow_ge : 200 ^ 3 ≤ k ^ l := le_trans (Nat.pow_le_pow_left (by omega) 3) (Nat.pow_le_pow_right (by omega) hl)
    omega
  have hD_sieve := inner_primes_le_sieve (by omega) hk_eq hP_pos hP_prime hP_lt_a
  rw [hdP] at hD_sieve
  have hdP_pos : 0 < dP := by
    rw [← hdP]
    refine Finset.prod_pos (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_prime p hp).two_le
    have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hD_ub : (T.card : ℝ) ≤ dP * (k : ℝ) + ((2 ^ P.card : ℕ) : ℝ) := by
    have hk2_le : ((k - 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 2 ≤ k)
    have : dP * ((k - 2 : ℕ) : ℝ) ≤ dP * (k : ℝ) := mul_le_mul_of_nonneg_left hk2_le hdP_pos.le
    linarith [hD_sieve]
  -- Bound |O| = π(k - 1) - 5 via Dusart Thm 6.9
  have hO_card : (primesBelowFinset k \ S).card = (primesBelowFinset k).card - 5 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub, hS_card]
  have h5_le_pi : 5 ≤ (primesBelowFinset k).card := by
    rw [← hS_card]; exact Finset.card_le_card hS_sub
  have hpi_le : ((primesBelowFinset k).card : ℝ) ≤ ((primesBelowFinset (k + 1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun p hp => by
      rcases mem_primesBelowFinset.mp hp with ⟨h1, h2⟩
      exact mem_primesBelowFinset.mpr ⟨by omega, h2⟩)
  have hO_ub : ((primesBelowFinset k \ S).card : ℝ) ≤
      ((k : ℝ) / Real.log k) * (1 + 1.2762 / Real.log k) - 5 := by
    rw [hO_card, Nat.cast_sub h5_le_pi]
    linarith [hpi_le, hLit.dusart_2010_thm6_9 k (by omega)]
  -- Log bounds on [k_lo, k_hi]
  have hk_lo_pos : (0 : ℝ) < (k_lo : ℝ) := by positivity
  have hk_ge_lo : (k_lo : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_le_hi : (k : ℝ) ≤ (k_hi : ℝ) := by exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlk_lo : L_lo ≤ Real.log (k : ℝ) := le_trans hL_lo (Real.log_le_log hk_lo_pos hk_ge_lo)
  have hlk_hi : Real.log (k : ℝ) ≤ L_hi := le_trans (Real.log_le_log hk_pos hk_le_hi) hL_hi
  have hlk_pos : (0 : ℝ) < Real.log (k : ℝ) := by linarith
  -- Bound s = T.card + |O| + R + 16
  let s : ℕ := (k - M.card) + (primesBelowFinset k \ S).card + R + 2 ^ (S.card - 1)
  have hE_val : 2 ^ (S.card - 1) = 16 := by rw [hS_card]; decide
  let C : ℝ := ((2 ^ P.card + R + 11 : ℕ) : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have hs_ub : (s : ℝ) ≤ dP * (k : ℝ) + ((k : ℝ) / Real.log k) * (1 + 1.2762 / Real.log k) + C := by
    have hs_cast : (s : ℝ) = (T.card : ℝ) + ((primesBelowFinset k \ S).card : ℝ) + (R : ℝ) + 16 := by
      dsimp [s]; rw [hD_eq, hE_val]; push_cast; ring
    have hC_eq : C = ((2 ^ P.card : ℕ) : ℝ) + (R : ℝ) + 11 := by dsimp [C]; push_cast; ring
    linarith [hs_cast, hD_ub, hO_ub, hC_eq]
  have hinv_k : C ≤ (C / (k_lo : ℝ)) * (k : ℝ) := by
    have h1 : C = (C / (k_lo : ℝ)) * (k_lo : ℝ) := by field_simp
    have h2 : (C / (k_lo : ℝ)) * (k_lo : ℝ) ≤ (C / (k_lo : ℝ)) * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hk_ge_lo (div_nonneg hC_nn hk_lo_pos.le)
    linarith
  have hs_lt_k : (s : ℝ) < (k : ℝ) - 1 := by
    have htO : ((k : ℝ) / Real.log k) * (1 + 1.2762 / Real.log k) ≤
        ((1 / L_lo) * (1 + 1.2762 / L_lo)) * (k : ℝ) := by
      have hf1 : (k : ℝ) / Real.log k ≤ (1 / L_lo) * (k : ℝ) := by
        rw [div_le_iff₀ hlk_pos]
        have : (1 / L_lo) * (k : ℝ) * L_lo ≤ (1 / L_lo) * (k : ℝ) * Real.log k :=
          mul_le_mul_of_nonneg_left hlk_lo (by positivity)
        have heq : (1 / L_lo) * (k : ℝ) * L_lo = (k : ℝ) := by field_simp
        linarith
      have hf2 : 1 + 1.2762 / Real.log k ≤ 1 + 1.2762 / L_lo := by
        have : 1.2762 / Real.log k ≤ 1.2762 / L_lo :=
          div_le_div_of_nonneg_left (by norm_num) hL_lo_pos hlk_lo
        linarith
      calc
        ((k : ℝ) / Real.log k) * (1 + 1.2762 / Real.log k)
            ≤ ((1 / L_lo) * (k : ℝ)) * (1 + 1.2762 / L_lo) :=
              mul_le_mul hf1 hf2 (by positivity) (by positivity)
        _ = ((1 / L_lo) * (1 + 1.2762 / L_lo)) * (k : ℝ) := by ring
    have hs_r : (s : ℝ) ≤ (dP + (1 / L_lo) * (1 + 1.2762 / L_lo) + C / (k_lo : ℝ)) * (k : ℝ) := by
      linarith [hs_ub, htO, hinv_k]
    have h095 : (dP + (1 / L_lo) * (1 + 1.2762 / L_lo) + C / (k_lo : ℝ)) * (k : ℝ) < 0.95 * (k : ℝ) :=
      mul_lt_mul_of_pos_right hs_box hk_pos
    have hk200_r : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 200 ≤ k)
    linarith
  have hs_le_nat : s ≤ k - 1 := by
    have hk1_le : 1 ≤ k := by omega
    have h1 : (s : ℝ) < ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk1_le]; simpa using hs_lt_k
    have h2 : s < k - 1 := by exact_mod_cast h1
    omega
  -- Apply Lemma W(b)
  have hWb := lemmaW_b_analytic (R := R) (S := S) hl (by omega) ha
    (by rw [hS_card]; omega) hS_sub hM_win hM_le_k hR_le hs_le_nat
  dsimp only at hWb
  rw [hS_card] at hWb
  let δ : ℝ := ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))
  let η : ℝ := Real.log (1 / δ)
  let lam : ℝ := ∑ p ∈ S, Real.log p / ((p : ℝ) - 1)
  let θ : ℝ := ∑ p ∈ S, Real.log p
  obtain ⟨hη_lo, hη_hi, hlam_lo, hlam_hi, hθ_hi⟩ := tight_j5_constants
  have hpos_lk_η : 0 < Real.log (k : ℝ) + η := by linarith
  have hlk_η_ub : Real.log (k : ℝ) + η ≤ L_hi + 1.5742 := by linarith
  -- Bound each term of RHS of Lemma W(b)
  have hterm1 : (dP * (k : ℝ)) * (Real.log k + η) ≤ (dP * (L_hi + 1.5742)) * (k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlk_η_ub (mul_nonneg hdP_pos.le hk_pos.le)
    linarith
  have hterm2 : (((k : ℝ) / Real.log k) * (1 + 1.2762 / Real.log k)) * (Real.log k + η) ≤
      ((1 + 1.2762 / L_lo) * (1 + 1.5742 / L_lo)) * (k : ℝ) := by
    have heq : (((k : ℝ) / Real.log k) * (1 + 1.2762 / Real.log k)) * (Real.log k + η) =
        (k : ℝ) * ((1 + 1.2762 / Real.log k) * (1 + η / Real.log k)) := by field_simp
    rw [heq]
    have hf1 : 1 + 1.2762 / Real.log k ≤ 1 + 1.2762 / L_lo := by
      have : 1.2762 / Real.log k ≤ 1.2762 / L_lo :=
        div_le_div_of_nonneg_left (by norm_num) hL_lo_pos hlk_lo
      linarith
    have hf2 : 1 + η / Real.log k ≤ 1 + 1.5742 / L_lo := by
      have : η / Real.log k ≤ 1.5742 / L_lo := by
        calc
          η / Real.log k ≤ 1.5742 / Real.log k := div_le_div_of_nonneg_right hη_hi.le hlk_pos.le
          _ ≤ 1.5742 / L_lo := div_le_div_of_nonneg_left (by norm_num) hL_lo_pos hlk_lo
      linarith
    have hm := mul_le_mul hf1 hf2 (by positivity) (by positivity)
    have hmk := mul_le_mul_of_nonneg_left hm hk_pos.le
    linarith
  have hconst_num_nn : 0 ≤ C * (L_hi + 1.5742) + 5.5 * L_hi + 1 + 2.2125 + 7.7582 := by
    have hLhi_pos : 0 < L_hi := by linarith
    positivity
  have hterm3 : C * (Real.log k + η) + ((5 : ℝ) - 1 / 2) * Real.log k + 1 + lam + θ ≤
      ((C * (L_hi + 1.5742) + 5.5 * L_hi + 1 + 2.2125 + 7.7582) / (k_lo : ℝ)) * (k : ℝ) := by
    have h1 : C * (Real.log k + η) ≤ C * (L_hi + 1.5742) :=
      mul_le_mul_of_nonneg_left hlk_η_ub hC_nn
    have h2 : C * (Real.log k + η) + ((5 : ℝ) - 1 / 2) * Real.log k + 1 + lam + θ ≤
        C * (L_hi + 1.5742) + 5.5 * L_hi + 1 + 2.2125 + 7.7582 := by linarith
    have h3 : C * (L_hi + 1.5742) + 5.5 * L_hi + 1 + 2.2125 + 7.7582 ≤
        ((C * (L_hi + 1.5742) + 5.5 * L_hi + 1 + 2.2125 + 7.7582) / (k_lo : ℝ)) * (k : ℝ) := by
      have heq : C * (L_hi + 1.5742) + 5.5 * L_hi + 1 + 2.2125 + 7.7582 =
          ((C * (L_hi + 1.5742) + 5.5 * L_hi + 1 + 2.2125 + 7.7582) / (k_lo : ℝ)) * (k_lo : ℝ) := by
        field_simp
      have hm := mul_le_mul_of_nonneg_left hk_ge_lo (div_nonneg hconst_num_nn hk_lo_pos.le)
      linarith
    linarith
  have hs_mul : (s : ℝ) * (Real.log k + η) ≤
      (dP * (k : ℝ) + ((k : ℝ) / Real.log k) * (1 + 1.2762 / Real.log k) + C) * (Real.log k + η) :=
    mul_le_mul_of_nonneg_right hs_ub hpos_lk_η.le
  have hRHS_lt : (s : ℝ) * (Real.log k + η) + ((5 : ℝ) - 1 / 2) * Real.log k + 1 + lam + θ <
      3.7723 * (k : ℝ) := by
    have h1 : (s : ℝ) * (Real.log k + η) + ((5 : ℝ) - 1 / 2) * Real.log k + 1 + lam + θ ≤
        (dP * (L_hi + 1.5742) +
         (1 + 1.2762 / L_lo) * (1 + 1.5742 / L_lo) +
         (C * (L_hi + 1.5742) + 5.5 * L_hi + 1 + 2.2125 + 7.7582) / (k_lo : ℝ)) * (k : ℝ) := by
      linarith [hs_mul, hterm1, hterm2, hterm3]
    have h2 := mul_lt_mul_of_pos_right hrhs_box hk_pos
    linarith [h1, h2]
  have hLHS_gt : 3.7723 * (k : ℝ) < (k : ℝ) * (η + lam) := by
    have h3 : (3.7723 : ℝ) < η + lam := by linarith [hη_lo, hlam_lo]
    have h4 := mul_lt_mul_of_pos_right h3 hk_pos
    linarith [h4]
  change (k : ℝ) * (η + lam) ≤ (s : ℝ) * (Real.log k + η) +
    ((5 : ℝ) - 1 / 2) * Real.log k + 1 + lam + θ at hWb
  linarith [hLHS_gt, hRHS_lt, hWb]

/-! ## 3. Sieve Sets `P_6, P_7, P_8` & Endpoint Log Enclosures -/

private def P6 : Finset ℕ := {2, 3, 5, 7, 11, 13}
private def P7 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17}
private def P8 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19}

private theorem P6_card : P6.card = 6 := by decide
private theorem P7_card : P7.card = 7 := by decide
private theorem P8_card : P8.card = 8 := by decide

private theorem P6_prime : ∀ p ∈ P6, Nat.Prime p := by
  intro p hp; simp only [P6, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem P7_prime : ∀ p ∈ P7, Nat.Prime p := by
  intro p hp; simp only [P7, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem P8_prime : ∀ p ∈ P8, Nat.Prime p := by
  intro p hp; simp only [P8, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem P6_lt50 : ∀ p ∈ P6, p < 50 := by decide
private theorem P7_lt50 : ∀ p ∈ P7, p < 50 := by decide
private theorem P8_lt50 : ∀ p ∈ P8, p < 50 := by decide

private theorem P6_delta : ∏ p ∈ P6, (1 - (1 : ℝ) / (p : ℝ)) = 192 / 1001 := by
  dsimp [P6]; norm_num

private theorem P7_delta : ∏ p ∈ P7, (1 - (1 : ℝ) / (p : ℝ)) = 3072 / 17017 := by
  dsimp [P7]; norm_num

private theorem P8_delta : ∏ p ∈ P8, (1 - (1 : ℝ) / (p : ℝ)) = 55296 / 323323 := by
  dsimp [P8]; norm_num

private theorem log_lo_of_nat_pow {k a b : ℕ} {L : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hpow : 2 ^ a ≤ k ^ b) (hL : L ≤ ((a : ℝ) / (b : ℝ)) * 0.6931471) :
    L ≤ Real.log (k : ℝ) := by
  have h1 := log_lo_pow (x := (k : ℝ)) (Nat.cast_pos.mpr hk) hb (by exact_mod_cast hpow)
  have hl2 : (0.6931471 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hab_nn : 0 ≤ (a : ℝ) / (b : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hl2.le hab_nn
  linarith

private theorem log_hi_of_nat_pow {k a b : ℕ} {L : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hpow : k ^ b ≤ 2 ^ a) (hL : ((a : ℝ) / (b : ℝ)) * 0.6931472 ≤ L) :
    Real.log (k : ℝ) ≤ L := by
  have h1 := log_hi_pow (x := (k : ℝ)) (Nat.cast_pos.mpr hk) hb (by exact_mod_cast hpow)
  have hl2 : Real.log 2 < (0.6931472 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hab_nn : 0 ≤ (a : ℝ) / (b : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hl2.le hab_nn
  linarith

/-! ## 4. Analytic Tails for `l ≥ 5` (`k ≥ 3,200`), `l = 3` (`k ≥ 4,200`), `l = 4` (`k ≥ 18,500`) -/

private theorem dusart_tail_100k (hLit : AtomicLiteratureHyp) :
    ∀ k : ℕ, 100000 ≤ k →
      ((primesBelowFinset k).card : ℝ) ≤ ((k : ℝ) / Real.log k) * (1 + 3 / (2 * Real.log k)) := by
  intro k hk
  have hsub : primesBelowFinset k ⊆ primesBelowFinset (k + 1) := fun p hp => by
    rcases mem_primesBelowFinset.mp hp with ⟨h1, h2⟩
    exact mem_primesBelowFinset.mpr ⟨by omega, h2⟩
  have hcard : ((primesBelowFinset k).card : ℝ) ≤ ((primesBelowFinset (k + 1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hdus := hLit.dusart_2010_thm6_9 k (by omega)
  have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hfrac : 1 + 1.2762 / Real.log (k : ℝ) ≤ 1 + 3 / (2 * Real.log (k : ℝ)) := by
    have : 1.2762 / Real.log (k : ℝ) ≤ 1.5 / Real.log (k : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hlk_pos.le
    have heq : 1.5 / Real.log (k : ℝ) = 3 / (2 * Real.log (k : ℝ)) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ (k : ℝ) / Real.log k)
  linarith

set_option exponentiation.threshold 512 in
/-- **Pure-Analytic Tail for ALL odd `l ≥ 5`, `k ≥ 3,200` (`odd_ge5_analytic_ge_3200`)**:
ZERO external compute certificates! Depends ONLY on `AtomicLiteratureHyp`. -/
theorem odd_ge5_analytic_ge_3200 (hLit : AtomicLiteratureHyp)
    {a b l k : ℕ} (hl : 5 ≤ l) (hodd : Odd l) (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1) (hk : 3200 ≤ k) (ha : k ^ l < a) :
    ¬ IsPerfectPower l (compositeProd a b) := by
  have : NeZero l := ⟨by omega⟩
  have hR : ∀ M : Finset ℕ, (∀ x ∈ M, a ≤ x ∧ x ≤ a + k - 1) →
      (∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p) →
      collisionCount l M (primesBelowFinset k \ ({2, 3, 5, 7, 11} : Finset ℕ)) ≤ 78 :=
    fun M h1 h2 => collisionCount_le_78_five_primes_ge5 hl hodd (by omega) ha (by decide) h1 h2
  by_cases h1 : k ≤ 4000
  · exact analytic_box_j5 hLit (P := P6) (dP := 192 / 1001) (R := 78) (k_lo := 3200) (k_hi := 4000)
      (L_lo := 8.0702) (L_hi := 8.3178) (by decide) (by rw [P6_card]; decide) P6_prime P6_lt50 P6_delta
      (by norm_num) (log_lo_of_nat_pow (a := 163) (b := 14) (by decide) (by decide) (by decide) (by norm_num))
      (log_hi_of_nat_pow (a := 12) (b := 1) (by decide) (by decide) (by decide) (by norm_num))
      (by rw [P6_card]; norm_num) (by rw [P6_card]; norm_num) (by omega) hblk hk_eq hk h1 ha hR
  · by_cases h2 : k ≤ 6000
    · exact analytic_box_j5 hLit (P := P6) (dP := 192 / 1001) (R := 78) (k_lo := 4000) (k_hi := 6000)
        (L_lo := 8.2812) (L_hi := 8.7029) (by decide) (by rw [P6_card]; decide) P6_prime P6_lt50 P6_delta
        (by norm_num) (log_lo_of_nat_pow (a := 227) (b := 19) (by decide) (by decide) (by decide) (by norm_num))
        (log_hi_of_nat_pow (a := 113) (b := 9) (by decide) (by decide) (by decide) (by norm_num))
        (by rw [P6_card]; norm_num) (by rw [P6_card]; norm_num) (by omega) hblk hk_eq (by omega) h2 ha hR
    · by_cases h3 : k ≤ 10000
      · exact analytic_box_j5 hLit (P := P7) (dP := 3072 / 17017) (R := 78) (k_lo := 6000) (k_hi := 10000)
          (L_lo := 8.6958) (L_hi := 9.2148) (by decide) (by rw [P7_card]; decide) P7_prime P7_lt50 P7_delta
          (by norm_num) (log_lo_of_nat_pow (a := 138) (b := 11) (by decide) (by decide) (by decide) (by norm_num))
          (log_hi_of_nat_pow (a := 226) (b := 17) (by decide) (by decide) (by decide) (by norm_num))
          (by rw [P7_card]; norm_num) (by rw [P7_card]; norm_num) (by omega) hblk hk_eq (by omega) h3 ha hR
      · by_cases h4 : k ≤ 16000
        · exact analytic_box_j5 hLit (P := P7) (dP := 3072 / 17017) (R := 78) (k_lo := 10000) (k_hi := 16000)
            (L_lo := 9.2089) (L_hi := 9.7041) (by decide) (by rw [P7_card]; decide) P7_prime P7_lt50 P7_delta
            (by norm_num) (log_lo_of_nat_pow (a := 93) (b := 7) (by decide) (by decide) (by decide) (by norm_num))
            (log_hi_of_nat_pow (a := 14) (b := 1) (by decide) (by decide) (by decide) (by norm_num))
            (by rw [P7_card]; norm_num) (by rw [P7_card]; norm_num) (by omega) hblk hk_eq (by omega) h4 ha hR
        · by_cases h5 : k ≤ 50000
          · exact analytic_box_j5 hLit (P := P8) (dP := 55296 / 323323) (R := 78) (k_lo := 16000) (k_hi := 50000)
              (L_lo := 9.6675) (L_hi := 10.8238) (by decide) (by rw [P8_card]; decide) P8_prime P8_lt50 P8_delta
              (by norm_num) (log_lo_of_nat_pow (a := 265) (b := 19) (by decide) (by decide) (by decide) (by norm_num))
              (log_hi_of_nat_pow (a := 203) (b := 13) (by decide) (by decide) (by decide) (by norm_num))
              (by rw [P8_card]; norm_num) (by rw [P8_card]; norm_num) (by omega) hblk hk_eq (by omega) h5 ha hR
          · by_cases h6 : k ≤ 100000
            · exact analytic_box_j5 hLit (P := P7) (dP := 3072 / 17017) (R := 78) (k_lo := 50000) (k_hi := 100000)
                (L_lo := 10.8130) (L_hi := 11.5170) (by decide) (by rw [P7_card]; decide) P7_prime P7_lt50 P7_delta
                (by norm_num) (log_lo_of_nat_pow (a := 78) (b := 5) (by decide) (by decide) (by decide) (by norm_num))
                (log_hi_of_nat_pow (a := 216) (b := 13) (by decide) (by decide) (by decide) (by norm_num))
                (by rw [P7_card]; norm_num) (by rw [P7_card]; norm_num) (by omega) hblk hk_eq (by omega) h6 ha hR
            · exact tail_exclusion_ge_100000 hLit.montgomery_vaughan_1973 (dusart_tail_100k hLit)
                (by omega) hblk hk_eq (by omega) ha

set_option exponentiation.threshold 512 in
/-- **Pure-Analytic Tail for Cubes `l = 3`, `k ≥ 4,200` (`cube_analytic_ge_4200`)**:
ZERO external compute certificates! Depends ONLY on `AtomicLiteratureHyp`. -/
theorem cube_analytic_ge_4200 (hLit : AtomicLiteratureHyp)
    {a b k : ℕ} (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1) (hk : 4200 ≤ k) (ha : k ^ 3 < a) :
    ¬ IsPerfectPower 3 (compositeProd a b) := by
  have hR : ∀ M : Finset ℕ, (∀ x ∈ M, a ≤ x ∧ x ≤ a + k - 1) →
      (∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → 3 ∣ x.factorization p) →
      collisionCount 3 M (primesBelowFinset k \ ({2, 3, 5, 7, 11} : Finset ℕ)) ≤ 121 := by
    intro M h1 h2
    have := lemmaK_a_collisions (l := 3) (k := k) (m := a) (M := M) (S := {2, 3, 5, 7, 11})
      (by decide) (by omega) ha h1 h2
    have hcard : ({2, 3, 5, 7, 11} : Finset ℕ).card = 5 := by decide
    rw [hcard] at this
    omega
  by_cases h1 : k ≤ 4500
  · exact analytic_box_j5 hLit (P := P6) (dP := 192 / 1001) (R := 121) (k_lo := 4200) (k_hi := 4500)
      (L_lo := 8.3177) (L_hi := 8.4168) (by decide) (by rw [P6_card]; decide) P6_prime P6_lt50 P6_delta
      (by norm_num) (log_lo_of_nat_pow (a := 12) (b := 1) (by decide) (by decide) (by decide) (by norm_num))
      (log_hi_of_nat_pow (a := 85) (b := 7) (by decide) (by decide) (by decide) (by norm_num))
      (by rw [P6_card]; norm_num) (by rw [P6_card]; norm_num) (by decide) hblk hk_eq hk h1 ha hR
  · by_cases h2 : k ≤ 5000
    · exact analytic_box_j5 hLit (P := P6) (dP := 192 / 1001) (R := 121) (k_lo := 4500) (k_hi := 5000)
        (L_lo := 8.4101) (L_hi := 8.5217) (by decide) (by rw [P6_card]; decide) P6_prime P6_lt50 P6_delta
        (by norm_num) (log_lo_of_nat_pow (a := 182) (b := 15) (by decide) (by decide) (by decide) (by norm_num))
        (log_hi_of_nat_pow (a := 209) (b := 17) (by decide) (by decide) (by decide) (by norm_num))
        (by rw [P6_card]; norm_num) (by rw [P6_card]; norm_num) (by decide) hblk hk_eq (by omega) h2 ha hR
    · by_cases h3 : k ≤ 6000
      · exact analytic_box_j5 hLit (P := P6) (dP := 192 / 1001) (R := 121) (k_lo := 5000) (k_hi := 6000)
          (L_lo := 8.5158) (L_hi := 8.7029) (by decide) (by rw [P6_card]; decide) P6_prime P6_lt50 P6_delta
          (by norm_num) (log_lo_of_nat_pow (a := 86) (b := 7) (by decide) (by decide) (by decide) (by norm_num))
          (log_hi_of_nat_pow (a := 113) (b := 9) (by decide) (by decide) (by decide) (by norm_num))
          (by rw [P6_card]; norm_num) (by rw [P6_card]; norm_num) (by decide) hblk hk_eq (by omega) h3 ha hR
      · by_cases h4 : k ≤ 7500
        · exact analytic_box_j5 hLit (P := P6) (dP := 192 / 1001) (R := 121) (k_lo := 6000) (k_hi := 7500)
            (L_lo := 8.6958) (L_hi := 8.9243) (by decide) (by rw [P6_card]; decide) P6_prime P6_lt50 P6_delta
            (by norm_num) (log_lo_of_nat_pow (a := 138) (b := 11) (by decide) (by decide) (by decide) (by norm_num))
            (log_hi_of_nat_pow (a := 103) (b := 8) (by decide) (by decide) (by decide) (by norm_num))
            (by rw [P6_card]; norm_num) (by rw [P6_card]; norm_num) (by decide) hblk hk_eq (by omega) h4 ha hR
        · by_cases h5 : k ≤ 10000
          · exact analytic_box_j5 hLit (P := P7) (dP := 3072 / 17017) (R := 121) (k_lo := 7500) (k_hi := 10000)
              (L_lo := 8.9184) (L_hi := 9.2148) (by decide) (by rw [P7_card]; decide) P7_prime P7_lt50 P7_delta
              (by norm_num) (log_lo_of_nat_pow (a := 193) (b := 15) (by decide) (by decide) (by decide) (by norm_num))
              (log_hi_of_nat_pow (a := 226) (b := 17) (by decide) (by decide) (by decide) (by norm_num))
              (by rw [P7_card]; norm_num) (by rw [P7_card]; norm_num) (by decide) hblk hk_eq (by omega) h5 ha hR
          · by_cases h6 : k ≤ 16000
            · exact analytic_box_j5 hLit (P := P7) (dP := 3072 / 17017) (R := 121) (k_lo := 10000) (k_hi := 16000)
                (L_lo := 9.2089) (L_hi := 9.7041) (by decide) (by rw [P7_card]; decide) P7_prime P7_lt50 P7_delta
                (by norm_num) (log_lo_of_nat_pow (a := 93) (b := 7) (by decide) (by decide) (by decide) (by norm_num))
                (log_hi_of_nat_pow (a := 14) (b := 1) (by decide) (by decide) (by decide) (by norm_num))
                (by rw [P7_card]; norm_num) (by rw [P7_card]; norm_num) (by decide) hblk hk_eq (by omega) h6 ha hR
            · by_cases h7 : k ≤ 45000
              · exact analytic_box_j5 hLit (P := P8) (dP := 55296 / 323323) (R := 121) (k_lo := 16000) (k_hi := 45000)
                  (L_lo := 9.6675) (L_hi := 10.7172) (by decide) (by rw [P8_card]; decide) P8_prime P8_lt50 P8_delta
                  (by norm_num) (log_lo_of_nat_pow (a := 265) (b := 19) (by decide) (by decide) (by decide) (by norm_num))
                  (log_hi_of_nat_pow (a := 201) (b := 13) (by decide) (by decide) (by decide) (by norm_num))
                  (by rw [P8_card]; norm_num) (by rw [P8_card]; norm_num) (by decide) hblk hk_eq (by omega) h7 ha hR
              · by_cases h8 : k ≤ 100000
                · exact analytic_box_j5 hLit (P := P7) (dP := 3072 / 17017) (R := 121) (k_lo := 45000) (k_hi := 100000)
                    (L_lo := 10.7122) (L_hi := 11.5170) (by decide) (by rw [P7_card]; decide) P7_prime P7_lt50 P7_delta
                    (by norm_num) (log_lo_of_nat_pow (a := 170) (b := 11) (by decide) (by decide) (by decide) (by norm_num))
                    (log_hi_of_nat_pow (a := 216) (b := 13) (by decide) (by decide) (by decide) (by norm_num))
                    (by rw [P7_card]; norm_num) (by rw [P7_card]; norm_num) (by decide) hblk hk_eq (by omega) h8 ha hR
                · exact tail_exclusion_ge_100000 hLit.montgomery_vaughan_1973 (dusart_tail_100k hLit)
                    (by decide) hblk hk_eq (by omega) ha

set_option exponentiation.threshold 512 in
/-- **Pure-Analytic Tail for Fourth Powers `l = 4`, `k ≥ 18,500` (`fourth_analytic_ge_18500`)**:
ZERO external compute certificates! Depends ONLY on `AtomicLiteratureHyp`. -/
theorem fourth_analytic_ge_18500 (hLit : AtomicLiteratureHyp)
    {a b k : ℕ} (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1) (hk : 18500 ≤ k) (ha : k ^ 4 < a) :
    ¬ IsPerfectPower 4 (compositeProd a b) := by
  have hR : ∀ M : Finset ℕ, (∀ x ∈ M, a ≤ x ∧ x ≤ a + k - 1) →
      (∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → 4 ∣ x.factorization p) →
      collisionCount 4 M (primesBelowFinset k \ ({2, 3, 5, 7, 11} : Finset ℕ)) ≤ 511 := by
    intro M h1 h2
    have := lemmaK_a_collisions (l := 4) (k := k) (m := a) (M := M) (S := {2, 3, 5, 7, 11})
      (by decide) (by omega) ha h1 h2
    have hcard : ({2, 3, 5, 7, 11} : Finset ℕ).card = 5 := by decide
    rw [hcard] at this
    omega
  by_cases h1 : k ≤ 20500
  · exact analytic_box_j5 hLit (P := P8) (dP := 55296 / 323323) (R := 511) (k_lo := 18500) (k_hi := 20500)
      (L_lo := 9.8195) (L_hi := 9.9352) (by decide) (by rw [P8_card]; decide) P8_prime P8_lt50 P8_delta
      (by norm_num) (log_lo_of_nat_pow (a := 85) (b := 6) (by decide) (by decide) (by decide) (by norm_num))
      (log_hi_of_nat_pow (a := 43) (b := 3) (by decide) (by decide) (by decide) (by norm_num))
      (by rw [P8_card]; norm_num) (by rw [P8_card]; norm_num) (by decide) hblk hk_eq hk h1 ha hR
  · by_cases h2 : k ≤ 26000
    · exact analytic_box_j5 hLit (P := P8) (dP := 55296 / 323323) (R := 511) (k_lo := 20500) (k_hi := 26000)
        (L_lo := 9.9229) (L_hi := 10.1662) (by decide) (by rw [P8_card]; decide) P8_prime P8_lt50 P8_delta
        (by norm_num) (log_lo_of_nat_pow (a := 272) (b := 19) (by decide) (by decide) (by decide) (by norm_num))
        (log_hi_of_nat_pow (a := 44) (b := 3) (by decide) (by decide) (by decide) (by norm_num))
        (by rw [P8_card]; norm_num) (by rw [P8_card]; norm_num) (by decide) hblk hk_eq (by omega) h2 ha hR
    · by_cases h3 : k ≤ 35000
      · exact analytic_box_j5 hLit (P := P8) (dP := 55296 / 323323) (R := 511) (k_lo := 26000) (k_hi := 35000)
          (L_lo := 10.1525) (L_hi := 10.4666) (by decide) (by rw [P8_card]; decide) P8_prime P8_lt50 P8_delta
          (by norm_num) (log_lo_of_nat_pow (a := 249) (b := 17) (by decide) (by decide) (by decide) (by norm_num))
          (log_hi_of_nat_pow (a := 151) (b := 10) (by decide) (by decide) (by decide) (by norm_num))
          (by rw [P8_card]; norm_num) (by rw [P8_card]; norm_num) (by decide) hblk hk_eq (by omega) h3 ha hR
      · by_cases h4 : k ≤ 50000
        · exact analytic_box_j5 hLit (P := P8) (dP := 55296 / 323323) (R := 511) (k_lo := 35000) (k_hi := 50000)
            (L_lo := 10.4602) (L_hi := 10.8238) (by decide) (by rw [P8_card]; decide) P8_prime P8_lt50 P8_delta
            (by norm_num) (log_lo_of_nat_pow (a := 166) (b := 11) (by decide) (by decide) (by decide) (by norm_num))
            (log_hi_of_nat_pow (a := 203) (b := 13) (by decide) (by decide) (by decide) (by norm_num))
            (by rw [P8_card]; norm_num) (by rw [P8_card]; norm_num) (by decide) hblk hk_eq (by omega) h4 ha hR
        · by_cases h5 : k ≤ 100000
          · exact analytic_box_j5 hLit (P := P8) (dP := 55296 / 323323) (R := 511) (k_lo := 50000) (k_hi := 100000)
              (L_lo := 10.8130) (L_hi := 11.5170) (by decide) (by rw [P8_card]; decide) P8_prime P8_lt50 P8_delta
              (by norm_num) (log_lo_of_nat_pow (a := 78) (b := 5) (by decide) (by decide) (by decide) (by norm_num))
              (log_hi_of_nat_pow (a := 216) (b := 13) (by decide) (by decide) (by decide) (by norm_num))
              (by rw [P8_card]; norm_num) (by rw [P8_card]; norm_num) (by decide) hblk hk_eq (by omega) h5 ha hR
          · exact tail_exclusion_ge_100000 hLit.montgomery_vaughan_1973 (dusart_tail_100k hLit)
              (by decide) hblk hk_eq (by omega) ha

end ConsecutiveComposites
