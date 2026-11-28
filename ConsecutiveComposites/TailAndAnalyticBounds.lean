module

public import ConsecutiveComposites.CollisionAndCountLemmas
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Analytic Size-Weighted Inequality (Lemma W(b)) & Tail Exclusion (`k ≥ 100,000`)

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard 3 axioms only) eliminating
`tail.py` and the `j = 6` part of `k_table.py` completely:
1. **Universal `j = 6` Collision Budget (`collisionCount_le_2047_six_primes`)**: for every
   `l ≥ 3, k ≥ 14, m > k ^ l` and `S = {2, 3, 5, 7, 11, 13}`, `collisionCount l M O ≤ 2047`,
   proved unconditionally via `lemmaK_a_collisions` (`l = 3, 4`) and `lemmaK_b` (`l ≥ 5`).
2. **Inclusion-Exclusion $S$-Rough Sieve (`card_coprime_Icc_lt`)**: for any nonempty finite set `S`
   of primes and any `X : ℕ`, `#{1 ≤ n ≤ X : coprime to S} < δ_S * X + 2^(|S| - 1)`.
3. **Self-Contained Stirling & Legendre Inequalities**:
   - `stirling_log_factorial_lower`: `Q * log Q - Q ≤ log (Q!)`;
   - `stirling_log_factorial_upper`: `log ((k - 1)!) ≤ (k - 1/2) * log k - k + 1`;
   - `legendre_factorization_lower`: `n / (p - 1) - log n / log p - 1 ≤ v_p(n!)`.
4. **Lemma W(b) (`lemmaW_b_analytic`)**: full analytic size-weighted inequality (companion paper
   Lemma 16(b)) proved directly from `lemmaW_mult`.
5. **Tail Theorem (`tail_exclusion_ge_100000`)**: for every `l ≥ 3` and every composite block
   `(a, b)` of span `k ≥ 100,000` with `a > k ^ l`, `compositeProd a b` is NOT a perfect `l`-th
   power — parameterized ONLY by the two atomic textbook citations:
   - Montgomery–Vaughan (1973) explicit Brun–Titchmarsh (`π(x + y) - π(x) ≤ 2 y / log y`);
   - Dusart (2010) Theorem 6.9 (`π(x) ≤ (x / log x) * (1 + 3 / (2 * log x))`).
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. Universal `j = 6` Collision Budget (`collisionCount ≤ 2047` for ALL `l ≥ 3`) -/

private theorem l1BallCount_mono_N {J N1 N2 : ℕ} (hN : N1 ≤ N2) :
    l1BallCount J N1 ≤ l1BallCount J N2 := by
  unfold l1BallCount
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose i hN))

private theorem choose6_mul_720 (J : ℕ) :
    J.choose 6 * 720 = J * (J - 1) * (J - 2) * (J - 3) * (J - 4) * (J - 5) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose J 6
  have hfac6 : Nat.factorial 6 = 720 := by decide
  rw [hfac6, mul_comm] at h
  rw [← h]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  ring

private theorem choose6_1024 : (1024 : ℕ).choose 6 = 1577953087760896 :=
  Nat.eq_of_mul_eq_mul_right (by decide : 0 < 720) (by rw [choose6_mul_720])

private theorem choose2_1024 : (1024 : ℕ).choose 2 = 523776 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose 1024 2
  have h1 : Nat.descFactorial 1024 2 = 1024 * 1023 := by decide
  have h2 : Nat.factorial 2 = 2 := by decide
  rw [h1, h2] at h
  omega

private theorem choose3_1024 : (1024 : ℕ).choose 3 = 178433024 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose 1024 3
  have h1 : Nat.descFactorial 1024 3 = 1024 * 1023 * 1022 := by decide
  have h2 : Nat.factorial 3 = 6 := by decide
  rw [h1, h2] at h
  omega

private theorem l1BallCount_1024_gt_all_ge5 {l : ℕ} (hl : 5 ≤ l) :
    l ^ 6 < l1BallCount ((l - 1) / 2) 1024 := by
  let J := (l - 1) / 2
  change l ^ 6 < l1BallCount J 1024
  by_cases hl12 : l ≤ 12
  · by_cases hJ2 : J = 2
    · -- l ∈ {5, 6}: i = 2 term alone is 4 * C(1024, 2) * 1 = 2,095,104 > 6^6 = 46,656
      have hterm : 2 ^ 2 * (1024 : ℕ).choose 2 * J.choose 2 ≤ l1BallCount J 1024 := by
        unfold l1BallCount
        exact Finset.single_le_sum (f := fun i => 2 ^ i * (1024 : ℕ).choose i * J.choose i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      rw [choose2_1024, hJ2] at hterm
      rw [hJ2]
      have hl6 : l ≤ 6 := by omega
      have hpow : l ^ 6 ≤ 6 ^ 6 := Nat.pow_le_pow_left hl6 6
      have : (2 : ℕ).choose 2 = 1 := by decide
      rw [this] at hterm
      omega
    · -- l ∈ {7..12}, J ≥ 3: i = 3 term alone is 8 * C(1024, 3) * C(J, 3) ≥ 1,427,464,192 > 12^6 = 2,985,984
      have hJ3 : 3 ≤ J := by omega
      have hterm : 2 ^ 3 * (1024 : ℕ).choose 3 * J.choose 3 ≤ l1BallCount J 1024 := by
        unfold l1BallCount
        exact Finset.single_le_sum (f := fun i => 2 ^ i * (1024 : ℕ).choose i * J.choose i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hJ_c3 : 1 ≤ J.choose 3 := Nat.choose_pos hJ3
      rw [choose3_1024] at hterm
      have hpow : l ^ 6 ≤ 12 ^ 6 := Nat.pow_le_pow_left hl12 6
      have hmul : 2 ^ 3 * 178433024 * 1 ≤ 2 ^ 3 * 178433024 * J.choose 3 :=
        Nat.mul_le_mul_left _ hJ_c3
      omega
  · have hJ6 : 6 ≤ J := by omega
    have hterm_le : 2 ^ 6 * (1024 : ℕ).choose 6 * J.choose 6 ≤ l1BallCount J 1024 := by
      unfold l1BallCount
      exact Finset.single_le_sum (f := fun i => 2 ^ i * (1024 : ℕ).choose i * J.choose i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hJ_lb : J ^ 6 ≤ 6 ^ 6 * (J.choose 6 * 720) := by
      rw [choose6_mul_720]
      have hsub : J ≤ 6 * (J - 5) := by omega
      have hpow_le : J ^ 6 ≤ (6 * (J - 5)) ^ 6 := Nat.pow_le_pow_left hsub 6
      have h6p : (6 * (J - 5)) ^ 6 = 6 ^ 6 * (J - 5) ^ 6 := mul_pow 6 (J - 5) 6
      have hprod_ge : (J - 5) ^ 6 ≤ J * (J - 1) * (J - 2) * (J - 3) * (J - 4) * (J - 5) := by
        have h1 : J - 5 ≤ J := by omega
        have h2 : J - 5 ≤ J - 1 := by omega
        have h3 : J - 5 ≤ J - 2 := by omega
        have h4 : J - 5 ≤ J - 3 := by omega
        have h5 : J - 5 ≤ J - 4 := by omega
        have hp : (J - 5) ^ 6 = (J - 5) * (J - 5) * (J - 5) * (J - 5) * (J - 5) * (J - 5) := by ring
        rw [hp]
        gcongr
      calc
        J ^ 6 ≤ 6 ^ 6 * (J - 5) ^ 6 := by rw [← h6p]; exact hpow_le
        _ ≤ 6 ^ 6 * (J * (J - 1) * (J - 2) * (J - 3) * (J - 4) * (J - 5)) :=
          Nat.mul_le_mul_left _ hprod_ge
    have hl_le_3J : l ≤ 3 * J := by omega
    have hl6_le : l ^ 6 ≤ 729 * J ^ 6 := by
      have h1 : l ^ 6 ≤ (3 * J) ^ 6 := Nat.pow_le_pow_left hl_le_3J 6
      have h2 : (3 * J) ^ 6 = 729 * J ^ 6 := by ring
      omega
    have hconst : 720 * 6 ^ 6 * 729 < 2 ^ 6 * (1024 : ℕ).choose 6 := by
      rw [choose6_1024]; decide
    have hJpos : 0 < J ^ 6 := pow_pos (by omega) 6
    have hmul_lt : 720 * 6 ^ 6 * l ^ 6 < 720 * 6 ^ 6 * (2 ^ 6 * (1024 : ℕ).choose 6 * J.choose 6) := by
      calc
        720 * 6 ^ 6 * l ^ 6 ≤ 720 * 6 ^ 6 * (729 * J ^ 6) := Nat.mul_le_mul_left _ hl6_le
        _ = (720 * 6 ^ 6 * 729) * J ^ 6 := by ring
        _ < (2 ^ 6 * (1024 : ℕ).choose 6) * J ^ 6 := Nat.mul_lt_mul_of_pos_right hconst hJpos
        _ ≤ (2 ^ 6 * (1024 : ℕ).choose 6) * (6 ^ 6 * (J.choose 6 * 720)) :=
          Nat.mul_le_mul_left _ hJ_lb
        _ = 720 * 6 ^ 6 * (2 ^ 6 * (1024 : ℕ).choose 6 * J.choose 6) := by ring
    have hlt_term : l ^ 6 < 2 ^ 6 * (1024 : ℕ).choose 6 * J.choose 6 :=
      Nat.lt_of_mul_lt_mul_left hmul_lt
    exact lt_of_lt_of_le hlt_term hterm_le

/-- **Universal `j = 6` Collision Budget (`collisionCount_le_2047_six_primes`)**:
For EVERY exponent `l ≥ 3`, EVERY span `k ≥ 2`, EVERY `m > k ^ l`, and ANY 6-element set `S`,
`collisionCount l M (primesBelowFinset k \ S) ≤ 2047`. -/
theorem collisionCount_le_2047_six_primes {l k m : ℕ} [NeZero l] {M S : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hS6 : S.card = 6)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p) :
    collisionCount l M (primesBelowFinset k \ S) ≤ 2047 := by
  by_cases hl3 : l = 3
  · subst hl3
    have h := lemmaK_a_collisions (S := S) (by decide) hk hm hM hrough
    rw [hS6] at h; omega
  · by_cases hl4 : l = 4
    · subst hl4
      have h := lemmaK_a_collisions (S := S) (by decide) hk hm hM hrough
      rw [hS6] at h; omega
    · have hl5 : 5 ≤ l := by omega
      have hex := exists_disjoint_sameType_pairs l M (primesBelowFinset k \ S)
      dsimp only at hex
      rcases hex with ⟨hR_le, x, y, hxM, hyM, htau, hx_inj, hy_inj, hxy_disj⟩
      let N' := ∑ τ : (primesBelowFinset k \ S : Finset ℕ) → ZMod l,
        (typeFiber l M (primesBelowFinset k \ S) τ).card / 2
      have hball : l1BallCount ((l - 1) / 2) N' ≤ l ^ 6 := by
        have h := lemmaK_b (S := S) hl hk hm hM hrough x y hxM hyM htau hx_inj hy_inj hxy_disj
        rwa [hS6] at h
      have hN'_lt : N' < 1024 := by
        by_contra hge
        have hle := l1BallCount_mono_N (J := (l - 1) / 2) (by omega : 1024 ≤ N')
        have hgt := l1BallCount_1024_gt_all_ge5 hl5
        omega
      omega

/-! ## 2. Inclusion-Exclusion $S$-Rough Sieve (`card_coprime_Icc_lt`) -/

private theorem prod_one_sub_eq_sum_powerset {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ) :
    ∏ p ∈ S, (1 - f p) = ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem haT, Finset.prod_insert haT, pow_succ]
        ring
      · intro T1 hT1 T2 hT2 heq
        have ha1 : a ∉ T1 := fun h => ha (Finset.mem_powerset.mp hT1 h)
        have ha2 : a ∉ T2 := fun h => ha (Finset.mem_powerset.mp hT2 h)
        have h1 := congr_arg (fun U => U.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h1
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      rcases Finset.mem_image.mp hU2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a T))

private theorem card_odd_subsets {α : Type*} [DecidableEq α] (S : Finset α) (hS : 1 ≤ S.card) :
    (S.powerset.filter (fun T => Odd T.card)).card = 2 ^ (S.card - 1) := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let S' := S.erase a
  have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem ha
  have hbij : (S.powerset.filter (fun T => Odd T.card)).card = S'.powerset.card := by
    refine Finset.card_bij
      (fun T _ => T.erase a) ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hx.2⟩
    · intro T1 hT1 T2 hT2 heq
      have ho1 := (Finset.mem_filter.mp hT1).2
      have ho2 := (Finset.mem_filter.mp hT2).2
      by_cases ha1 : a ∈ T1 <;> by_cases ha2 : a ∈ T2
      · rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, heq]
      · exfalso
        have h1 : T1.card = (T1.erase a).card + 1 := (Finset.card_erase_add_one ha1).symm
        have h2 : T2.erase a = T2 := Finset.erase_eq_of_notMem ha2
        rw [heq, h2] at h1
        rcases ho1 with ⟨m, hm⟩; rcases ho2 with ⟨n, hn⟩; omega
      · exfalso
        have h2 : T2.card = (T2.erase a).card + 1 := (Finset.card_erase_add_one ha2).symm
        have h1 : T1.erase a = T1 := Finset.erase_eq_of_notMem ha1
        rw [← heq, h1] at h2
        rcases ho1 with ⟨m, hm⟩; rcases ho2 with ⟨n, hn⟩; omega
      · rw [Finset.erase_eq_of_notMem ha1, Finset.erase_eq_of_notMem ha2] at heq
        exact heq
    · intro U hU
      have hU_sub : U ⊆ S' := Finset.mem_powerset.mp hU
      have haU : a ∉ U := fun h => (Finset.mem_erase.mp (hU_sub h)).1 rfl
      have hU_S : U ⊆ S := Finset.Subset.trans hU_sub (Finset.erase_subset a S)
      by_cases hodd : Odd U.card
      · exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU_S, hodd⟩,
          Finset.erase_eq_of_notMem haU⟩
      · have heven : Even U.card := Nat.not_odd_iff_even.mp hodd
        refine ⟨insert a U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
          Finset.erase_insert haU⟩
        · exact Finset.insert_subset ha hU_S
        · rw [Finset.card_insert_of_notMem haU]
          rcases heven with ⟨m, hm⟩
          exact ⟨m, by omega⟩
  rw [hbij, Finset.card_powerset, hS'_card]

private theorem primes_prod_dvd_iff {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ T, p) ∣ n ↔ ∀ p ∈ T, p ∣ n := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_p : Nat.Prime a := hT a (Finset.mem_insert_self a s)
    have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hp_p := hs_p p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_p hp_p).mpr hne
    have hmul_iff : a * (∏ p ∈ s, p) ∣ n ↔ a ∣ n ∧ (∏ p ∈ s, p) ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hmul_iff, ih hs_p]
    simp only [Finset.mem_insert, forall_eq_or_imp]

/-- **Inclusion-Exclusion $S$-Rough Sieve (`card_coprime_Icc_lt`)**:
For any nonempty finite set `S` of primes and any `X : ℕ`,
`#{1 ≤ n ≤ X : ∀ p ∈ S, ¬ p ∣ n} < (∏ p ∈ S, (1 - 1 / p)) * X + 2 ^ (|S| - 1)`. -/
theorem card_coprime_Icc_lt {S : Finset ℕ} (hS_pos : 1 ≤ S.card) (hS_prime : ∀ p ∈ S, Nat.Prime p)
    (X : ℕ) :
    (((Finset.Icc 1 X).filter (fun n => ∀ p ∈ S, ¬ p ∣ n)).card : ℝ) <
      (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) * (X : ℝ) + (2 ^ (S.card - 1) : ℕ) := by
  let ind : ℕ → ℝ := fun n => if ∀ p ∈ S, ¬ p ∣ n then 1 else 0
  have hind_eq : ∀ n : ℕ, ind n = ∑ T ∈ S.powerset,
      (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ n then (1 : ℝ) else 0) := by
    intro n
    have hprod_ind : ind n = ∏ p ∈ S, ((1 : ℝ) - if p ∣ n then (1 : ℝ) else 0) := by
      dsimp only [ind]
      by_cases hall : ∀ p ∈ S, ¬ p ∣ n
      · rw [if_pos hall]
        symm
        refine Finset.prod_eq_one (f := fun p => (1 : ℝ) - if p ∣ n then (1 : ℝ) else 0) (fun p hp => ?_)
        simp [hall p hp]
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨p, hpS, hpn⟩
        symm
        refine Finset.prod_eq_zero (f := fun p => (1 : ℝ) - if p ∣ n then (1 : ℝ) else 0) hpS ?_
        simp [hpn]
    rw [hprod_ind, prod_one_sub_eq_sum_powerset]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    congr 1
    have hT_prime : ∀ p ∈ T, Nat.Prime p := fun p hp => hS_prime p (Finset.mem_powerset.mp hT hp)
    by_cases hdvd : (∏ p ∈ T, p) ∣ n
    · rw [if_pos hdvd]
      have hall := (primes_prod_dvd_iff hT_prime n).mp hdvd
      exact Finset.prod_eq_one (fun p hp => by simp [hall p hp])
    · rw [if_neg hdvd]
      have hnot : ¬ ∀ p ∈ T, p ∣ n := fun h => hdvd ((primes_prod_dvd_iff hT_prime n).mpr h)
      push Not at hnot
      rcases hnot with ⟨p, hpT, hnp⟩
      exact Finset.prod_eq_zero hpT (by simp [hnp])
  have hcard_sum : (((Finset.Icc 1 X).filter (fun n => ∀ p ∈ S, ¬ p ∣ n)).card : ℝ) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ((X / ∏ p ∈ T, p : ℕ) : ℝ) := by
    have h1 : (((Finset.Icc 1 X).filter (fun n => ∀ p ∈ S, ¬ p ∣ n)).card : ℝ) =
        ∑ n ∈ Finset.Icc 1 X, ind n := by
      simp [ind, Finset.sum_ite]
    rw [h1]
    simp_rw [hind_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    rw [← Finset.mul_sum]
    congr 1
    have hd_pos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp =>
      (hS_prime p (Finset.mem_powerset.mp hT hp)).pos)
    have hcnt : ((Finset.Icc 1 X).filter (fun n => (∏ p ∈ T, p) ∣ n)).card = X / (∏ p ∈ T, p) := by
      by_cases hX0 : X = 0
      · subst hX0; simp
      · simpa using card_multiples_Icc hd_pos le_rfl (by omega : 1 ≤ X)
    rw [← hcnt]
    simp [Finset.sum_ite]
  have hmain_sum : (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) * (X : ℝ) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ((X : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
    rw [prod_one_sub_eq_sum_powerset, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
    ring
  rw [hcard_sum, hmain_sum]
  have hdiff :
      (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ((X / ∏ p ∈ T, p : ℕ) : ℝ)) -
      (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ((X : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ))) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ (T.card + 1) *
        ((X : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) - ((X / ∏ p ∈ T, p : ℕ) : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [pow_succ]; ring
  have hrem_bds : ∀ T ∈ S.powerset,
      0 ≤ (X : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) - ((X / ∏ p ∈ T, p : ℕ) : ℝ) ∧
      (X : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) - ((X / ∏ p ∈ T, p : ℕ) : ℝ) < 1 := by
    intro T hT
    set d := ∏ p ∈ T, p
    have hd_pos_nat : 0 < d := Finset.prod_pos (fun p hp =>
      (hS_prime p (Finset.mem_powerset.mp hT hp)).pos)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
    have h1 : d * (X / d) ≤ X := Nat.mul_div_le X d
    have h2 : X < d * (X / d + 1) := by
      have hdiv := Nat.div_add_mod X d
      have hmod := Nat.mod_lt X hd_pos_nat
      rw [mul_add, mul_one]; omega
    have h1r : (d : ℝ) * ((X / d : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
    have h2r : (X : ℝ) < (d : ℝ) * (((X / d : ℕ) : ℝ) + 1) := by exact_mod_cast h2
    constructor
    · rw [sub_nonneg, le_div_iff₀ hd_pos]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; linarith
  have hlt_E :
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ (T.card + 1) *
        ((X : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) - ((X / ∏ p ∈ T, p : ℕ) : ℝ)) <
      ((2 ^ (S.card - 1) : ℕ) : ℝ) := by
    have hE_eq : ((2 ^ (S.card - 1) : ℕ) : ℝ) =
        ∑ T ∈ S.powerset, if Odd T.card then (1 : ℝ) else 0 := by
      rw [← card_odd_subsets S hS_pos]
      simp [Finset.sum_ite]
    rw [hE_eq]
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hsing_mem : ({a} : Finset ℕ) ∈ S.powerset :=
      Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha)
    refine Finset.sum_lt_sum ?_ ?_
    · intro T hT
      have ⟨hr0, hr1⟩ := hrem_bds T hT
      by_cases hodd : Odd T.card
      · rw [if_pos hodd]
        have hev : Even (T.card + 1) := hodd.add_one
        rw [hev.neg_one_pow, one_mul]; exact le_of_lt hr1
      · rw [if_neg hodd]
        have hev : Even T.card := Nat.not_odd_iff_even.mp hodd
        rw [pow_succ, hev.neg_one_pow]; linarith
    · refine ⟨{a}, hsing_mem, ?_⟩
      have ⟨_, hr1⟩ := hrem_bds {a} hsing_mem
      have hodd : Odd ({a} : Finset ℕ).card := by simp
      rw [if_pos hodd]
      have hev : Even (({a} : Finset ℕ).card + 1) := by simp
      rw [hev.neg_one_pow, one_mul]
      exact hr1
  linarith

/-! ## 3. Self-Contained Stirling & Legendre Inequalities -/

/-- Lower Stirling bound: `Q * log Q - Q ≤ log (Q!)` for every `Q ≥ 1`. -/
theorem stirling_log_factorial_lower :
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) * Real.log Q - Q ≤ ∑ i ∈ Finset.Icc 1 Q, Real.log i
  | 0, h => by omega
  | 1, _ => by simp
  | Q + 2, _ => by
    have ih := stirling_log_factorial_lower (Q + 1) (by omega)
    have hIcc : Finset.Icc 1 (Q + 2) = insert (Q + 2) (Finset.Icc 1 (Q + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hQ1_pos : (0 : ℝ) < (Q + 1 : ℕ) := by positivity
    have hQ2_pos : (0 : ℝ) < (Q + 2 : ℕ) := by positivity
    have hlog_step : Real.log ((Q + 2 : ℕ) : ℝ) - Real.log ((Q + 1 : ℕ) : ℝ) ≤
        1 / ((Q + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hQ2_pos.ne' hQ1_pos.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hQ2_pos hQ1_pos)
      have hcast : ((Q + 2 : ℕ) : ℝ) = ((Q + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast] at h ⊢
      have heq : (((Q + 1 : ℕ) : ℝ) + 1) / ((Q + 1 : ℕ) : ℝ) - 1 = 1 / ((Q + 1 : ℕ) : ℝ) := by
        field_simp; ring
      linarith
    have hmul : ((Q + 1 : ℕ) : ℝ) * (Real.log ((Q + 2 : ℕ) : ℝ) - Real.log ((Q + 1 : ℕ) : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_step hQ1_pos.le
      rwa [mul_one_div_cancel hQ1_pos.ne'] at this
    have hcast2 : ((Q + 2 : ℕ) : ℝ) = ((Q + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast2] at hmul ⊢
    linarith

/-- Elementary inequality `(1 - σ) * log (1 - σ) ≥ -σ` for `0 ≤ σ < 1`. -/
theorem one_sub_mul_log_ge {σ : ℝ} (hσ1 : σ < 1) :
    -σ ≤ (1 - σ) * Real.log (1 - σ) := by
  have hu : 0 < 1 - σ := by linarith
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hu)
  rw [one_div, Real.log_inv] at h
  have hm := mul_le_mul_of_nonneg_left h hu.le
  rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at hm
  linarith

/-- Helper: `2 * t ≤ Real.log ((1 + t) / (1 - t))` for `0 ≤ t < 1`, proved via
`g(x) = (1 + x) * exp(-x) - (1 - x) * exp(x)` with `g'(x) = x * (exp x - exp (-x)) ≥ 0`. -/
private theorem two_mul_le_log_one_add_div_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun x => (1 + x) * Real.exp (-x) - (1 - x) * Real.exp x
  have hderiv : ∀ x : ℝ, HasDerivAt g (x * (Real.exp x - Real.exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h3 : HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h4 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have hcomb := (h1.mul h2).sub (h3.mul h4)
    convert hcomb using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun x => (hderiv x).differentiableAt.continuousAt).continuousOn
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hderiv x).deriv]
      have hexp : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg (le_of_lt hx) (sub_nonneg.mpr hexp)
  have hg_nonneg : 0 ≤ g t := by
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht0 ht0
  have hmul : (1 - t) * Real.exp (2 * t) ≤ 1 + t := by
    have he : 0 < Real.exp t := Real.exp_pos t
    have h1 := mul_nonneg hg_nonneg he.le
    dsimp [g] at h1
    have hexp_cancel : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add]; simp
    have hexp_2t : Real.exp t * Real.exp t = Real.exp (2 * t) := by
      rw [← Real.exp_add, two_mul]
    nlinarith
  have hdiv : Real.exp (2 * t) ≤ (1 + t) / (1 - t) :=
    (le_div_iff₀ (by linarith : 0 < 1 - t)).mpr (by linarith)
  rw [← Real.log_exp (2 * t)]
  exact Real.log_le_log (Real.exp_pos _) hdiv

/-- Upper Stirling bound: `log ((k - 1)!) ≤ (k - 1/2) * log k - k + 1` for every `k ≥ 1`. -/
theorem stirling_log_factorial_upper :
    ∀ k : ℕ, 1 ≤ k →
      ∑ i ∈ Finset.Icc 1 (k - 1), Real.log i ≤ ((k : ℝ) - 1 / 2) * Real.log k - k + 1
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := stirling_log_factorial_upper (k + 1) (by omega)
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    change ∑ i ∈ Finset.Icc 1 (k + 1), Real.log i ≤ _
    rw [hIcc, Finset.sum_insert (by simp)]
    change ∑ i ∈ Finset.Icc 1 k, Real.log i ≤ _ at ih
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hk2_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    let t : ℝ := 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t < 1 := by
      dsimp [t]; rw [div_lt_one (by positivity)]; linarith
    have hlog := two_mul_le_log_one_add_div_one_sub ht0 ht1
    have hratio : (1 + t) / (1 - t) = ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      dsimp [t]
      have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hden : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hratio, Real.log_div hk2_pos.ne' hk1_pos.ne'] at hlog
    have hstep : 1 ≤ (((k + 1 : ℕ) : ℝ) + 1 / 2) *
        (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) + 1 / 2)
      have hlhs : (((k + 1 : ℕ) : ℝ) + 1 / 2) * (2 * t) = 1 := by
        dsimp [t]; field_simp
      linarith
    have hcast2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast2] at hstep ⊢
    linarith

private theorem factorization_factorial_div_step {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    n.factorial.factorization p = n / p + (n / p).factorial.factorization p := by
  have hsum : ∀ m : ℕ, m.factorial.factorization p = ∑ d ∈ Finset.Icc 1 m, d.factorization p := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih, Nat.factorial_succ,
        Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), Finsupp.add_apply]
  rw [hsum n, hsum (n / p)]
  let mults := (Finset.Icc 1 n).filter (fun d => p ∣ d)
  have hsplit : ∑ d ∈ Finset.Icc 1 n, d.factorization p = ∑ d ∈ mults, d.factorization p := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun d hd hnot => ?_)
    have hnd : ¬ p ∣ d := fun h => hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
    exact Nat.factorization_eq_zero_of_not_dvd hnd
  rw [hsplit]
  have hmults_eq : mults = (Finset.Icc 1 (n / p)).image (fun j => p * j) := by
    ext x
    simp only [mults, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hxn⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · by_contra h0; have : j = 0 := by omega
        subst this; simp at hx1
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact hxn)
    · rintro ⟨j, ⟨hj1, hjn⟩, rfl⟩
      have hmul_le : p * j ≤ n := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hjn
      exact ⟨⟨by nlinarith [hp.two_le], hmul_le⟩, dvd_mul_right p j⟩
  rw [hmults_eq, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  have hterm : ∀ j ∈ Finset.Icc 1 (n / p), (p * j).factorization p = 1 + j.factorization p := by
    intro j hj
    have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [Nat.factorization_mul hp.ne_zero hj0, Finsupp.add_apply, hp.factorization_self]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  simp

private theorem legendre_lower_nat {p : ℕ} (hp : Nat.Prime p) :
    ∀ n : ℕ, 1 ≤ n →
      n ≤ (p - 1) * n.factorial.factorization p + (p - 1) * (Nat.log p n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1
    by_cases hlt : n < p
    · have : p - 1 ≥ n := by omega
      have hge : (p - 1) * 1 ≤ (p - 1) * (Nat.log p n + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · let q := n / p
      have hq1 : 1 ≤ q := Nat.div_pos (by omega) hp.pos
      have hq_lt : q < n := Nat.div_lt_self (by omega) hp.one_lt
      have hih := ih q hq_lt hq1
      have hlog : Nat.log p n = Nat.log p q + 1 := by
        rw [Nat.log_of_one_lt_of_le hp.one_lt (by omega)]
      have hfac := factorization_factorial_div_step hp n
      have hdiv : p * q + n % p = n := by dsimp [q]; exact Nat.div_add_mod n p
      have hmod := Nat.mod_lt n hp.pos
      rw [hfac, hlog]
      have hstep : (p - 1) * (q + q.factorial.factorization p) + (p - 1) * (Nat.log p q + 1 + 1) =
          (p - 1) * q + ((p - 1) * q.factorial.factorization p + (p - 1) * (Nat.log p q + 1)) + (p - 1) := by
        ring
      have hq_fac : n / p = q := rfl
      rw [hq_fac, hstep]
      have hp1 : 1 ≤ p := hp.pos
      have hpq : p * q = (p - 1) * q + q := by
        cases p with
        | zero => omega
        | succ m => simp [Nat.succ_mul]
      omega

/-- **Legendre Lower Bound (`legendre_factorization_lower`)**:
For every prime `p` and `n ≥ 1`, `n / (p - 1) - log n / log p - 1 ≤ v_p(n!)`. -/
theorem legendre_factorization_lower {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) :
    (n : ℝ) / ((p : ℝ) - 1) - Real.log n / Real.log p - 1 ≤ (n.factorial.factorization p : ℝ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlog_le : (Nat.log p n : ℝ) ≤ Real.log n / Real.log p := by
    rw [le_div_iff₀ hlogp_pos]
    have hpow : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
    have hpow_r : ((p : ℝ) ^ Nat.log p n) ≤ (n : ℝ) := by exact_mod_cast hpow
    have hlog_pow := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) hpow_r
    rwa [Real.log_pow] at hlog_pow
  have hnat := legendre_lower_nat hp n hn
  have hreal : (n : ℝ) ≤ ((p : ℝ) - 1) * (n.factorial.factorization p : ℝ) +
      ((p : ℝ) - 1) * ((Nat.log p n : ℝ) + 1) := by
    have hp1 : 1 ≤ p := hp.pos
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub hp1
    have h1 : (n : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (n.factorial.factorization p : ℝ) +
        ((p - 1 : ℕ) : ℝ) * ((Nat.log p n : ℝ) + 1) := by exact_mod_cast hnat
    rwa [hcast] at h1
  have hdiv : (n : ℝ) / ((p : ℝ) - 1) ≤ (n.factorial.factorization p : ℝ) + (Nat.log p n : ℝ) + 1 := by
    rw [div_le_iff₀ hp1_pos]
    nlinarith
  linarith

/-! ## 4. Analytic Size-Weighted Inequality (Lemma W(b), Companion Paper Lemma 16(b)) -/

/-- **Lemma W(b) (`lemmaW_b_analytic`, companion paper Lemma 16(b))**:
For `l ≥ 3, k ≥ 2, m > k ^ l`, a nonempty set `S ⊆ primesBelowFinset k`, `O = primesBelowFinset k \ S`,
`E = 2 ^ (S.card - 1)`, `R ≥ collisionCount l M O`, and `s = (k - M.card) + O.card + R + E`,
whenever `s ≤ k - 1`:
`k * (η + λ) ≤ s * (log k + η) + (|S| - 1/2) * log k + 1 + λ + θ`. -/
theorem lemmaW_b_analytic {l k m R : ℕ} [NeZero l] {M S : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hS_pos : 1 ≤ S.card) (hS_sub : S ⊆ primesBelowFinset k)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hM_le_k : M.card ≤ k)
    (hR : collisionCount l M (primesBelowFinset k \ S) ≤ R)
    (hs_le : (k - M.card) + (primesBelowFinset k \ S).card + R + 2 ^ (S.card - 1) ≤ k - 1) :
    let δ : ℝ := ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))
    let η : ℝ := Real.log (1 / δ)
    let lam : ℝ := ∑ p ∈ S, Real.log p / ((p : ℝ) - 1)
    let θ : ℝ := ∑ p ∈ S, Real.log p
    let s : ℕ := (k - M.card) + (primesBelowFinset k \ S).card + R + 2 ^ (S.card - 1)
    (k : ℝ) * (η + lam) ≤
      (s : ℝ) * (Real.log k + η) + ((S.card : ℝ) - 1 / 2) * Real.log k + 1 + lam + θ := by
  intro δ η lam θ s
  let O := primesBelowFinset k \ S
  let E := 2 ^ (S.card - 1)
  have hE_pos : 1 ≤ E := Nat.one_le_two_pow
  have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp => (mem_primesBelowFinset.mp (hS_sub hp)).2
  have hδ_pos : 0 < δ := by
    refine Finset.prod_pos (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS_prime p hp).two_le
    have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  obtain ⟨U, hU_card, hU_pos, hU_cop, hU_dvd⟩ := lemmaW_mult (S := S) hl hk hm hM hR
  let Q := k - s
  have hQ1 : 1 ≤ Q := by omega
  have hQE_le_U : Q + E ≤ U.card := by
    have hU' : M.card - (primesBelowFinset k \ S).card - R ≤ U.card := hU_card
    dsimp only [Q, s, E]
    omega
  -- Sort U via orderEmbOfFin
  let e : Fin U.card ↪o ℕ := U.orderEmbOfFin rfl
  have he_mem : ∀ r : Fin U.card, e r ∈ U := fun r => U.orderEmbOfFin_mem rfl r
  -- Lower bound on each element u_r for r ≥ E: (r + 1 - E) / δ < u_r
  have hu_lb : ∀ (i : ℕ) (hi : i ∈ Finset.Icc 1 Q),
      ((i : ℝ) / δ) < (e ⟨E + i - 1, by
        have := Finset.mem_Icc.mp hi; omega⟩ : ℝ) := by
    intro i hi
    have hi_b := Finset.mem_Icc.mp hi
    let r : Fin U.card := ⟨E + i - 1, by omega⟩
    let X := e r
    have hsub_cop : (Finset.Icc 0 r.1).image (fun t => if h : t < U.card then e ⟨t, h⟩ else 0) ⊆
        (Finset.Icc 1 X).filter (fun n => ∀ p ∈ S, ¬ p ∣ n) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have ht_b := Finset.mem_Icc.mp ht
      have ht_lt : t < U.card := by have := r.2; omega
      rw [dif_pos ht_lt]
      have hmemU : e ⟨t, ht_lt⟩ ∈ U := he_mem ⟨t, ht_lt⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hU_pos _ hmemU, ?_⟩, ?_⟩
      · exact e.monotone (show (⟨t, ht_lt⟩ : Fin U.card) ≤ r from Fin.mk_le_mk.mpr ht_b.2)
      · intro p hpS
        have hp_p := hS_prime p hpS
        have hpnotO : p ∉ O := fun h => (Finset.mem_sdiff.mp h).2 hpS
        exact hU_cop _ hmemU p hp_p hpnotO
    have hinj : Set.InjOn (fun t => if h : t < U.card then e ⟨t, h⟩ else 0) (Finset.Icc 0 r.1 : Set ℕ) := by
      intro t1 ht1 t2 ht2 hxy
      have h1 : t1 < U.card := by have := (Finset.mem_Icc.mp ht1).2; have := r.2; omega
      have h2 : t2 < U.card := by have := (Finset.mem_Icc.mp ht2).2; have := r.2; omega
      simp only [dif_pos h1, dif_pos h2] at hxy
      exact congr_arg Fin.val (e.injective hxy)
    have hcard_ge : E + i ≤ ((Finset.Icc 1 X).filter (fun n => ∀ p ∈ S, ¬ p ∣ n)).card := by
      have hc := Finset.card_le_card hsub_cop
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hc
      have : r.1 + 1 - 0 = E + i := by dsimp [r]; omega
      omega
    have hsieve := card_coprime_Icc_lt hS_pos hS_prime X
    have hcard_r : (E : ℝ) + (i : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ∀ p ∈ S, ¬ p ∣ n)).card : ℝ) := by
      exact_mod_cast hcard_ge
    have hlt : (i : ℝ) < δ * (X : ℝ) := by
      have hE_cast : ((2 ^ (S.card - 1) : ℕ) : ℝ) = (E : ℝ) := rfl
      linarith
    exact (div_lt_iff₀ hδ_pos).mpr (by linarith)
  -- Sum of logs lower bound on U
  have hlogU_lb : (k : ℝ) * Real.log k - k + k * η - s * (Real.log k + η) ≤
      ∑ u ∈ U, Real.log u := by
    have hsum_U : ∑ u ∈ U, Real.log u = ∑ r : Fin U.card, Real.log (e r) := by
      symm
      refine Finset.sum_bij (fun r _ => e r) (fun r _ => he_mem r)
        (fun r1 _ r2 _ h => e.injective h) ?_ (fun _ _ => rfl)
      intro u hu
      have hmem : u ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hu
      rcases hmem with ⟨r, rfl⟩
      exact ⟨r, Finset.mem_univ r, rfl⟩
    rw [hsum_U]
    let subFin : Finset (Fin U.card) :=
      (Finset.Icc 1 Q).attach.image (fun i => ⟨E + i.1 - 1, by
        have := Finset.mem_Icc.mp i.2; omega⟩)
    have hsub_le : ∑ r ∈ subFin, Real.log (e r) ≤ ∑ r : Fin U.card, Real.log (e r) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ => ?_)
      exact Real.log_nonneg (by exact_mod_cast hU_pos _ (he_mem r))
    have hlog_Q : ∑ i ∈ Finset.Icc 1 Q, Real.log ((i : ℝ) / δ) ≤ ∑ r ∈ subFin, Real.log (e r) := by
      have hinj_i : Set.InjOn
          (fun i : {x // x ∈ Finset.Icc 1 Q} => (⟨E + i.1 - 1, by
            have := Finset.mem_Icc.mp i.2; omega⟩ : Fin U.card))
          ((Finset.Icc 1 Q).attach : Set _) := by
        intro i1 _ i2 _ heq
        have h1 := Finset.mem_Icc.mp i1.2
        have h2 := Finset.mem_Icc.mp i2.2
        have hv : E + i1.1 - 1 = E + i2.1 - 1 := congr_arg Fin.val heq
        exact Subtype.ext (by omega)
      rw [Finset.sum_image (fun i1 h1 i2 h2 h => hinj_i h1 h2 h)]
      rw [← Finset.sum_attach (Finset.Icc 1 Q)]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hi1 : (0 : ℝ) < (i.1 : ℝ) := by
        have := (Finset.mem_Icc.mp i.2).1; positivity
      exact Real.log_le_log (div_pos hi1 hδ_pos) (le_of_lt (hu_lb i.1 i.2))
    have hsplit_Q : ∑ i ∈ Finset.Icc 1 Q, Real.log ((i : ℝ) / δ) =
        (∑ i ∈ Finset.Icc 1 Q, Real.log i) + (Q : ℝ) * η := by
      have hterm : ∀ i ∈ Finset.Icc 1 Q, Real.log ((i : ℝ) / δ) = Real.log i + η := by
        intro i hi
        have hi0 : (i : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; positivity
        rw [Real.log_div hi0 hδ_pos.ne']
        dsimp [η]; rw [one_div, Real.log_inv]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
      simp [show Q + 1 - 1 = Q by omega]
    have hstirl := stirling_log_factorial_lower Q hQ1
    -- Q * log Q - Q + Q * η ≥ k * log k - k + k * η - s * (log k + η)
    have hσ_step : (k : ℝ) * Real.log k - k + k * η - s * (Real.log k + η) ≤
        (Q : ℝ) * Real.log Q - Q + Q * η := by
      have hk_pos : (0 : ℝ) < k := by positivity
      have hQ_eq : (Q : ℝ) = (k : ℝ) - (s : ℝ) := by
        dsimp [Q]; exact Nat.cast_sub (by omega)
      let σ : ℝ := (s : ℝ) / (k : ℝ)
      have hσ_lt1 : σ < 1 := by
        dsimp [σ]; rw [div_lt_one hk_pos]; exact_mod_cast (by omega : s < k)
      have h1σ : 1 - σ = (Q : ℝ) / (k : ℝ) := by
        dsimp [σ]; rw [hQ_eq]; field_simp
      have hineq := one_sub_mul_log_ge hσ_lt1
      rw [h1σ, Real.log_div (by positivity) hk_pos.ne'] at hineq
      have hm := mul_le_mul_of_nonneg_left hineq hk_pos.le
      have h1 : (k : ℝ) * (-σ) = -(s : ℝ) := by dsimp [σ]; field_simp
      have h2 : (k : ℝ) * ((Q : ℝ) / (k : ℝ) * (Real.log Q - Real.log k)) =
          (Q : ℝ) * (Real.log Q - Real.log k) := by field_simp
      rw [h1, h2] at hm
      have hQη : (Q : ℝ) * η = (k : ℝ) * η - (s : ℝ) * η := by rw [hQ_eq]; ring
      have hQlk : (Q : ℝ) * Real.log k = (k : ℝ) * Real.log k - (s : ℝ) * Real.log k := by
        rw [hQ_eq]; ring
      linarith
    linarith
  -- Upper bound on ∑ u ∈ U, log u from hU_dvd
  have hlogU_ub : ∑ u ∈ U, Real.log u ≤
      ((k : ℝ) - 1 / 2) * Real.log k - k + 1 - ((k : ℝ) - 1) * lam +
      (S.card : ℝ) * Real.log k + θ := by
    have hprod_le : (∏ u ∈ U, u : ℕ) ≤ ∏ p ∈ O, p ^ (k - 1).factorial.factorization p := by
      refine Nat.le_of_dvd ?_ hU_dvd
      exact Finset.prod_pos (fun p hp => pow_pos (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1).2.pos _)
    have hlog_U_eq : ∑ u ∈ U, Real.log u = Real.log ((∏ u ∈ U, u : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod (fun u hu => by have := hU_pos u hu; positivity)]
    have hlog_O_eq : Real.log ((∏ p ∈ O, p ^ (k - 1).factorial.factorization p : ℕ) : ℝ) =
        ∑ p ∈ O, ((k - 1).factorial.factorization p : ℝ) * Real.log p := by
      rw [Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl (fun p _ => by rw [Nat.cast_pow, Real.log_pow])
      · intro p hp
        have hp_pos := (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1).2.pos
        positivity
    have hU_le_O : ∑ u ∈ U, Real.log u ≤
        ∑ p ∈ O, ((k - 1).factorial.factorization p : ℝ) * Real.log p := by
      rw [hlog_U_eq, ← hlog_O_eq]
      exact Real.log_le_log (Nat.cast_pos.mpr (Finset.prod_pos hU_pos)) (by exact_mod_cast hprod_le)
    -- Split log((k-1)!) into primes in S and primes in O
    have hfac_split : ∑ i ∈ Finset.Icc 1 (k - 1), Real.log i =
        (∑ p ∈ S, ((k - 1).factorial.factorization p : ℝ) * Real.log p) +
        (∑ p ∈ O, ((k - 1).factorial.factorization p : ℝ) * Real.log p) := by
      have hfac_prod : (k - 1).factorial =
          ∏ p ∈ primesBelowFinset k, p ^ (k - 1).factorial.factorization p := by
        refine Nat.eq_of_factorization_eq (Nat.factorial_ne_zero _)
          (Finset.prod_ne_zero_iff.mpr fun p hp =>
            pow_ne_zero _ (mem_primesBelowFinset.mp hp).2.ne_zero) (fun q => ?_)
        rw [Nat.factorization_prod (fun p hp =>
          pow_ne_zero _ (mem_primesBelowFinset.mp hp).2.ne_zero), Finsupp.finsetSum_apply]
        by_cases hq : q ∈ primesBelowFinset k
        · rw [Finset.sum_eq_single q]
          · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (mem_primesBelowFinset.mp hq).2.factorization_self, mul_one]
          · intro p hp hne
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (mem_primesBelowFinset.mp hp).2.factorization,
              Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
          · intro h; exact absurd hq h
        · rw [Finset.sum_eq_zero]
          · by_cases hqp : Nat.Prime q
            · have hqk : k ≤ q := by
                by_contra hlt; exact hq (mem_primesBelowFinset.mpr ⟨by omega, hqp⟩)
              exact Nat.factorization_eq_zero_of_not_dvd (fun hd => by
                have hdvd_le : ∀ m, q ∣ m.factorial → q ≤ m := by
                  intro m; induction m with
                  | zero => intro h0; rw [Nat.factorial_zero] at h0; have := Nat.le_of_dvd (by decide) h0; have := hqp.two_le; omega
                  | succ m ih =>
                    intro h1; rw [Nat.factorial_succ] at h1
                    rcases hqp.dvd_mul.mp h1 with h1a | h1b
                    · exact Nat.le_of_dvd (Nat.succ_pos m) h1a
                    · exact Nat.le_succ_of_le (ih h1b)
                have := hdvd_le (k - 1) hd; omega)
            · exact Nat.factorization_eq_zero_of_not_prime _ hqp
          · intro p hp
            have hne : p ≠ q := fun h => hq (h ▸ hp)
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (mem_primesBelowFinset.mp hp).2.factorization,
              Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
      have hfac_Icc : (k - 1).factorial = ∏ i ∈ Finset.Icc 1 (k - 1), i := by
        induction (k - 1) with
        | zero => simp
        | succ m ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.prod_insert (by simp), ← ih, Nat.factorial_succ]
      have hdisj : Disjoint S O := Finset.disjoint_sdiff
      have hunion : S ∪ O = primesBelowFinset k := Finset.union_sdiff_of_subset hS_sub
      have hlhs : ∑ i ∈ Finset.Icc 1 (k - 1), Real.log i = Real.log (((k - 1).factorial : ℕ) : ℝ) := by
        rw [hfac_Icc, Nat.cast_prod, Real.log_prod]
        intro i hi; have := (Finset.mem_Icc.mp hi).1; positivity
      conv_lhs => rw [hlhs, hfac_prod, ← hunion]
      rw [Finset.prod_union hdisj, Nat.cast_mul, Real.log_mul]
      · congr 1 <;> (
          rw [Nat.cast_prod, Real.log_prod]
          · refine Finset.sum_congr rfl (fun p _ => by rw [Nat.cast_pow, Real.log_pow])
          · intro p hp
            have hp_p : Nat.Prime p := by
              first
              | exact hS_prime p hp
              | exact (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1).2
            have := hp_p.pos; positivity)
      · exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun p hp =>
          pow_ne_zero _ (hS_prime p hp).ne_zero))
      · exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun p hp =>
          pow_ne_zero _ (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1).2.ne_zero))
    have hS_lower : ((k : ℝ) - 1) * lam - (S.card : ℝ) * Real.log k - θ ≤
        ∑ p ∈ S, ((k - 1).factorial.factorization p : ℝ) * Real.log p := by
      have hterm : ∀ p ∈ S,
          ((k : ℝ) - 1) * (Real.log p / ((p : ℝ) - 1)) - Real.log k - Real.log p ≤
          ((k - 1).factorial.factorization p : ℝ) * Real.log p := by
        intro p hp
        have hp_p := hS_prime p hp
        have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp_p.one_lt)
        have hleg := legendre_factorization_lower hp_p (by omega : 1 ≤ k - 1)
        have hm := mul_le_mul_of_nonneg_right hleg hlogp_pos.le
        have hk1_le : 1 ≤ k := by omega
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1_le
        rw [hcast] at hm
        have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hlog_le : Real.log ((k : ℝ) - 1) ≤ Real.log k :=
          Real.log_le_log (by linarith) (by linarith)
        have hmul_div : ((k : ℝ) - 1) / ((p : ℝ) - 1) * Real.log p =
            ((k : ℝ) - 1) * (Real.log p / ((p : ℝ) - 1)) := by ring
        have hcancel : Real.log ((k : ℝ) - 1) / Real.log p * Real.log p =
            Real.log ((k : ℝ) - 1) := div_mul_cancel₀ _ hlogp_pos.ne'
        nlinarith
      have hsum := Finset.sum_le_sum hterm
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
      exact hsum
    have hstirl_up := stirling_log_factorial_upper k (by omega)
    linarith
  linarith

/-! ## 5. Concrete `j = 6` Log Enclosures & Tail Exclusion (`k ≥ 100,000`) -/

private theorem log_lower_of_pow_le {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b)
    (hpow : (2 : ℝ) ^ a ≤ x ^ b) :
    ((a : ℝ) / (b : ℝ)) * Real.log 2 ≤ Real.log x := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ a) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, div_le_iff₀ hb_pos]
  linarith

private theorem log_upper_of_pow_le {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b)
    (hpow : x ^ b ≤ (2 : ℝ) ^ a) :
    Real.log x ≤ ((a : ℝ) / (b : ℝ)) * Real.log 2 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlog := Real.log_le_log (pow_pos hx b) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ hb_pos]
  linarith

private theorem log_bounds_small_primes :
    (0.69314 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.69315 ∧
    (1.089 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.110 ∧
    (1.594 : ℝ) < Real.log 5 ∧ Real.log 5 < 1.618 ∧
    (1.940 : ℝ) < Real.log 7 ∧ Real.log 7 < 1.964 ∧
    (2.387 : ℝ) < Real.log 11 ∧ Real.log 11 < 2.427 ∧
    (2.564 : ℝ) < Real.log 13 ∧ Real.log 13 < 2.575 ∧
    (11.50 : ℝ) < Real.log 99998 ∧ Real.log 100000 < 11.53 := by
  have hl2_lo : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 0.69315 := by linarith [Real.log_two_lt_d9]
  have hl3_lo := log_lower_of_pow_le (x := 3) (by norm_num) (a := 11) (b := 7) (by omega) (by norm_num)
  have hl3_hi := log_upper_of_pow_le (x := 3) (by norm_num) (a := 8) (b := 5) (by omega) (by norm_num)
  have hl5_lo := log_lower_of_pow_le (x := 5) (by norm_num) (a := 23) (b := 10) (by omega) (by norm_num)
  have hl5_hi := log_upper_of_pow_le (x := 5) (by norm_num) (a := 7) (b := 3) (by omega) (by norm_num)
  have hl7_lo := log_lower_of_pow_le (x := 7) (by norm_num) (a := 14) (b := 5) (by omega) (by norm_num)
  have hl7_hi := log_upper_of_pow_le (x := 7) (by norm_num) (a := 17) (b := 6) (by omega) (by norm_num)
  have hl11_lo := log_lower_of_pow_le (x := 11) (by norm_num) (a := 31) (b := 9) (by omega) (by norm_num)
  have hl11_hi := log_upper_of_pow_le (x := 11) (by norm_num) (a := 7) (b := 2) (by omega) (by norm_num)
  have hl13_lo := log_lower_of_pow_le (x := 13) (by norm_num) (a := 37) (b := 10) (by omega) (by norm_num)
  have hl13_hi := log_upper_of_pow_le (x := 13) (by norm_num) (a := 26) (b := 7) (by omega) (by norm_num)
  have hl99998_lo := log_lower_of_pow_le (x := 99998) (by norm_num) (a := 83) (b := 5) (by omega) (by norm_num)
  have hl100000_hi := log_upper_of_pow_le (x := 100000) (by norm_num) (a := 133) (b := 8) (by omega) (by norm_num)
  refine ⟨hl2_lo, hl2_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Tail Exclusion Theorem (`tail_exclusion_ge_100000`, companion paper eq. (tail))**:
Eliminates `tail.py` completely in pure-kernel Lean 4!
Given ONLY the two atomic textbook bounds (Montgomery–Vaughan 1973 Brun–Titchmarsh and
Dusart 2010 Theorem 6.9), for EVERY exponent `l ≥ 3` and EVERY composite block `(a, b)` of span
`k = b - a + 1 ≥ 100,000` with `a > k ^ l`, `compositeProd a b` is NOT a perfect `l`-th power. -/
theorem tail_exclusion_ge_100000
    (hMV : ∀ x y : ℕ, 2 ≤ x → 2 ≤ y →
      (((Finset.Icc (x + 1) (x + y)).filter Nat.Prime).card : ℝ) ≤ 2 * (y : ℝ) / Real.log y)
    (hDusart : ∀ k : ℕ, 100000 ≤ k →
      ((primesBelowFinset k).card : ℝ) ≤ ((k : ℝ) / Real.log k) * (1 + 3 / (2 * Real.log k)))
    {a b l k : ℕ} (hl : 3 ≤ l) (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1) (hk : 100000 ≤ k) (ha : k ^ l < a) :
    ¬ IsPerfectPower l (compositeProd a b) := by
  intro hpow
  have : NeZero l := ⟨by omega⟩
  let S : Finset ℕ := {2, 3, 5, 7, 11, 13}
  have hS_card : S.card = 6 := by decide
  have hS_sub : S ⊆ primesBelowFinset k := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mem_primesBelowFinset.mpr ⟨by omega, by decide⟩
  have hT_win := compositeBlock_to_roughDeletedWindow hblk hk_eq
    (by have : k ≤ k ^ l := Nat.le_self_pow (by omega) k; omega) hpow
  let T := (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime
  let M := Finset.Icc a (a + k - 1) \ T
  have hab : a < b := hblk.2.2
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
  have hR_le : collisionCount l M (primesBelowFinset k \ S) ≤ 2047 :=
    collisionCount_le_2047_six_primes hl (by omega) ha hS_card hM_win hM_rough
  -- Bound D = k - M.card = T.card via Montgomery–Vaughan
  have hD_eq : k - M.card = T.card := by rw [hM_card]; exact Nat.sub_sub_self hT_le_k
  have hD_ub : (T.card : ℝ) ≤ 2 * ((k : ℝ) - 2) / Real.log ((k : ℝ) - 2) := by
    have ha2 : 2 ≤ a := by
      have : k ≤ k ^ l := Nat.le_self_pow (by omega) k
      omega
    have hk2 : 2 ≤ k - 2 := by omega
    have h1 := hMV a (k - 2) ha2 hk2
    have hEq : a + (k - 2) = b - 1 := by omega
    rw [hEq] at h1
    have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
    simpa [T, hcast] using h1
  -- Bound |O| = π(k - 1) - 6 via Dusart
  have hO_card : (primesBelowFinset k \ S).card = (primesBelowFinset k).card - 6 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub, hS_card]
  have h6_le_pi : 6 ≤ (primesBelowFinset k).card := by
    rw [← hS_card]; exact Finset.card_le_card hS_sub
  have hO_ub : ((primesBelowFinset k \ S).card : ℝ) ≤
      ((k : ℝ) / Real.log k) * (1 + 3 / (2 * Real.log k)) - 6 := by
    rw [hO_card, Nat.cast_sub h6_le_pi]
    linarith [hDusart k hk]
  -- Evaluate the j = 6 constants δ, η, lam, θ explicitly
  let δ : ℝ := ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))
  let η : ℝ := Real.log (1 / δ)
  let lam : ℝ := ∑ p ∈ S, Real.log p / ((p : ℝ) - 1)
  let θ : ℝ := ∑ p ∈ S, Real.log p
  have hδ_val : δ = 192 / 1001 := by
    dsimp [δ, S]; norm_num
  have hη_eq : η = Real.log 7 + Real.log 11 + Real.log 13 - 6 * Real.log 2 - Real.log 3 := by
    dsimp [η]; rw [hδ_val]
    have h1 : (1 : ℝ) / (192 / 1001) = (7 * 11 * 13 : ℝ) / (2 ^ 6 * 3) := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  have hlam_eq : lam = Real.log 2 + Real.log 3 / 2 + Real.log 5 / 4 +
      Real.log 7 / 6 + Real.log 11 / 10 + Real.log 13 / 12 := by
    dsimp [lam, S]; norm_num; ring
  have hθ_eq : θ = Real.log 2 + Real.log 3 + Real.log 5 +
      Real.log 7 + Real.log 11 + Real.log 13 := by
    dsimp [θ, S]; norm_num; ring
  obtain ⟨hl2_lo, hl2_hi, hl3_lo, hl3_hi, hl5_lo, hl5_hi, hl7_lo, hl7_hi,
          hl11_lo, hl11_hi, hl13_lo, hl13_hi, hl99_lo, hl100_hi⟩ := log_bounds_small_primes
  have hη_lo : (1.622 : ℝ) < η := by
    rw [hη_eq]; linarith [hl2_hi, hl3_hi, hl7_lo, hl11_lo, hl13_lo]
  have hη_hi : η < (1.72 : ℝ) := by
    rw [hη_eq]; linarith [hl2_lo, hl3_lo, hl7_hi, hl11_hi, hl13_hi]
  have hlam_lo : (2.411 : ℝ) < lam := by
    rw [hlam_eq]; linarith [hl2_lo, hl3_lo, hl5_lo, hl7_lo, hl11_lo, hl13_lo]
  have hlam_hi : lam < (2.46 : ℝ) := by
    rw [hlam_eq]; linarith [hl2_hi, hl3_hi, hl5_hi, hl7_hi, hl11_hi, hl13_hi]
  have hθ_hi : θ < (10.4 : ℝ) := by
    rw [hθ_eq]; linarith [hl2_hi, hl3_hi, hl5_hi, hl7_hi, hl11_hi, hl13_hi]
  clear hl2_lo hl2_hi hl3_lo hl3_hi hl5_lo hl5_hi hl7_lo hl7_hi hl11_lo hl11_hi hl13_lo hl13_hi
    hδ_val hη_eq hlam_eq hθ_eq
  -- Elementary bounds on log k, log(k - 2), log k / k for all k ≥ 100,000
  have hk_r : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2_r : (99998 : ℝ) ≤ (k : ℝ) - 2 := by linarith [hk_r]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [hk_r]
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith [hk2_r]
  have hlk2_lo : (11.50 : ℝ) < Real.log ((k : ℝ) - 2) :=
    lt_of_lt_of_le hl99_lo (Real.log_le_log (by norm_num) hk2_r)
  have hlk_lo : (11.50 : ℝ) < Real.log (k : ℝ) :=
    lt_of_lt_of_le hlk2_lo (Real.log_le_log hk2_pos (by linarith [hk_r]))
  have hlk2_pos : (0 : ℝ) < Real.log ((k : ℝ) - 2) := by linarith [hlk2_lo]
  have hlk_pos : (0 : ℝ) < Real.log (k : ℝ) := by linarith [hlk_lo]
  have hlk_le_lin : Real.log (k : ℝ) ≤ (11.53 / 100000) * (k : ℝ) := by
    have h1 : Real.log (k : ℝ) = Real.log 100000 + Real.log ((k : ℝ) / 100000) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; field_simp
    have h2 : Real.log ((k : ℝ) / 100000) ≤ (k : ℝ) / 100000 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith [h1, h2, hl100_hi, hk_r]
  have hlk_over_lk2 : Real.log (k : ℝ) / Real.log ((k : ℝ) - 2) ≤ 1.0001 := by
    have h1 : Real.log (k : ℝ) - Real.log ((k : ℝ) - 2) ≤ 2 / ((k : ℝ) - 2) := by
      rw [← Real.log_div hk_pos.ne' hk2_pos.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk2_pos)
      have heq : (k : ℝ) / ((k : ℝ) - 2) - 1 = 2 / ((k : ℝ) - 2) := by field_simp; ring
      linarith [h, heq]
    have h2 : 2 / ((k : ℝ) - 2) ≤ 2 / 99998 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk2_r
    rw [div_le_iff₀ hlk2_pos]
    linarith [h1, h2, hlk2_lo]
  -- Bound s = D + |O| + 2047 + 32
  let s : ℕ := (k - M.card) + (primesBelowFinset k \ S).card + 2047 + 2 ^ (S.card - 1)
  have hE_val : 2 ^ (S.card - 1) = 32 := by rw [hS_card]; decide
  have hs_ub : (s : ℝ) ≤
      2 * ((k : ℝ) - 2) / Real.log ((k : ℝ) - 2) +
      ((k : ℝ) / Real.log k) * (1 + 3 / (2 * Real.log k)) + 2073 := by
    have hs_cast : (s : ℝ) = (T.card : ℝ) + ((primesBelowFinset k \ S).card : ℝ) + 2047 + 32 := by
      dsimp [s]; rw [hD_eq, hE_val]; push_cast; ring
    linarith [hs_cast, hD_ub, hO_ub]
  -- First show s ≤ k - 1 (from σ < 0.35 < 1)
  have hs_lt_k : (s : ℝ) < (k : ℝ) - 1 := by
    have ht1 : 2 * ((k : ℝ) - 2) / Real.log ((k : ℝ) - 2) ≤ (2 / 11.50) * (k : ℝ) := by
      rw [div_le_iff₀ hlk2_pos]
      have : (2 / 11.50) * (k : ℝ) * 11.50 ≤ (2 / 11.50) * (k : ℝ) * Real.log ((k : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left hlk2_lo.le (by positivity)
      linarith [this]
    have ht2 : ((k : ℝ) / Real.log k) * (1 + 3 / (2 * Real.log k)) ≤
        ((1 / 11.50) * (1 + 3 / 23)) * (k : ℝ) := by
      have hfac1 : (k : ℝ) / Real.log k ≤ (1 / 11.50) * (k : ℝ) := by
        rw [div_le_iff₀ hlk_pos]
        have : (1 / 11.50) * (k : ℝ) * 11.50 ≤ (1 / 11.50) * (k : ℝ) * Real.log k :=
          mul_le_mul_of_nonneg_left hlk_lo.le (by positivity)
        linarith [this]
      have hfac2 : 1 + 3 / (2 * Real.log k) ≤ 1 + 3 / 23 := by
        have : 3 / (2 * Real.log k) ≤ 3 / 23 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hlk_lo])
        linarith [this]
      have hnn2 : 0 ≤ 1 + 3 / (2 * Real.log k) := by positivity
      calc
        ((k : ℝ) / Real.log k) * (1 + 3 / (2 * Real.log k))
            ≤ ((1 / 11.50) * (k : ℝ)) * (1 + 3 / 23) :=
              mul_le_mul hfac1 hfac2 hnn2 (by positivity)
        _ = ((1 / 11.50) * (1 + 3 / 23)) * (k : ℝ) := by ring
    linarith [hs_ub, ht1, ht2, hk_r]
  have hs_le_nat : s ≤ k - 1 := by
    have hk1_le : 1 ≤ k := by omega
    have h1 : (s : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk1_le]; simpa using hs_lt_k
    have h2 : s < k - 1 := by exact_mod_cast h1
    omega
  -- Apply Lemma W(b)!
  have hWb := lemmaW_b_analytic (R := 2047) (S := S) hl (by omega) ha
    (by rw [hS_card]; omega) hS_sub hM_win hM_le_k hR_le hs_le_nat
  dsimp only at hWb
  rw [hS_card] at hWb
  -- Show RHS of Lemma W(b) < k * (η + lam)
  have hpos_lk_η : 0 < Real.log (k : ℝ) + η := by linarith [hlk_lo, hη_lo]
  have hterm1 : (2 * ((k : ℝ) - 2) / Real.log ((k : ℝ) - 2)) * (Real.log k + η) ≤
      2.301 * (k : ℝ) := by
    have hle : (2 * ((k : ℝ) - 2) / Real.log ((k : ℝ) - 2)) * (Real.log k + η) ≤
        2 * (k : ℝ) * (Real.log k / Real.log ((k : ℝ) - 2) + η / Real.log ((k : ℝ) - 2)) := by
      have heq : 2 * (k : ℝ) * (Real.log k / Real.log ((k : ℝ) - 2) + η / Real.log ((k : ℝ) - 2)) =
          (2 * (k : ℝ) / Real.log ((k : ℝ) - 2)) * (Real.log k + η) := by field_simp
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ hpos_lk_η.le
      exact div_le_div_of_nonneg_right (by linarith [hk_r]) hlk2_pos.le
    have hη_div : η / Real.log ((k : ℝ) - 2) ≤ 1.72 / 11.50 := by
      rw [div_le_iff₀ hlk2_pos]
      have : (1.72 / 11.50) * 11.50 ≤ (1.72 / 11.50) * Real.log ((k : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left hlk2_lo.le (by norm_num)
      linarith [this, hη_hi]
    have hsum_le : Real.log k / Real.log ((k : ℝ) - 2) + η / Real.log ((k : ℝ) - 2) ≤ 1.1505 := by
      linarith [hlk_over_lk2, hη_div]
    have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * (k : ℝ))
    linarith [hle, hm]
  have hterm2 : (((k : ℝ) / Real.log k) * (1 + 3 / (2 * Real.log k))) * (Real.log k + η) ≤
      1.305 * (k : ℝ) := by
    have heq : (((k : ℝ) / Real.log k) * (1 + 3 / (2 * Real.log k))) * (Real.log k + η) =
        (k : ℝ) * ((1 + 3 / (2 * Real.log k)) * (1 + η / Real.log k)) := by
      field_simp
    rw [heq]
    have hf1 : 1 + 3 / (2 * Real.log k) ≤ 1 + 3 / 23 := by
      have : 3 / (2 * Real.log k) ≤ 3 / 23 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hlk_lo])
      linarith [this]
    have hf2 : 1 + η / Real.log k ≤ 1 + 1.72 / 11.50 := by
      have : η / Real.log k ≤ 1.72 / 11.50 := by
        rw [div_le_iff₀ hlk_pos]
        have : (1.72 / 11.50) * 11.50 ≤ (1.72 / 11.50) * Real.log k :=
          mul_le_mul_of_nonneg_left hlk_lo.le (by norm_num)
        linarith [this, hη_hi]
      linarith [this]
    have hmul : (1 + 3 / (2 * Real.log k)) * (1 + η / Real.log k) ≤
        (1 + 3 / 23) * (1 + 1.72 / 11.50) :=
      mul_le_mul hf1 hf2 (by positivity) (by positivity)
    have hmul_k := mul_le_mul_of_nonneg_left (le_trans hmul (by norm_num : (1 + 3 / 23 : ℝ) * (1 + 1.72 / 11.50) ≤ 1.305)) hk_pos.le
    linarith [hmul_k]
  have hterm3 : (2073 : ℝ) * (Real.log k + η) ≤ 0.28 * (k : ℝ) := by
    linarith [hlk_le_lin, hη_hi, hk_r]
  have hterm4 : ((6 : ℝ) - 1 / 2) * Real.log k + 1 + lam + θ ≤ 0.002 * (k : ℝ) := by
    linarith [hlk_le_lin, hlam_hi, hθ_hi, hk_r]
  have hs_mul : (s : ℝ) * (Real.log k + η) ≤
      (2 * ((k : ℝ) - 2) / Real.log ((k : ℝ) - 2) +
       ((k : ℝ) / Real.log k) * (1 + 3 / (2 * Real.log k)) + 2073) * (Real.log k + η) :=
    mul_le_mul_of_nonneg_right hs_ub hpos_lk_η.le
  have hRHS_ub :
      (s : ℝ) * (Real.log k + η) + ((6 : ℝ) - 1 / 2) * Real.log k + 1 + lam + θ ≤
      3.888 * (k : ℝ) := by
    linarith [hs_mul, hterm1, hterm2, hterm3, hterm4]
  have hLHS_lb : 4.033 * (k : ℝ) < (k : ℝ) * (η + lam) := by
    have : (4.033 : ℝ) < η + lam := by linarith [hη_lo, hlam_lo]
    have hm := mul_lt_mul_of_pos_left this hk_pos
    linarith [hm]
  change (k : ℝ) * (η + lam) ≤
    (s : ℝ) * (Real.log k + η) + (((6 : ℕ) : ℝ) - 1 / 2) * Real.log k + 1 + lam + θ at hWb
  norm_num at hWb
  linarith [hWb, hRHS_ub, hLHS_lb, hk_r]

end ConsecutiveComposites
