module

public import ConsecutiveComposites.Phase5LogAndSizeSound

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Complete Multi-Part Lemma Statements for Draft 2 (`PaperLemmasComplete.lean`)

Provides exact single-declaration conjunction statements matching Lemmas 15 (`lem:K`),
16 (`lem:W`, including the standalone general proof of part (a)), and 17 (`lem:C`) of
the companion paper (Draft 2), using `0 sorry`, `0 native_decide`, and standard axioms only.
-/

@[expose] public section

namespace ConsecutiveComposites

/-- Composite positive integers `≤ c` having no prime factor in `S`. -/
def roughCompositesUpTo (S : Finset ℕ) (c : ℕ) : Finset ℕ :=
  (Finset.Icc 4 c).filter (fun n => ¬ Nat.Prime n ∧ ∀ p ∈ S, ¬ p ∣ n)

private theorem l1BallCount_zero (J : ℕ) : l1BallCount J 0 = 1 := by
  unfold l1BallCount
  rw [Finset.sum_range_succ']
  simp

private theorem le_l1BallCount {J : ℕ} (hJ : 1 ≤ J) (n : ℕ) : n ≤ l1BallCount J n := by
  have hmem : 1 ∈ Finset.range (J + 1) := Finset.mem_range.mpr (by omega)
  have hterm : 2 ^ 1 * n.choose 1 * J.choose 1 ≤ l1BallCount J n := by
    unfold l1BallCount
    exact Finset.single_le_sum (f := fun i => 2 ^ i * n.choose i * J.choose i)
      (fun _ _ => Nat.zero_le _) hmem
  simp only [pow_one, Nat.choose_one_right] at hterm
  have h1 : n ≤ 2 * n * J := by nlinarith
  exact le_trans h1 hterm

/-- **Complete Lemma K (`lemmaK_complete`, companion paper Lemma 15, parts (a), (b), and (c))**:
For `l ≥ 3, k ≥ 2, m > k ^ l`, a rough window subset `M ⊆ [m, m + k - 1]`, and any finite set `S`:
- **(a)** `J * ∑_τ n_τ (n_τ - 1) ≤ l ^ |S| - 1` and `R ≤ (l ^ |S| - 1) / (2 * J)`;
- **(b)** `R ≤ 2 * N`, where `N` is the largest integer satisfying `l1BallCount J N ≤ l ^ |S|`;
- **(c)** when `l = 3`, `n_0 * (n_0 + 1) + ∑_{τ ≠ 0} n_τ * n_{-τ} ≤ 2 * 3 ^ |S|`. -/
theorem lemmaK_complete {l k m : ℕ} [NeZero l] {M S : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p) :
    let O := primesBelowFinset k \ S
    let J := (l - 1) / 2
    (J * (∑ τ : O → ZMod l, (typeFiber l M O τ).card * ((typeFiber l M O τ).card - 1)) ≤
      l ^ S.card - 1) ∧
    (collisionCount l M O ≤ (l ^ S.card - 1) / (2 * J)) ∧
    (∃ N : ℕ, l1BallCount J N ≤ l ^ S.card ∧
      (∀ n : ℕ, l1BallCount J n ≤ l ^ S.card → n ≤ N) ∧
      collisionCount l M O ≤ 2 * N) ∧
    (l = 3 →
      let n0 := (typeFiber 3 M O 0).card
      n0 * (n0 + 1) +
        (∑ τ ∈ (Finset.univ : Finset (O → ZMod 3)).erase 0,
          (typeFiber 3 M O τ).card * (typeFiber 3 M O (-τ)).card) ≤
        2 * 3 ^ S.card) := by
  intro O J
  refine ⟨lemmaK_a (S := S) hl hk hm hM hrough,
    lemmaK_a_collisions (S := S) hl hk hm hM hrough, ?_, ?_⟩
  · have hJ1 : 1 ≤ J := by dsimp [J]; omega
    let Bset : Finset ℕ := (Finset.range (l ^ S.card + 1)).filter (fun n => l1BallCount J n ≤ l ^ S.card)
    have h0mem : 0 ∈ Bset := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [l1BallCount_zero]
      exact Nat.one_le_pow _ _ (by omega)
    have hBne : Bset.Nonempty := ⟨0, h0mem⟩
    let N := Bset.max' hBne
    have hN_mem : N ∈ Bset := Finset.max'_mem Bset hBne
    have hN_le : l1BallCount J N ≤ l ^ S.card := (Finset.mem_filter.mp hN_mem).2
    have hN_max : ∀ n : ℕ, l1BallCount J n ≤ l ^ S.card → n ≤ N := by
      intro n hn
      have hn_le : n ≤ l ^ S.card := le_trans (le_l1BallCount hJ1 n) hn
      exact Finset.le_max' Bset n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩)
    obtain ⟨hR_le, x, y, hxM, hyM, htau, hx_inj, hy_inj, hxy_disj⟩ :=
      exists_disjoint_sameType_pairs l M O
    have hball : l1BallCount J (∑ τ : O → ZMod l, (typeFiber l M O τ).card / 2) ≤ l ^ S.card :=
      lemmaK_b (S := S) hl hk hm hM hrough x y hxM hyM htau hx_inj hy_inj hxy_disj
    have hN'_le_N := hN_max _ hball
    exact ⟨N, hN_le, hN_max, le_trans hR_le (Nat.mul_le_mul_left 2 hN'_le_N)⟩
  · intro hl3
    subst hl3
    exact lemmaK_c (S := S) hk hm hM hrough

/-- **Lemma W(a) (`lemmaW_a`, companion paper Lemma 16(a) at full generality)**:
For `l ≥ 3, k ≥ 2, m > k ^ l`, `S ⊆ primesBelowFinset k`, `O = primesBelowFinset k \ S`,
`M ⊆ [m, m + k - 1]`, `R ≥ collisionCount l M O`, and any cutoff `g_beta ≥ k` with
`1 + |O| + |roughCompositesUpTo S g_beta| ≤ |M| - |O| - R`,
`∑_{p ∈ O} log p + ∑_{g ∈ roughCompositesUpTo S g_beta} log g ≤ ∑_{p ∈ O} v_p((k - 1)!) * log p`. -/
theorem lemmaW_a {l k m R g_beta : ℕ} [NeZero l] {M S : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hS_sub : S ⊆ primesBelowFinset k)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hR : collisionCount l M (primesBelowFinset k \ S) ≤ R)
    (hg_ge : k ≤ g_beta)
    (hg_card : 1 + (primesBelowFinset k \ S).card + (roughCompositesUpTo S g_beta).card ≤
      M.card - (primesBelowFinset k \ S).card - R) :
    let O := primesBelowFinset k \ S
    (∑ p ∈ O, Real.log (p : ℝ)) + (∑ g ∈ roughCompositesUpTo S g_beta, Real.log (g : ℝ)) ≤
      ∑ p ∈ O, (((k - 1).factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  intro O
  obtain ⟨U, hU_card, hU_pos, hU_cop, hU_dvd⟩ := lemmaW_mult (S := S) hl hk hm hM hR
  let G := roughCompositesUpTo S g_beta
  let A : Finset ℕ := ({1} : Finset ℕ) ∪ O ∪ G
  have hdisj_1_O : Disjoint ({1} : Finset ℕ) O := by
    rw [Finset.disjoint_left]
    intro x h1 hO
    rw [Finset.mem_singleton] at h1
    subst h1
    exact (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hO).1).2.ne_one rfl
  have hdisj_1O_G : Disjoint (({1} : Finset ℕ) ∪ O) G := by
    rw [Finset.disjoint_left]
    intro x hx hG
    rcases Finset.mem_filter.mp hG with ⟨hIcc, hnp, _⟩
    have h4 : 4 ≤ x := (Finset.mem_Icc.mp hIcc).1
    rcases Finset.mem_union.mp hx with h1 | hO
    · rw [Finset.mem_singleton] at h1; omega
    · exact hnp (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hO).1).2
  have hA_card : A.card = 1 + O.card + G.card := by
    dsimp only [A]
    rw [Finset.card_union_of_disjoint hdisj_1O_G, Finset.card_union_of_disjoint hdisj_1_O,
      Finset.card_singleton]
  have hA_le_U : A.card ≤ U.card := by
    rw [hA_card]
    exact le_trans hg_card hU_card
  have hA_pos : ∀ x ∈ A, 1 ≤ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1O | hG
    · rcases Finset.mem_union.mp h1O with h1 | hO
      · rw [Finset.mem_singleton] at h1; omega
      · exact (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hO).1).2.pos
    · have h4 : 4 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hG).1).1
      omega
  have hAU_le : ∀ x ∈ A \ U, x ≤ g_beta := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1 with h1O | hG
    · rcases Finset.mem_union.mp h1O with h1 | hO
      · rw [Finset.mem_singleton] at h1; omega
      · have hlt : x < k := (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hO).1).1
        omega
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hG).1).2
  have hUA_gt : ∀ u ∈ U \ A, g_beta < u := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huU, huNotA⟩
    by_contra hle
    have hu_le : u ≤ g_beta := by omega
    have hu_pos := hU_pos u huU
    by_cases hu1 : u = 1
    · exact huNotA (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hu1)))
    · by_cases hu_pr : Nat.Prime u
      · have huO : u ∈ O := by
          by_contra hnotO
          exact hU_cop u huU u hu_pr hnotO dvd_rfl
        exact huNotA (Finset.mem_union_left _ (Finset.mem_union_right _ huO))
      · have hu4 : 4 ≤ u := by
          have : u ≠ 2 := fun h => hu_pr (h ▸ (by decide : Nat.Prime 2))
          have : u ≠ 3 := fun h => hu_pr (h ▸ (by decide : Nat.Prime 3))
          omega
        have hnd_S : ∀ p ∈ S, ¬ p ∣ u := by
          intro p hp
          have hp_pr : Nat.Prime p := (mem_primesBelowFinset.mp (hS_sub hp)).2
          have hp_notO : p ∉ O := fun h => (Finset.mem_sdiff.mp h).2 hp
          exact hU_cop u huU p hp_pr hp_notO
        have huG : u ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu4, hu_le⟩, hu_pr, hnd_S⟩
        exact huNotA (Finset.mem_union_right _ huG)
  have hexch := sum_log_exchange (by omega : 1 ≤ g_beta) hA_le_U hA_pos hAU_le hUA_gt
  have hA_sum : ∑ x ∈ A, Real.log (x : ℝ) =
      (∑ p ∈ O, Real.log (p : ℝ)) + (∑ g ∈ G, Real.log (g : ℝ)) := by
    dsimp only [A]
    rw [Finset.sum_union hdisj_1O_G, Finset.sum_union hdisj_1_O, Finset.sum_singleton]
    simp
  have hprod_pos : (0 : ℝ) < ((∏ u ∈ U, u : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos (fun u hu => hU_pos u hu))
  have hU_log : ∑ u ∈ U, Real.log (u : ℝ) = Real.log ((∏ u ∈ U, u : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod (fun u hu => (Nat.cast_pos.mpr (hU_pos u hu)).ne')]
  have hO_prod_pos : 0 < ∏ p ∈ O, p ^ ((k - 1).factorial.factorization p) :=
    Finset.prod_pos (fun p hp => pow_pos (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1).2.pos _)
  have hle_prod : (∏ u ∈ U, u) ≤ ∏ p ∈ O, p ^ ((k - 1).factorial.factorization p) :=
    Nat.le_of_dvd hO_prod_pos hU_dvd
  have hlog_le := Real.log_le_log hprod_pos (by exact_mod_cast hle_prod :
    ((∏ u ∈ U, u : ℕ) : ℝ) ≤ ((∏ p ∈ O, p ^ ((k - 1).factorial.factorization p) : ℕ) : ℝ))
  have hO_log : Real.log ((∏ p ∈ O, p ^ ((k - 1).factorial.factorization p) : ℕ) : ℝ) =
      ∑ p ∈ O, (((k - 1).factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact (Nat.cast_pos.mpr (pow_pos (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1).2.pos _)).ne'
  linarith

/-- **Complete Lemma W (`lemmaW_complete`, companion paper Lemma 16, eq. `(W0)` and parts (a), (b))**:
Single-declaration conjunction of eq. `(W0)` (exact cardinality `t = |M| - |O| - R`, divisibility,
and logarithmic inequality), part `(a)` (`lemmaW_a`), and part `(b)` (`lemmaW_b_analytic`). -/
theorem lemmaW_complete {l k m R : ℕ} [NeZero l] {M S : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hS_sub : S ⊆ primesBelowFinset k)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hR : collisionCount l M (primesBelowFinset k \ S) ≤ R) :
    let O := primesBelowFinset k \ S
    let t := M.card - O.card - R
    (∃ U : Finset ℕ,
      U.card = t ∧
      (∀ u ∈ U, 0 < u) ∧
      (∀ u ∈ U, ∀ q, Nat.Prime q → q ∉ O → ¬ (q ∣ u)) ∧
      ((∏ u ∈ U, u) ∣ ∏ p ∈ O, p ^ ((k - 1).factorial.factorization p)) ∧
      (∑ u ∈ U, Real.log (u : ℝ) ≤
        ∑ p ∈ O, (((k - 1).factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ))) ∧
    (∀ g_beta : ℕ, k ≤ g_beta →
      1 + O.card + (roughCompositesUpTo S g_beta).card ≤ t →
      (∑ p ∈ O, Real.log (p : ℝ)) + (∑ g ∈ roughCompositesUpTo S g_beta, Real.log (g : ℝ)) ≤
        ∑ p ∈ O, (((k - 1).factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) ∧
    (1 ≤ S.card →
      (k - M.card) + O.card + R + 2 ^ (S.card - 1) ≤ k - 1 →
      let δ : ℝ := ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))
      let η : ℝ := Real.log (1 / δ)
      let lam : ℝ := ∑ p ∈ S, Real.log p / ((p : ℝ) - 1)
      let θ : ℝ := ∑ p ∈ S, Real.log p
      let s : ℕ := (k - M.card) + O.card + R + 2 ^ (S.card - 1)
      (k : ℝ) * (η + lam) ≤
        (s : ℝ) * (Real.log k + η) + ((S.card : ℝ) - 1 / 2) * Real.log k + 1 + lam + θ) := by
  intro O t
  have hM_le_k : M.card ≤ k := by
    have hsub : M ⊆ Finset.Icc m (m + k - 1) :=
      fun x hx => Finset.mem_Icc.mpr (hM x hx)
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega
  refine ⟨?_, fun g_beta hg1 hg2 => lemmaW_a hl hk hm hS_sub hM hR hg1 hg2,
    fun hS_pos hs_le => lemmaW_b_analytic hl hk hm hS_pos hS_sub hM hM_le_k hR hs_le⟩
  obtain ⟨U0, hU0_card, hU0_pos, hU0_cop, hU0_dvd⟩ := lemmaW_mult (S := S) hl hk hm hM hR
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hU0_card
  have hU_pos : ∀ u ∈ U, 0 < u := fun u hu => hU0_pos u (hU_sub hu)
  have hU_cop : ∀ u ∈ U, ∀ q, Nat.Prime q → q ∉ O → ¬ (q ∣ u) :=
    fun u hu => hU0_cop u (hU_sub hu)
  have hU_dvd : (∏ u ∈ U, u) ∣ ∏ p ∈ O, p ^ ((k - 1).factorial.factorization p) :=
    dvd_trans (Finset.prod_dvd_prod_of_subset U U0 id hU_sub) hU0_dvd
  have hU_log_le : ∑ u ∈ U, Real.log (u : ℝ) ≤
      ∑ p ∈ O, (((k - 1).factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have hprod_pos : (0 : ℝ) < ((∏ u ∈ U, u : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos (fun u hu => hU_pos u hu))
    have hU_log : ∑ u ∈ U, Real.log (u : ℝ) = Real.log ((∏ u ∈ U, u : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod (fun u hu => (Nat.cast_pos.mpr (hU_pos u hu)).ne')]
    have hO_prod_pos : 0 < ∏ p ∈ O, p ^ ((k - 1).factorial.factorization p) :=
      Finset.prod_pos (fun p hp => pow_pos (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1).2.pos _)
    have hle_prod : (∏ u ∈ U, u) ≤ ∏ p ∈ O, p ^ ((k - 1).factorial.factorization p) :=
      Nat.le_of_dvd hO_prod_pos hU_dvd
    have hlog_le := Real.log_le_log hprod_pos (by exact_mod_cast hle_prod :
      ((∏ u ∈ U, u : ℕ) : ℝ) ≤ ((∏ p ∈ O, p ^ ((k - 1).factorial.factorization p) : ℕ) : ℝ))
    have hO_log : Real.log ((∏ p ∈ O, p ^ ((k - 1).factorial.factorization p) : ℕ) : ℝ) =
        ∑ p ∈ O, (((k - 1).factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Nat.cast_pow, Real.log_pow]
      · intro p hp
        exact (Nat.cast_pos.mpr (pow_pos (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1).2.pos _)).ne'
    linarith
  exact ⟨U, hU_card, hU_pos, hU_cop, hU_dvd, hU_log_le⟩

/-- **Complete Lemma C (`lemmaC_complete`, companion paper Lemma 17, eqs. `(C2)`, `(C1)`, and `2D ≥ V(k)`)**:
Single-declaration conjunction of all three inequalities of Lemma 17 for `l = 3, k ≥ 4, a > k ^ 3`. -/
theorem lemmaC_complete {a k : ℕ} {T S : Finset ℕ}
    (hk : 4 ≤ k) (ha : k ^ 3 < a)
    (hw : IsRoughDeletedPowerWindow 3 a k T) :
    let M := Finset.Icc a (a + k - 1) \ T
    let O := primesBelowFinset k \ S
    let n0 : ℤ := (typeFiber 3 M O 0).card
    let n1 : ℤ := (M.filter (fun x => (O.filter (fun p => (x.factorization p : ZMod 3) ≠ 0)).card = 1)).card
    let Opos := O.filter (fun p => (M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)).Nonempty)
    let H : ℤ := ∑ p ∈ O, ((M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)).card : ℤ)
    let B : ℤ := ((3 ^ (S.card + 1) - 1) / 2 : ℕ)
    (n1 ≤ (Opos.card : ℤ) + B - n0 ^ 2) ∧
    (2 * (M.card : ℤ) ≤ H + (Opos.card : ℤ) + B + 2 * n0 - n0 ^ 2) ∧
    (∀ S' : Finset ℕ,
      let O' := primesBelowFinset k \ S'
      (2 * (k : ℤ) - (∑ p ∈ O', (gamma3 p k : ℤ)) - (O'.card : ℤ) -
        (((3 ^ (S'.card + 1) + 1) / 2 : ℕ) : ℤ)) ≤ 2 * (T.card : ℤ)) := by
  have h1 := lemmaC_cube_count (S := S) hk ha hw
  exact ⟨h1.1, h1.2, fun S' => lemmaC_cube_V (S := S') hk ha hw⟩

end ConsecutiveComposites
