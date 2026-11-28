module

public import ConsecutiveComposites.SpanExclusionsAndMain
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.BigOperators

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Deletion Bound, Collision Bounds (Lemma K), Size-Weighted Inequality (Lemma W₀),
# Cube Count Inequality (Lemma C), and Exponent Bound (Lemma Q)

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms only) of the
self-contained combinatorial and number-theoretic lemmas in Section 4.4 of the companion paper:

1. **Step 3 Deletion Bound (`erdos_deletion_bound`)**: from any finite set `X ⊆ [a, a + w - 1]`
   (`a ≥ 1`) and finite set of primes `P`, removing at most `|P|` elements leaves `X' ⊆ X`
   with `∑ x ∈ X', x.factorization p ≤ (w - 1).factorial.factorization p` for every `p ∈ P`.
2. **Lemma K (`lemmaK_a`, `lemmaK_a_collisions`, `lemmaK_b`, `lemmaK_c`)**: all three parts of
   the collision bound for `l ≥ 3, k ≥ 2, m > k ^ l`, proved directly from
   `lemmaS_distinct_class_sums`.
3. **Lemma W (`lemmaW_mult`)**: multiplicative form of the size-weighted inequality (eq. (W0)).
4. **Lemma C (`lemmaC_cube_count`, `lemmaC_cube_V`)**: all three cube count inequalities for
   `l = 3, k ≥ 4, a > k ^ 3` (`(C2)`, `(C1)`, and `2 * D ≥ V(k)`).
5. **Lemma Q (`lemmaQ_choose_le_pow`, `lemmaQ_step_mono`, `lemmaQ_gt_for_all_ge`)**: the exponent
   bound `Nat.choose (N + q - 2) (q - 1) ≤ q ^ j` and its monotonicity cutoff `q < L`.
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. Step 3 Deletion Bound (`erdos_deletion_bound`) -/

private theorem sum_factorization_Icc_le_factorial (n p : ℕ) (_hp : Nat.Prime p) :
    ∑ d ∈ Finset.Icc 1 n, d.factorization p = n.factorial.factorization p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply]

/-- **Step 3 Deletion Bound (`erdos_deletion_bound`, Erdős 1955 / Erdős–Selfridge 1975)**:
If `X ⊆ [a, a + w - 1]` with `1 ≤ a` and `P` is a finite set of primes, there exists `X' ⊆ X`
with `X.card - P.card ≤ X'.card` such that for every `p ∈ P`,
`∑ x ∈ X', x.factorization p ≤ (w - 1).factorial.factorization p`. -/
theorem erdos_deletion_bound {X P : Finset ℕ} {a w : ℕ}
    (ha : 1 ≤ a) (hX : ∀ x ∈ X, a ≤ x ∧ x ≤ a + w - 1)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    ∃ X' ⊆ X, X.card - P.card ≤ X'.card ∧
      ∀ p ∈ P, ∑ x ∈ X', x.factorization p ≤ (w - 1).factorial.factorization p := by
  by_cases hXe : X.Nonempty
  · classical
    choose f hf_mem hf_max using fun p : ℕ =>
      Finset.exists_max_image X (fun x => x.factorization p) hXe
    let del : Finset ℕ := P.image f
    refine ⟨X \ del, Finset.sdiff_subset, ?_, ?_⟩
    · have hcard_del : del.card ≤ P.card := Finset.card_image_le
      have hsub := Finset.le_card_sdiff del X
      omega
    · intro p hp
      have hp_prime : Nat.Prime p := hP p hp
      let xp := f p
      have hxp_mem : xp ∈ X := hf_mem p
      have hxp_del : xp ∈ del := Finset.mem_image_of_mem f hp
      have hxp_bounds : a ≤ xp ∧ xp ≤ a + w - 1 := hX xp hxp_mem
      let Xlt := (X \ del).filter (fun x => x < xp)
      let Xgt := (X \ del).filter (fun x => xp < x)
      have hpart : X \ del = Xlt ∪ Xgt := by
        ext x
        simp only [Xlt, Xgt, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxX, hxdel⟩
          have hne : x ≠ xp := fun heq => hxdel (heq ▸ hxp_del)
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨⟨hxX, hxdel⟩, h⟩
          · exact Or.inr ⟨⟨hxX, hxdel⟩, h⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint Xlt Xgt := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have hlt := (Finset.mem_filter.mp h1).2
        have hgt := (Finset.mem_filter.mp h2).2
        omega
      rw [hpart, Finset.sum_union hdisj]
      have hlt_le : ∑ x ∈ Xlt, x.factorization p ≤ (xp - a).factorial.factorization p := by
        rw [← sum_factorization_Icc_le_factorial (xp - a) p hp_prime]
        have hstep1 : ∑ x ∈ Xlt, x.factorization p ≤ ∑ x ∈ Xlt, (xp - x).factorization p := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have hx_sdiff := (Finset.mem_filter.mp hx).1
          have hx_lt : x < xp := (Finset.mem_filter.mp hx).2
          have hx_X : x ∈ X := (Finset.mem_sdiff.mp hx_sdiff).1
          have hle_max : x.factorization p ≤ xp.factorization p := hf_max p x hx_X
          have hdvd_x : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
          have hdvd_xp : p ^ x.factorization p ∣ xp :=
            dvd_trans (Nat.pow_dvd_pow p hle_max) (Nat.ordProj_dvd xp p)
          have hdvd_sub : p ^ x.factorization p ∣ xp - x := Nat.dvd_sub hdvd_xp hdvd_x
          exact (hp_prime.pow_dvd_iff_le_factorization (by omega)).mp hdvd_sub
        refine le_trans hstep1 ?_
        have hinj : Set.InjOn (fun x => xp - x) (Xlt : Set ℕ) := by
          intro x hx y hy hxy
          dsimp only at hxy
          have h1 : x < xp := (Finset.mem_filter.mp hx).2
          have h2 : y < xp := (Finset.mem_filter.mp hy).2
          omega
        have hmaps : Finset.image (fun x => xp - x) Xlt ⊆ Finset.Icc 1 (xp - a) := by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
          have hx_X := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
          have hx_lt := (Finset.mem_filter.mp hx).2
          have hx_b := hX x hx_X
          rw [Finset.mem_Icc]; omega
        calc
          ∑ x ∈ Xlt, (xp - x).factorization p
              = ∑ d ∈ Xlt.image (fun x => xp - x), d.factorization p :=
                (Finset.sum_image (f := fun d : ℕ => d.factorization p)
                  (fun x hx y hy hxy => hinj hx hy hxy)).symm
          _ ≤ ∑ d ∈ Finset.Icc 1 (xp - a), d.factorization p :=
                Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => Nat.zero_le _)
      have hgt_le : ∑ x ∈ Xgt, x.factorization p ≤ (a + w - 1 - xp).factorial.factorization p := by
        rw [← sum_factorization_Icc_le_factorial (a + w - 1 - xp) p hp_prime]
        have hstep1 : ∑ x ∈ Xgt, x.factorization p ≤ ∑ x ∈ Xgt, (x - xp).factorization p := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have hx_sdiff := (Finset.mem_filter.mp hx).1
          have hx_gt : xp < x := (Finset.mem_filter.mp hx).2
          have hx_X : x ∈ X := (Finset.mem_sdiff.mp hx_sdiff).1
          have hle_max : x.factorization p ≤ xp.factorization p := hf_max p x hx_X
          have hdvd_x : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
          have hdvd_xp : p ^ x.factorization p ∣ xp :=
            dvd_trans (Nat.pow_dvd_pow p hle_max) (Nat.ordProj_dvd xp p)
          have hdvd_sub : p ^ x.factorization p ∣ x - xp := Nat.dvd_sub hdvd_x hdvd_xp
          exact (hp_prime.pow_dvd_iff_le_factorization (by omega)).mp hdvd_sub
        refine le_trans hstep1 ?_
        have hinj : Set.InjOn (fun x => x - xp) (Xgt : Set ℕ) := by
          intro x hx y hy hxy
          dsimp only at hxy
          have h1 : xp < x := (Finset.mem_filter.mp hx).2
          have h2 : xp < y := (Finset.mem_filter.mp hy).2
          omega
        have hmaps : Finset.image (fun x => x - xp) Xgt ⊆ Finset.Icc 1 (a + w - 1 - xp) := by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
          have hx_X := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
          have hx_gt := (Finset.mem_filter.mp hx).2
          have hx_b := hX x hx_X
          rw [Finset.mem_Icc]; omega
        calc
          ∑ x ∈ Xgt, (x - xp).factorization p
              = ∑ d ∈ Xgt.image (fun x => x - xp), d.factorization p :=
                (Finset.sum_image (f := fun d : ℕ => d.factorization p)
                  (fun x hx y hy hxy => hinj hx hy hxy)).symm
          _ ≤ ∑ d ∈ Finset.Icc 1 (a + w - 1 - xp), d.factorization p :=
                Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => Nat.zero_le _)
      have hsum_fac : (xp - a).factorial.factorization p + (a + w - 1 - xp).factorial.factorization p ≤
          (w - 1).factorial.factorization p := by
        have hadd_eq : (xp - a) + (a + w - 1 - xp) = w - 1 := by omega
        have hdvd : (xp - a).factorial * (a + w - 1 - xp).factorial ∣ (w - 1).factorial := by
          rw [← hadd_eq]
          exact Nat.factorial_mul_factorial_dvd_factorial_add (xp - a) (a + w - 1 - xp)
        have hle := (Nat.factorization_le_iff_dvd
          (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          (Nat.factorial_ne_zero _)).mpr hdvd p
        rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
          Finsupp.add_apply] at hle
        exact hle
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hXe
    subst hXe
    exact ⟨∅, Finset.Subset.refl _, by simp, fun p _ => by simp⟩

/-! ## 2. Types, Fibers, Collisions, and Lemma K (All 3 Parts) -/

/-- Prime-exponent vector modulo `l` restricted to a set `A : Finset ℕ` of primes. -/
def classOn (l : ℕ) (A : Finset ℕ) (x : ℕ) : A → ZMod l :=
  fun p => (x.factorization p.1 : ZMod l)

/-- Fiber of elements of `M` having a given `O`-type `τ : O → ZMod l`. -/
def typeFiber (l : ℕ) (M O : Finset ℕ) (τ : O → ZMod l) : Finset ℕ :=
  M.filter (fun x => classOn l O x = τ)

/-- Total number of collisions `R = ∑_τ max(|F_τ| - 1, 0)` across all `O`-types. -/
def collisionCount (l : ℕ) [NeZero l] (M O : Finset ℕ) : ℕ :=
  ∑ τ : O → ZMod l, ((typeFiber l M O τ).card - 1)

theorem card_eq_types_add_collisions (l : ℕ) [NeZero l] (M O : Finset ℕ) :
    M.card = (M.image (classOn l O)).card + collisionCount l M O := by
  classical
  have hmaps : ∀ x ∈ M, classOn l O x ∈ (Finset.univ : Finset (O → ZMod l)) :=
    fun _ _ => Finset.mem_univ _
  have hsum_card : M.card = ∑ τ : O → ZMod l, (typeFiber l M O τ).card := by
    simpa [typeFiber] using Finset.card_eq_sum_card_fiberwise hmaps
  have himg : (M.image (classOn l O)).card =
      ∑ τ : O → ZMod l, if (typeFiber l M O τ).Nonempty then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 1
    ext τ
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.Nonempty, typeFiber]
  rw [hsum_card, himg, collisionCount, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  by_cases hne : (typeFiber l M O τ).Nonempty
  · rw [if_pos hne]
    have hpos : 1 ≤ (typeFiber l M O τ).card := Finset.card_pos.mpr hne
    omega
  · rw [if_neg hne]
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Helper lifting `(classOn l S, classOn l O)` multiset equality to `lemmaS_distinct_class_sums`. -/
theorem multiset_eq_of_classOn_sum_eq {l k m : ℕ} {M S : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p)
    {A B : Multiset ℕ}
    (hAM : ∀ x ∈ A, x ∈ M) (hBM : ∀ x ∈ B, x ∈ M)
    (hcard1 : 1 ≤ A.card) (hcard_eq : A.card = B.card) (hcard_le : A.card ≤ l - 1)
    (hS_sum : (A.map (classOn l S)).sum = (B.map (classOn l S)).sum)
    (hO_sum : (A.map (classOn l (primesBelowFinset k \ S))).sum =
      (B.map (classOn l (primesBelowFinset k \ S))).sum) :
    A = B := by
  apply lemmaS_distinct_class_sums hl hk hm hM hrough hcard1 hcard_le hAM hBM rfl hcard_eq.symm
  ext ⟨idx, hidx⟩
  let p := (primesBelow k)[idx]
  have hp_mem : p ∈ primesBelowFinset k :=
    mem_primesBelowFinset.mpr (mem_primesBelow.mp (List.getElem_mem hidx))
  have heval : ∀ (X : Multiset ℕ),
      (X.map (classMod l (primesBelow k))).sum ⟨idx, hidx⟩ =
      (X.map (fun x => (x.factorization p : ZMod l))).sum := by
    intro X
    induction X using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, classMod, Fin.getElem_fin, p]
  have hevalOn : ∀ (U : Finset ℕ) (hu : p ∈ U) (X : Multiset ℕ),
      (X.map (classOn l U)).sum ⟨p, hu⟩ =
      (X.map (fun x => (x.factorization p : ZMod l))).sum := by
    intro U hu X
    induction X using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, classOn]
  rw [heval A, heval B]
  by_cases hpS : p ∈ S
  · rw [← hevalOn S hpS A, ← hevalOn S hpS B]
    exact congr_fun hS_sum ⟨p, hpS⟩
  · have hpO : p ∈ primesBelowFinset k \ S := Finset.mem_sdiff.mpr ⟨hp_mem, hpS⟩
    rw [← hevalOn _ hpO A, ← hevalOn _ hpO B]
    exact congr_fun hO_sum ⟨p, hpO⟩

/-- **Lemma K(a) (`lemmaK_a`, companion paper Lemma 15(a))**:
For `l ≥ 3, k ≥ 2, m > k ^ l`, `J = (l - 1) / 2`, and `O = primesBelowFinset k \ S`,
`J * ∑ τ, |F_τ| * (|F_τ| - 1) ≤ l ^ S.card - 1`. -/
theorem lemmaK_a {l k m : ℕ} [NeZero l] {M S : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p) :
    let O := primesBelowFinset k \ S
    let J := (l - 1) / 2
    J * (∑ τ : O → ZMod l, (typeFiber l M O τ).card * ((typeFiber l M O τ).card - 1)) ≤
      l ^ S.card - 1 := by
  intro O J
  let cS := classOn l S
  let tau := classOn l O
  let samePairs := (M ×ˢ M).filter (fun xy : ℕ × ℕ => xy.1 ≠ xy.2 ∧ tau xy.1 = tau xy.2)
  let dom := Finset.Icc 1 J ×ˢ samePairs
  let nonZeroS := (Finset.univ : Finset (S → ZMod l)).erase 0
  have hnz_card : nonZeroS.card = l ^ S.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_pi]
    simp [ZMod.card]
  have hdom_card : dom.card =
      J * (∑ τ : O → ZMod l, (typeFiber l M O τ).card * ((typeFiber l M O τ).card - 1)) := by
    rw [Finset.card_product, Nat.card_Icc]
    have hJsub : J + 1 - 1 = J := by omega
    rw [hJsub]
    congr 1
    have hmaps : ∀ xy ∈ samePairs, tau xy.1 ∈ (Finset.univ : Finset (O → ZMod l)) :=
      fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    have hfib : samePairs.filter (fun xy => tau xy.1 = τ) = (typeFiber l M O τ).offDiag := by
      ext xy
      simp only [samePairs, typeFiber, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hne, htau⟩, ht1⟩
        exact ⟨⟨hx, ht1⟩, ⟨hy, htau.symm.trans ht1⟩, hne⟩
      · rintro ⟨⟨hx, ht1⟩, ⟨hy, ht2⟩, hne⟩
        exact ⟨⟨⟨hx, hy⟩, hne, ht1.trans ht2.symm⟩, ht1⟩
    rw [hfib, Finset.offDiag_card]
    have : ∀ n : ℕ, n * n - n = n * (n - 1) := by
      intro n; cases n with
      | zero => simp
      | succ d => simp [Nat.mul_succ]
    exact this _
  rw [← hdom_card, ← hnz_card]
  refine Finset.card_le_card_of_injOn
    (fun (ixy : ℕ × (ℕ × ℕ)) => (ixy.1 : ZMod l) • (cS ixy.2.1 - cS ixy.2.2)) ?_ ?_
  · intro ⟨i, x, y⟩ hmem
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_product] at hmem
    rcases hmem with ⟨⟨hi1, hiJ⟩, ⟨hxM, hyM⟩, hne, htau_eq⟩
    rw [Finset.mem_coe, Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0
    have hS_eq : ((Multiset.replicate i x).map cS).sum = ((Multiset.replicate i y).map cS).sum := by
      simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
      ext p
      have hp0 := congr_fun h0 p
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, mul_sub] at hp0
      exact sub_eq_zero.mp hp0
    have hO_eq : ((Multiset.replicate i x).map tau).sum = ((Multiset.replicate i y).map tau).sum := by
      simp only [Multiset.map_replicate, Multiset.sum_replicate, htau_eq]
    have hms : Multiset.replicate i x = Multiset.replicate i y :=
      multiset_eq_of_classOn_sum_eq hl hk hm hM hrough
        (fun z hz => by rw [(Multiset.mem_replicate.mp hz).2]; exact hxM)
        (fun z hz => by rw [(Multiset.mem_replicate.mp hz).2]; exact hyM)
        (by simp; exact hi1) (by simp) (by simp; omega) hS_eq hO_eq
    have hx_in : x ∈ Multiset.replicate i y := by
      rw [← hms]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
    exact hne (Multiset.mem_replicate.mp hx_in).2
  · intro ⟨i, x, y⟩ h1 ⟨i', x', y'⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_product] at h1 h2
    rcases h1 with ⟨⟨hi1, hiJ⟩, ⟨hxM, hyM⟩, hne, htau_eq⟩
    rcases h2 with ⟨⟨hi'1, hi'J⟩, ⟨hx'M, hy'M⟩, hne', htau'_eq⟩
    dsimp only at heq
    let A : Multiset ℕ := Multiset.replicate i x + Multiset.replicate i' y'
    let B : Multiset ℕ := Multiset.replicate i' x' + Multiset.replicate i y
    have hS_eq : (A.map cS).sum = (B.map cS).sum := by
      simp only [A, B, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, nsmul_eq_mul]
      ext p
      have hp := congr_fun heq p
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
        Pi.natCast_apply] at hp ⊢
      linear_combination hp
    have hO_eq : (A.map tau).sum = (B.map tau).sum := by
      simp only [A, B, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, htau_eq, htau'_eq]
      abel
    have hms : A = B :=
      multiset_eq_of_classOn_sum_eq hl hk hm hM hrough
        (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · rw [(Multiset.mem_replicate.mp h).2]; exact hxM
          · rw [(Multiset.mem_replicate.mp h).2]; exact hy'M)
        (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · rw [(Multiset.mem_replicate.mp h).2]; exact hx'M
          · rw [(Multiset.mem_replicate.mp h).2]; exact hyM)
        (by simp [A]; omega) (by simp [A, B]; omega) (by simp [A]; omega) hS_eq hO_eq
    have hx_in_B : x ∈ B := by
      rw [← hms]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have hxx' : x = x' := by
      rcases Multiset.mem_add.mp hx_in_B with h | h
      · exact (Multiset.mem_replicate.mp h).2
      · exact absurd (Multiset.mem_replicate.mp h).2 hne
    subst hxx'
    have hcnt_x := congr_arg (fun s => Multiset.count x s) hms
    simp only [A, B, Multiset.count_add, Multiset.count_replicate] at hcnt_x
    have hxy'_ne : y' ≠ x := Ne.symm hne'
    have hxy_ne : y ≠ x := Ne.symm hne
    simp only [if_pos rfl, if_neg hxy'_ne, if_neg hxy_ne, add_zero] at hcnt_x
    subst hcnt_x
    have hrep_y : Multiset.replicate i y' = Multiset.replicate i y := by
      have : Multiset.replicate i x + Multiset.replicate i y' =
          Multiset.replicate i x + Multiset.replicate i y := hms
      exact add_left_cancel this
    have hy_in : y' ∈ Multiset.replicate i y := by
      rw [← hrep_y]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
    have hyy' : y' = y := (Multiset.mem_replicate.mp hy_in).2
    subst hyy'
    rfl

/-- Collision-count corollary of Lemma K(a): `R ≤ (l ^ S.card - 1) / (2 * ((l - 1) / 2))`. -/
theorem lemmaK_a_collisions {l k m : ℕ} [NeZero l] {M S : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p) :
    let O := primesBelowFinset k \ S
    let J := (l - 1) / 2
    collisionCount l M O ≤ (l ^ S.card - 1) / (2 * J) := by
  intro O J
  have hKa := lemmaK_a (S := S) hl hk hm hM hrough
  dsimp only at hKa
  have h2R : 2 * collisionCount l M O ≤
      ∑ τ : O → ZMod l, (typeFiber l M O τ).card * ((typeFiber l M O τ).card - 1) := by
    rw [collisionCount, Finset.mul_sum]
    refine Finset.sum_le_sum (fun τ _ => ?_)
    rcases (typeFiber l M O τ).card with _ | _ | d
    · simp
    · simp
    · change 2 * (d + 1) ≤ (d + 2) * (d + 1)
      nlinarith
  have hmul : 2 * J * collisionCount l M O ≤ l ^ S.card - 1 := by
    calc
      2 * J * collisionCount l M O = J * (2 * collisionCount l M O) := by
        rw [mul_assoc, mul_left_comm 2 J]
      _ ≤ J * (∑ τ : O → ZMod l, (typeFiber l M O τ).card * ((typeFiber l M O τ).card - 1)) :=
        Nat.mul_le_mul_left J h2R
      _ ≤ l ^ S.card - 1 := hKa
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)

/-- Discrete `L¹` ball `{v : Fin N → ℤ | ∑ |v_r| ≤ J}` used in Lemma K(b). -/
def l1Ball (J N : ℕ) : Finset (Fin N → ℤ) :=
  (Fintype.piFinset (fun _ : Fin N => Finset.Icc (-(J : ℤ)) (J : ℤ))).filter
    (fun v => (∑ r : Fin N, (v r).natAbs) ≤ J)

theorem mem_l1Ball {J N : ℕ} {v : Fin N → ℤ} :
    v ∈ l1Ball J N ↔ (∑ r : Fin N, (v r).natAbs) ≤ J := by
  simp only [l1Ball, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro hle
    refine ⟨fun r => ?_, hle⟩
    have hr : (v r).natAbs ≤ J :=
      le_trans (Finset.single_le_sum (f := fun i : Fin N => (v i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)) hle
    have hcast : ((v r).natAbs : ℤ) ≤ (J : ℤ) := by exact_mod_cast hr
    rw [Int.natCast_natAbs] at hcast
    exact abs_le.mp hcast

/-- Closed form of the `L¹` ball cardinality: `|l1Ball J N| = ∑_{i=0}^J 2^i * C(N, i) * C(J, i)`. -/
def l1BallCount (J N : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (J + 1), 2 ^ i * N.choose i * J.choose i

private theorem l1Ball_card_succ_N (J N : ℕ) :
    (l1Ball J (N + 1)).card =
      (l1Ball J N).card + 2 * ∑ a ∈ Finset.range J, (l1Ball a N).card := by
  classical
  have hbij : (l1Ball J (N + 1)).card =
      ∑ c ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), (l1Ball (J - c.natAbs) N).card := by
    have hmaps : ∀ v ∈ l1Ball J (N + 1), v 0 ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) := by
      intro v hv
      have h0 : (v 0).natAbs ≤ J :=
        le_trans (Finset.single_le_sum (f := fun i : Fin (N + 1) => (v i).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (N + 1))))
          (mem_l1Ball.mp hv)
      have hcast : ((v 0).natAbs : ℤ) ≤ J := by exact_mod_cast h0
      rw [Int.natCast_natAbs] at hcast
      exact Finset.mem_Icc.mpr (abs_le.mp hcast)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    have hc_le : c.natAbs ≤ J := by
      rcases Finset.mem_Icc.mp hc with ⟨h1, h2⟩; omega
    refine Finset.card_bij (fun v _ => fun i : Fin N => v i.succ) ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvb, hv0⟩
      rw [mem_l1Ball] at hvb ⊢
      rw [Fin.sum_univ_succ, hv0] at hvb
      omega
    · intro u hu v hv heq
      have hu0 := (Finset.mem_filter.mp hu).2
      have hv0 := (Finset.mem_filter.mp hv).2
      ext i
      refine Fin.cases (hu0.trans hv0.symm) (fun j => congr_fun heq j) i
    · intro w hw
      refine ⟨Fin.cons c w, ?_, by ext j; simp⟩
      rw [Finset.mem_filter]
      refine ⟨?_, by simp⟩
      rw [mem_l1Ball] at hw ⊢
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
  rw [hbij]
  have hsplit : Finset.Icc (-(J : ℤ)) (J : ℤ) =
      insert (0 : ℤ) ((Finset.Icc (1 : ℤ) J) ∪ (Finset.Icc (-(J : ℤ)) (-1))) := by
    ext c; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have h0not : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) J ∪ Finset.Icc (-(J : ℤ)) (-1) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) J) (Finset.Icc (-(J : ℤ)) (-1)) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_insert h0not, Finset.sum_union hdisj]
  simp only [Int.natAbs_zero, Nat.sub_zero]
  have hpos_sum : ∑ c ∈ Finset.Icc (1 : ℤ) J, (l1Ball (J - c.natAbs) N).card =
      ∑ a ∈ Finset.range J, (l1Ball a N).card := by
    refine Finset.sum_bij (fun c _ => J - c.natAbs) ?_ ?_ ?_ ?_
    · intro c hc; rcases Finset.mem_Icc.mp hc with ⟨h1, h2⟩
      rw [Finset.mem_range]; omega
    · intro c1 hc1 c2 hc2 heq
      rcases Finset.mem_Icc.mp hc1 with ⟨_, _⟩
      rcases Finset.mem_Icc.mp hc2 with ⟨_, _⟩
      omega
    · intro a ha
      rw [Finset.mem_range] at ha
      refine ⟨((J - a : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp only [Int.natAbs_natCast]; omega
    · intro _ _; rfl
  have hneg_sum : ∑ c ∈ Finset.Icc (-(J : ℤ)) (-1), (l1Ball (J - c.natAbs) N).card =
      ∑ a ∈ Finset.range J, (l1Ball a N).card := by
    refine Finset.sum_bij (fun c _ => J - c.natAbs) ?_ ?_ ?_ ?_
    · intro c hc; rcases Finset.mem_Icc.mp hc with ⟨h1, h2⟩
      rw [Finset.mem_range]; omega
    · intro c1 hc1 c2 hc2 heq
      rcases Finset.mem_Icc.mp hc1 with ⟨_, _⟩
      rcases Finset.mem_Icc.mp hc2 with ⟨_, _⟩
      omega
    · intro a ha
      rw [Finset.mem_range] at ha
      refine ⟨-(((J - a : ℕ) : ℤ)), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp only [Int.natAbs_neg, Int.natAbs_natCast]; omega
    · intro _ _; rfl
  rw [hpos_sum, hneg_sum]
  ring

private theorem sum_range_choose_hockey (J i : ℕ) :
    ∑ a ∈ Finset.range J, a.choose i = J.choose (i + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

theorem card_l1Ball (J N : ℕ) : (l1Ball J N).card = l1BallCount J N := by
  induction N generalizing J with
  | zero =>
    have hsing : l1Ball J 0 = {Fin.elim0} := by
      ext v
      simp only [mem_l1Ball, Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.zero_le, true_iff]
      ext i; exact Fin.elim0 i
    rw [hsing, Finset.card_singleton, l1BallCount, Finset.sum_range_succ']
    simp
  | succ N ih =>
    rw [l1Ball_card_succ_N, ih J]
    have hsum_ih : ∑ a ∈ Finset.range J, (l1Ball a N).card =
        ∑ a ∈ Finset.range J, l1BallCount a N :=
      Finset.sum_congr rfl (fun a _ => ih a)
    rw [hsum_ih]
    have hpad : ∀ a ∈ Finset.range J,
        l1BallCount a N = ∑ i ∈ Finset.range J, 2 ^ i * N.choose i * a.choose i := by
      intro a ha
      have ha_lt : a < J := Finset.mem_range.mp ha
      rw [l1BallCount]
      have hsub : Finset.range (a + 1) ⊆ Finset.range J := by
        intro x hx; rw [Finset.mem_range] at hx ⊢; omega
      rw [Finset.sum_subset hsub]
      intro i _ hnot
      rw [Finset.mem_range] at hnot
      have hc0 : a.choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hc0, mul_zero]
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    have hfactor : ∑ i ∈ Finset.range J, ∑ a ∈ Finset.range J, 2 ^ i * N.choose i * a.choose i =
        ∑ i ∈ Finset.range J, 2 ^ i * N.choose i * J.choose (i + 1) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.mul_sum, sum_range_choose_hockey]
    rw [hfactor, Finset.mul_sum]
    rw [l1BallCount, l1BallCount, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, one_mul, mul_one]
    have hstep : ∑ k ∈ Finset.range J, 2 ^ (k + 1) * (N + 1).choose (k + 1) * J.choose (k + 1) =
        (∑ k ∈ Finset.range J, 2 ^ (k + 1) * N.choose (k + 1) * J.choose (k + 1)) +
        ∑ k ∈ Finset.range J, 2 * (2 ^ k * N.choose k * J.choose (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Nat.choose_succ_succ N k, pow_succ']
      ring
    rw [hstep]
    ring

private theorem multiset_card_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, Multiset.card_add, ih]

private theorem multiset_map_finset_sum {ι α β : Type*} (s : Finset ι) (f : ι → Multiset α) (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, Multiset.map_add, ih]

private theorem multiset_sum_finset_sum {ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → Multiset M) :
    (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, Multiset.sum_add, ih]

/-- **Lemma K(b) (`lemmaK_b`, companion paper Lemma 15(b))**:
For any `N` pairwise-disjoint same-type pairs `(x_r, y_r)` of members of `M`,
`l1BallCount ((l - 1) / 2) N ≤ l ^ S.card`. -/
theorem lemmaK_b {l k m N : ℕ} [NeZero l] {M S : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p)
    (x y : Fin N → ℕ)
    (hxM : ∀ r, x r ∈ M) (hyM : ∀ r, y r ∈ M)
    (htau : ∀ r, classOn l (primesBelowFinset k \ S) (x r) =
      classOn l (primesBelowFinset k \ S) (y r))
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hxy_disj : ∀ r s, x r ≠ y s) :
    l1BallCount ((l - 1) / 2) N ≤ l ^ S.card := by
  let J := (l - 1) / 2
  let O := primesBelowFinset k \ S
  let cS := classOn l S
  let tau := classOn l O
  rw [← card_l1Ball J N]
  have huniv_card : (Finset.univ : Finset (S → ZMod l)).card = l ^ S.card := by
    rw [Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
  rw [← huniv_card]
  refine Finset.card_le_card_of_injOn
    (fun (v : Fin N → ℤ) => ∑ r : Fin N, (v r : ZMod l) • (cS (x r) - cS (y r)))
    (fun _ _ => Finset.mem_univ _) ?_
  intro v hv w hw heq
  rw [Finset.mem_coe, mem_l1Ball] at hv hw
  dsimp only at heq
  by_contra hne
  let posPart : ℤ → ℕ := fun z => if 0 < z then z.natAbs else 0
  let negPart : ℤ → ℕ := fun z => if z < 0 then z.natAbs else 0
  have hpos_neg : ∀ z : ℤ, posPart z + negPart z = z.natAbs := by
    intro z; dsimp [posPart, negPart]; split_ifs <;> omega
  have hz_eq : ∀ z : ℤ, ((posPart z : ℤ) - (negPart z : ℤ)) = z := by
    intro z; dsimp [posPart, negPart]; split_ifs <;> omega
  have hz_zmod : ∀ z : ℤ, ((posPart z : ZMod l) - (negPart z : ZMod l)) = (z : ZMod l) := by
    intro z
    have := congr_arg (Int.cast (R := ZMod l)) (hz_eq z)
    simpa using this
  let A : Multiset ℕ :=
    ∑ r : Fin N,
      (Multiset.replicate (posPart (v r)) (x r) + Multiset.replicate (negPart (v r)) (y r) +
       Multiset.replicate (posPart (w r)) (y r) + Multiset.replicate (negPart (w r)) (x r))
  let B : Multiset ℕ :=
    ∑ r : Fin N,
      (Multiset.replicate (posPart (w r)) (x r) + Multiset.replicate (negPart (w r)) (y r) +
       Multiset.replicate (posPart (v r)) (y r) + Multiset.replicate (negPart (v r)) (x r))
  have hcardA : A.card = (∑ r : Fin N, (v r).natAbs) + (∑ r : Fin N, (w r).natAbs) := by
    dsimp only [A]
    rw [multiset_card_finset_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [Multiset.card_add, Multiset.card_replicate]
    have h1 := hpos_neg (v r); have h2 := hpos_neg (w r); omega
  have hcardB : B.card = (∑ r : Fin N, (v r).natAbs) + (∑ r : Fin N, (w r).natAbs) := by
    dsimp only [B]
    rw [multiset_card_finset_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [Multiset.card_add, Multiset.card_replicate]
    have h1 := hpos_neg (v r); have h2 := hpos_neg (w r); omega
  have hcard_pos : 1 ≤ A.card := by
    have hex : ∃ r, v r ≠ w r := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨r, hr⟩
    have hpos_r : 0 < (v r).natAbs + (w r).natAbs := by omega
    have hle : (v r).natAbs + (w r).natAbs ≤ A.card := by
      rw [hcardA, ← Finset.sum_add_distrib]
      exact Finset.single_le_sum (f := fun i : Fin N => (v i).natAbs + (w i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  have hAM : ∀ z ∈ A, z ∈ M := by
    intro z hz
    rcases Multiset.mem_sum.mp hz with ⟨r, _, hr⟩
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hr
    rcases hr with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    · exact hxM r
    · exact hyM r
    · exact hyM r
    · exact hxM r
  have hBM : ∀ z ∈ B, z ∈ M := by
    intro z hz
    rcases Multiset.mem_sum.mp hz with ⟨r, _, hr⟩
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hr
    rcases hr with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    · exact hxM r
    · exact hyM r
    · exact hyM r
    · exact hxM r
  have hS_eq : (A.map cS).sum = (B.map cS).sum := by
    ext p
    have hsum_A : (A.map cS).sum p =
        ∑ r : Fin N, (((posPart (v r) : ZMod l) + (negPart (w r) : ZMod l)) * cS (x r) p +
          ((negPart (v r) : ZMod l) + (posPart (w r) : ZMod l)) * cS (y r) p) := by
      dsimp only [A]
      rw [multiset_map_finset_sum, multiset_sum_finset_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, nsmul_eq_mul, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply]
      ring
    have hsum_B : (B.map cS).sum p =
        ∑ r : Fin N, (((posPart (w r) : ZMod l) + (negPart (v r) : ZMod l)) * cS (x r) p +
          ((negPart (w r) : ZMod l) + (posPart (v r) : ZMod l)) * cS (y r) p) := by
      dsimp only [B]
      rw [multiset_map_finset_sum, multiset_sum_finset_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, nsmul_eq_mul, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply]
      ring
    rw [hsum_A, hsum_B]
    have hp := congr_fun heq p
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hp
    have hdiff : ∑ r : Fin N, ((v r : ZMod l) * (cS (x r) p - cS (y r) p) -
        (w r : ZMod l) * (cS (x r) p - cS (y r) p)) = 0 := by
      rw [Finset.sum_sub_distrib, hp, sub_self]
    have hterm : ∀ r : Fin N,
        (((posPart (v r) : ZMod l) + (negPart (w r) : ZMod l)) * cS (x r) p +
          ((negPart (v r) : ZMod l) + (posPart (w r) : ZMod l)) * cS (y r) p) -
        (((posPart (w r) : ZMod l) + (negPart (v r) : ZMod l)) * cS (x r) p +
          ((negPart (w r) : ZMod l) + (posPart (v r) : ZMod l)) * cS (y r) p) =
        (v r : ZMod l) * (cS (x r) p - cS (y r) p) -
        (w r : ZMod l) * (cS (x r) p - cS (y r) p) := by
      intro r; rw [← hz_zmod (v r), ← hz_zmod (w r)]; ring
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simpa [hterm] using hdiff
  have hO_eq : (A.map tau).sum = (B.map tau).sum := by
    ext p
    dsimp only [A, B]
    rw [multiset_map_finset_sum, multiset_sum_finset_sum,
      multiset_map_finset_sum, multiset_sum_finset_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate, nsmul_eq_mul, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply]
    have ht := congr_fun (htau r) p
    dsimp only [tau]
    rw [ht]; ring
  have hms : A = B :=
    multiset_eq_of_classOn_sum_eq hl hk hm hM hrough hAM hBM hcard_pos
      (by omega) (by omega) hS_eq hO_eq
  apply hne
  ext r
  have hcnt := congr_arg (fun s => Multiset.count (x r) s) hms
  have hcnt_sum : ∀ (f : Fin N → Multiset ℕ),
      Multiset.count (x r) (∑ s : Fin N, f s) = ∑ s : Fin N, Multiset.count (x r) (f s) := by
    intro f
    classical
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha, Multiset.count_add, ih]
  rw [hcnt_sum, hcnt_sum] at hcnt
  have htermA : ∀ s : Fin N, Multiset.count (x r)
      (Multiset.replicate (posPart (v s)) (x s) + Multiset.replicate (negPart (v s)) (y s) +
       Multiset.replicate (posPart (w s)) (y s) + Multiset.replicate (negPart (w s)) (x s)) =
      if s = r then posPart (v r) + negPart (w r) else 0 := by
    intro s
    simp only [Multiset.count_add, Multiset.count_replicate]
    have hny : y s ≠ x r := Ne.symm (hxy_disj r s)
    simp only [if_neg hny, add_zero]
    by_cases hsr : s = r
    · subst hsr; simp
    · have hnx : x s ≠ x r := fun h => hsr (hx_inj h)
      simp [hsr, hnx]
  have htermB : ∀ s : Fin N, Multiset.count (x r)
      (Multiset.replicate (posPart (w s)) (x s) + Multiset.replicate (negPart (w s)) (y s) +
       Multiset.replicate (posPart (v s)) (y s) + Multiset.replicate (negPart (v s)) (x s)) =
      if s = r then posPart (w r) + negPart (v r) else 0 := by
    intro s
    simp only [Multiset.count_add, Multiset.count_replicate]
    have hny : y s ≠ x r := Ne.symm (hxy_disj r s)
    simp only [if_neg hny, add_zero]
    by_cases hsr : s = r
    · subst hsr; simp
    · have hnx : x s ≠ x r := fun h => hsr (hx_inj h)
      simp [hsr, hnx]
  simp only [htermA, htermB, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcnt
  have hv_eq := hz_eq (v r)
  have hw_eq := hz_eq (w r)
  omega

private def pairListOf : List ℕ → List (ℕ × ℕ)
  | a :: b :: rest => (a, b) :: pairListOf rest
  | _ => []

private theorem pairListOf_length : ∀ L : List ℕ, (pairListOf L).length = L.length / 2
  | [] => rfl
  | [_] => by simp [pairListOf]
  | _ :: _ :: rest => by
    simp only [pairListOf, List.length_cons, pairListOf_length rest]; omega

private theorem pairListOf_ends :
    ∀ (L : List ℕ), L.Nodup →
      (pairListOf L).flatMap (fun p => [p.1, p.2]) ⊆ L ∧
      ((pairListOf L).flatMap (fun p => [p.1, p.2])).Nodup
  | [], _ => by simp [pairListOf]
  | [_], _ => by simp [pairListOf]
  | a :: b :: rest, hnd => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨hab, ha_rest⟩, hb_rest, hrest_nd⟩
    have ⟨hsub_r, hnd_r⟩ := pairListOf_ends rest hrest_nd
    simp only [pairListOf, List.flatMap_cons, List.cons_append, List.nil_append]
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [List.mem_cons] at hz ⊢
      rcases hz with rfl | rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (hsub_r hr))
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun h => ?_, fun hr => hb_rest (hsub_r hr), hnd_r⟩
      rcases List.mem_cons.mp h with rfl | hr
      · exact hab rfl
      · exact ha_rest (hsub_r hr)

/-- Extract `N' = ∑ τ, |F_τ| / 2` pairwise-disjoint same-type pairs from `M`, with `R ≤ 2 * N'`. -/
theorem exists_disjoint_sameType_pairs (l : ℕ) [NeZero l] (M O : Finset ℕ) :
    let N' := ∑ τ : O → ZMod l, (typeFiber l M O τ).card / 2
    collisionCount l M O ≤ 2 * N' ∧
    ∃ (x y : Fin N' → ℕ),
      (∀ r, x r ∈ M) ∧ (∀ r, y r ∈ M) ∧
      (∀ r, classOn l O (x r) = classOn l O (y r)) ∧
      Function.Injective x ∧ Function.Injective y ∧ (∀ r s, x r ≠ y s) := by
  classical
  intro N'
  refine ⟨?_, ?_⟩
  · rw [collisionCount, Finset.mul_sum]
    refine Finset.sum_le_sum (fun τ _ => ?_)
    omega
  · let allTaus : List (O → ZMod l) := (Finset.univ : Finset (O → ZMod l)).toList
    let allPairs : List (ℕ × ℕ) :=
      allTaus.flatMap (fun τ => pairListOf (typeFiber l M O τ).toList)
    have hlen_all : allPairs.length = N' := by
      rw [List.length_flatMap]
      have hmap : allTaus.map (fun τ => (pairListOf (typeFiber l M O τ).toList).length) =
          allTaus.map (fun τ => (typeFiber l M O τ).card / 2) := by
        refine List.map_congr_left (fun τ _ => ?_)
        rw [pairListOf_length, Finset.length_toList]
      rw [hmap]
      simpa [allTaus, N'] using (Finset.sum_toList (Finset.univ : Finset (O → ZMod l))
        (fun τ => (typeFiber l M O τ).card / 2))
    have hends_nodup : (allPairs.flatMap (fun p => [p.1, p.2])).Nodup := by
      have htaus_nd : allTaus.Nodup := Finset.nodup_toList _
      rw [List.flatMap_assoc, List.nodup_flatMap]
      refine ⟨fun τ _ => (pairListOf_ends _ (Finset.nodup_toList _)).2, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij z hz1 hz2
      have h1 := (pairListOf_ends _ (Finset.nodup_toList _)).1 hz1
      have h2 := (pairListOf_ends _ (Finset.nodup_toList _)).1 hz2
      rw [Finset.mem_toList] at h1 h2
      have ht1 := (Finset.mem_filter.mp h1).2
      have ht2 := (Finset.mem_filter.mp h2).2
      have hij_eq := (List.Nodup.getElem_inj_iff htaus_nd).mp (ht1.symm.trans ht2)
      omega
    have hpair_mem : ∀ p ∈ allPairs, p.1 ∈ M ∧ p.2 ∈ M ∧ classOn l O p.1 = classOn l O p.2 := by
      intro p hp
      rcases List.mem_flatMap.mp hp with ⟨τ, _, hpτ⟩
      have hsub := (pairListOf_ends (typeFiber l M O τ).toList (Finset.nodup_toList _)).1
      have h1 : p.1 ∈ (typeFiber l M O τ).toList := hsub (List.mem_flatMap.mpr ⟨p, hpτ, by simp⟩)
      have h2 : p.2 ∈ (typeFiber l M O τ).toList := hsub (List.mem_flatMap.mpr ⟨p, hpτ, by simp⟩)
      rw [Finset.mem_toList, typeFiber, Finset.mem_filter] at h1 h2
      exact ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩
    let x : Fin N' → ℕ := fun r => (allPairs[r.1]'(by omega)).1
    let y : Fin N' → ℕ := fun r => (allPairs[r.1]'(by omega)).2
    have hflat_get_even : ∀ (L : List (ℕ × ℕ)) (i : ℕ) (hi : i < L.length),
        (L.flatMap (fun p => [p.1, p.2]))[2 * i]'(by
          rw [List.length_flatMap]; simp; omega) = (L[i]'hi).1 := by
      intro L
      induction L with
      | nil => intro i hi; simp at hi
      | cons hd tl ih =>
        intro i hi
        cases i with
        | zero => rfl
        | succ j =>
          have hj : j < tl.length := by simpa using hi
          simpa [Nat.mul_succ, add_assoc] using ih j hj
    have hflat_get_odd : ∀ (L : List (ℕ × ℕ)) (i : ℕ) (hi : i < L.length),
        (L.flatMap (fun p => [p.1, p.2]))[2 * i + 1]'(by
          rw [List.length_flatMap]; simp; omega) = (L[i]'hi).2 := by
      intro L
      induction L with
      | nil => intro i hi; simp at hi
      | cons hd tl ih =>
        intro i hi
        cases i with
        | zero => rfl
        | succ j =>
          have hj : j < tl.length := by simpa using hi
          simpa [Nat.mul_succ, add_assoc] using ih j hj
    refine ⟨x, y,
      fun r => (hpair_mem _ (List.getElem_mem _)).1,
      fun r => (hpair_mem _ (List.getElem_mem _)).2.1,
      fun r => (hpair_mem _ (List.getElem_mem _)).2.2,
      ?_, ?_, ?_⟩
    · intro r s hrs
      have h1 := hflat_get_even allPairs r.1 (by omega)
      have h2 := hflat_get_even allPairs s.1 (by omega)
      have heq_idx := (List.Nodup.getElem_inj_iff hends_nodup).mp (h1.trans (hrs.trans h2.symm))
      exact Fin.ext (by omega)
    · intro r s hrs
      have h1 := hflat_get_odd allPairs r.1 (by omega)
      have h2 := hflat_get_odd allPairs s.1 (by omega)
      have heq_idx := (List.Nodup.getElem_inj_iff hends_nodup).mp (h1.trans (hrs.trans h2.symm))
      exact Fin.ext (by omega)
    · intro r s hrs
      have h1 := hflat_get_even allPairs r.1 (by omega)
      have h2 := hflat_get_odd allPairs s.1 (by omega)
      have heq_idx := (List.Nodup.getElem_inj_iff hends_nodup).mp (h1.trans (hrs.trans h2.symm))
      omega

/-- **Lemma K(c) (`lemmaK_c`, companion paper Lemma 15(c), `l = 3`)**:
For `l = 3, k ≥ 2, m > k ^ 3`,
`n_0 * (n_0 + 1) + ∑ τ ≠ 0, |F_τ| * |F_{-τ}| ≤ 2 * 3 ^ S.card`. -/
theorem lemmaK_c {k m : ℕ} {M S : Finset ℕ}
    (hk : 2 ≤ k) (hm : k ^ 3 < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → 3 ∣ x.factorization p) :
    let O := primesBelowFinset k \ S
    let n0 := (typeFiber 3 M O 0).card
    n0 * (n0 + 1) +
      (∑ τ ∈ (Finset.univ : Finset (O → ZMod 3)).erase 0,
        (typeFiber 3 M O τ).card * (typeFiber 3 M O (-τ)).card) ≤
      2 * 3 ^ S.card := by
  intro O n0
  let cS := classOn 3 S
  let tau := classOn 3 O
  let zeroPairs := (M ×ˢ M).filter (fun xy : ℕ × ℕ => xy.1 ≤ xy.2 ∧ tau xy.1 + tau xy.2 = 0)
  have hzero_le : zeroPairs.card ≤ 3 ^ S.card := by
    have huniv_card : (Finset.univ : Finset (S → ZMod 3)).card = 3 ^ S.card := by
      rw [Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
    rw [← huniv_card]
    refine Finset.card_le_card_of_injOn (fun xy => cS xy.1 + cS xy.2)
      (fun _ _ => Finset.mem_univ _) ?_
    intro u hu v hv hsum
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hu hv
    rcases hu with ⟨⟨hu1, hu2⟩, hule, hutau⟩
    rcases hv with ⟨⟨hv1, hv2⟩, hvle, hvtau⟩
    dsimp only at hsum
    have hms : ({u.1, u.2} : Multiset ℕ) = {v.1, v.2} :=
      multiset_eq_of_classOn_sum_eq (l := 3) (by decide) hk hm hM hrough
        (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
        (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
        (by simp) (by simp) (by simp)
        (by simpa [Multiset.insert_eq_cons] using hsum)
        (by simpa [Multiset.insert_eq_cons] using hutau.trans hvtau.symm)
    have hmem : u.1 ∈ ({v.1, v.2} : Multiset ℕ) := by rw [← hms]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with h1 | h1
    · rw [h1] at hms
      have h2 := Multiset.singleton_inj.mp (add_left_cancel (a := ({v.1} : Multiset ℕ)) hms)
      exact Prod.ext h1 h2
    · rw [h1] at hms
      have hcomm : ({v.2, u.2} : Multiset ℕ) = {v.2, v.1} := by
        rw [hms]; exact Multiset.pair_comm v.1 v.2
      have h2 := Multiset.singleton_inj.mp (add_left_cancel (a := ({v.2} : Multiset ℕ)) hcomm)
      exact Prod.ext (by omega) (by omega)
  let allZero := (M ×ˢ M).filter (fun xy : ℕ × ℕ => tau xy.1 + tau xy.2 = 0)
  let diagZero := M.filter (fun x => tau x = 0)
  have h2_eq : 2 * zeroPairs.card = allZero.card + diagZero.card := by
    let ltZero := (M ×ˢ M).filter (fun xy : ℕ × ℕ => xy.1 < xy.2 ∧ tau xy.1 + tau xy.2 = 0)
    let gtZero := (M ×ˢ M).filter (fun xy : ℕ × ℕ => xy.2 < xy.1 ∧ tau xy.1 + tau xy.2 = 0)
    let eqZero := (M ×ˢ M).filter (fun xy : ℕ × ℕ => xy.1 = xy.2 ∧ tau xy.1 + tau xy.2 = 0)
    have heq_card : eqZero.card = diagZero.card := by
      refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
      · intro xy hxy
        rcases Finset.mem_filter.mp hxy with ⟨hp, heq, hsum⟩
        rw [Finset.mem_filter]
        refine ⟨(Finset.mem_product.mp hp).1, ?_⟩
        rw [← heq] at hsum
        ext p
        have hp3 := congr_fun hsum p
        simp only [Pi.add_apply, Pi.zero_apply] at hp3 ⊢
        generalize tau xy.1 p = z at hp3 ⊢
        have h2z : (2 : ZMod 3) * z = 0 := by linear_combination hp3
        have hinv : (2 : ZMod 3) * 2 = 1 := by decide
        calc z = 1 * z := (one_mul z).symm
          _ = ((2 : ZMod 3) * 2) * z := by rw [hinv]
          _ = 2 * (2 * z) := by ring
          _ = 0 := by rw [h2z, mul_zero]
      · intro u hu v hv h1
        have hu' := (Finset.mem_filter.mp hu).2.1
        have hv' := (Finset.mem_filter.mp hv).2.1
        exact Prod.ext h1 (by omega)
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxM, ht0⟩
        exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxM, hxM⟩, rfl, by simp [ht0]⟩, rfl⟩
    have hlt_gt : ltZero.card = gtZero.card := by
      refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
      · intro xy hxy
        rcases Finset.mem_filter.mp hxy with ⟨hp, hlt, hsum⟩
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt,
          (add_comm (tau xy.2) (tau xy.1)).trans hsum⟩
      · intro u _ v _ h; exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
      · intro xy hxy
        rcases Finset.mem_filter.mp hxy with ⟨hp, hgt, hsum⟩
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact ⟨(xy.2, xy.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hgt,
            (add_comm (tau xy.2) (tau xy.1)).trans hsum⟩, rfl⟩
    have hzp : zeroPairs = ltZero ∪ eqZero := by
      ext xy; simp only [zeroPairs, ltZero, eqZero, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hm, hle, hs⟩
        rcases lt_or_eq_of_le hle with h | h
        · exact Or.inl ⟨hm, h, hs⟩
        · exact Or.inr ⟨hm, h, hs⟩
      · rintro (⟨hm, h, hs⟩ | ⟨hm, h, hs⟩)
        · exact ⟨hm, le_of_lt h, hs⟩
        · exact ⟨hm, le_of_eq h, hs⟩
    have hzp_disj : Disjoint ltZero eqZero := by
      rw [Finset.disjoint_left]; intro xy h1 h2
      have a := (Finset.mem_filter.mp h1).2.1; have b := (Finset.mem_filter.mp h2).2.1; omega
    have hall : allZero = (ltZero ∪ eqZero) ∪ gtZero := by
      ext xy; simp only [allZero, ltZero, eqZero, gtZero, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hm, hs⟩
        rcases lt_trichotomy xy.1 xy.2 with h | h | h
        · exact Or.inl (Or.inl ⟨hm, h, hs⟩)
        · exact Or.inl (Or.inr ⟨hm, h, hs⟩)
        · exact Or.inr ⟨hm, h, hs⟩
      · rintro ((⟨hm, _, hs⟩ | ⟨hm, _, hs⟩) | ⟨hm, _, hs⟩) <;> exact ⟨hm, hs⟩
    have hall_disj : Disjoint (ltZero ∪ eqZero) gtZero := by
      rw [Finset.disjoint_left]; intro xy h1 h2
      have b := (Finset.mem_filter.mp h2).2.1
      rcases Finset.mem_union.mp h1 with h | h
      · have a := (Finset.mem_filter.mp h).2.1; omega
      · have a := (Finset.mem_filter.mp h).2.1; omega
    rw [hzp, Finset.card_union_of_disjoint hzp_disj, hall,
      Finset.card_union_of_disjoint hall_disj, Finset.card_union_of_disjoint hzp_disj,
      hlt_gt, heq_card]
    ring
  have hall_sum : allZero.card =
      ∑ τ : O → ZMod 3, (typeFiber 3 M O τ).card * (typeFiber 3 M O (-τ)).card := by
    have hmaps : ∀ xy ∈ allZero, tau xy.1 ∈ (Finset.univ : Finset (O → ZMod 3)) :=
      fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    have hfib : allZero.filter (fun xy => tau xy.1 = τ) =
        typeFiber 3 M O τ ×ˢ typeFiber 3 M O (-τ) := by
      ext xy
      simp only [allZero, typeFiber, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hsum⟩, ht1⟩
        refine ⟨⟨hx, ht1⟩, ⟨hy, ?_⟩⟩
        dsimp only [tau] at hsum ht1 ⊢
        rw [ht1] at hsum
        exact eq_neg_of_add_eq_zero_right hsum
      · rintro ⟨⟨hx, ht1⟩, ⟨hy, ht2⟩⟩
        refine ⟨⟨⟨hx, hy⟩, ?_⟩, ht1⟩
        dsimp only [tau]
        rw [ht1, ht2, add_neg_cancel]
    rw [hfib, Finset.card_product]
  have hsplit_sum :
      (∑ τ : O → ZMod 3, (typeFiber 3 M O τ).card * (typeFiber 3 M O (-τ)).card) =
      n0 * n0 + ∑ τ ∈ (Finset.univ : Finset (O → ZMod 3)).erase 0,
        (typeFiber 3 M O τ).card * (typeFiber 3 M O (-τ)).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : O → ZMod 3))]
    simp [n0]
  have hdiag : diagZero.card = n0 := rfl
  have hmain : n0 * (n0 + 1) +
      ∑ τ ∈ (Finset.univ : Finset (O → ZMod 3)).erase 0,
        (typeFiber 3 M O τ).card * (typeFiber 3 M O (-τ)).card = 2 * zeroPairs.card := by
    rw [h2_eq, hall_sum, hsplit_sum, hdiag]; ring
  omega

/-! ## 3. Lemma W (Multiplicative Form `eq:W0`) -/

/-- The `O`-type integer `u_x = ∏_{p ∈ O} p ^ (v_p(x) % l)` (coprime to every prime outside `O`). -/
def typeInt (l : ℕ) (O : Finset ℕ) (x : ℕ) : ℕ :=
  ∏ p ∈ O, p ^ (x.factorization p % l)

theorem typeInt_pos (l : ℕ) {O : Finset ℕ} (hO : ∀ p ∈ O, Nat.Prime p) (x : ℕ) :
    0 < typeInt l O x :=
  Finset.prod_pos (fun p hp => pow_pos (hO p hp).pos _)

theorem typeInt_coprime_of_not_mem (l : ℕ) {O : Finset ℕ} (hO : ∀ p ∈ O, Nat.Prime p)
    {q : ℕ} (hq : Nat.Prime q) (hqO : q ∉ O) (x : ℕ) :
    ¬ (q ∣ typeInt l O x) := by
  intro hdvd
  rcases hq.prime.dvd_finset_prod_iff _ |>.mp hdvd with ⟨p, hpO, hqp⟩
  have hpeq := (Nat.prime_dvd_prime_iff_eq hq (hO p hpO)).mp (hq.dvd_of_dvd_pow hqp)
  exact hqO (hpeq ▸ hpO)

theorem typeInt_eq_iff_classOn_eq {l : ℕ} (hl : 1 ≤ l) {O : Finset ℕ}
    (hO : ∀ p ∈ O, Nat.Prime p) (x y : ℕ) :
    typeInt l O x = typeInt l O y ↔ classOn l O x = classOn l O y := by
  constructor
  · intro heq
    ext ⟨p, hp⟩
    have hfac : ∀ z : ℕ, (typeInt l O z).factorization p = z.factorization p % l := by
      intro z
      rw [typeInt, Nat.factorization_prod (fun q hq => (pow_pos (hO q hq).pos _).ne'),
        Finsupp.finset_sum_apply]
      rw [Finset.sum_eq_single p]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (hO p hp).factorization_self, mul_one]
      · intro q hq hqp
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (hO q hq).factorization, Finsupp.single_eq_of_ne (Ne.symm hqp), mul_zero]
      · intro h; exact absurd hp h
    have hmod : x.factorization p % l = y.factorization p % l := by rw [← hfac x, ← hfac y, heq]
    simp only [classOn]
    rw [ZMod.natCast_eq_natCast_iff', hmod]
  · intro heq
    apply Finset.prod_congr rfl
    intro p hp
    have h := congr_fun heq ⟨p, hp⟩
    simp only [classOn] at h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rw [h]

/-- **Lemma W (`lemmaW_mult`, multiplicative form of companion paper Lemma 16, eq. (W0))**:
For `l ≥ 3, k ≥ 2, m > k ^ l`, `M ⊆ [m, m + k - 1]`, `O = primesBelowFinset k \ S`, and
`R ≥ collisionCount l M O`, there exists `U : Finset ℕ` of at least `M.card - O.card - R`
positive integers, none divisible by any prime outside `O`, whose product divides
`∏ p ∈ O, p ^ ((k - 1).factorial.factorization p)`. -/
theorem lemmaW_mult {l k m R : ℕ} [NeZero l] {M S : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hR : collisionCount l M (primesBelowFinset k \ S) ≤ R) :
    let O := primesBelowFinset k \ S
    ∃ U : Finset ℕ,
      M.card - O.card - R ≤ U.card ∧
      (∀ u ∈ U, 0 < u) ∧
      (∀ u ∈ U, ∀ q, Nat.Prime q → q ∉ O → ¬ (q ∣ u)) ∧
      (∏ u ∈ U, u) ∣ ∏ p ∈ O, p ^ ((k - 1).factorial.factorization p) := by
  intro O
  have hm1 : 1 ≤ m := by have := pow_pos (by omega : 0 < k) l; omega
  have hO_prime : ∀ p ∈ O, Nat.Prime p :=
    fun p hp => (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1).2
  obtain ⟨M', hM'_sub, hM'_card, hM'_fac⟩ :=
    erdos_deletion_bound (X := M) (P := O) (a := m) (w := k) hm1 hM hO_prime
  let U := M'.image (typeInt l O)
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · have hU_eq : U.card = (M'.image (classOn l O)).card := by
      refine Finset.card_bij (fun u hu =>
        classOn l O (Classical.choose (Finset.mem_image.mp hu))) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_image_of_mem _ (Classical.choose_spec (Finset.mem_image.mp hu)).1
      · intro u1 hu1 u2 hu2 heq
        have h1 := (Classical.choose_spec (Finset.mem_image.mp hu1)).2
        have h2 := (Classical.choose_spec (Finset.mem_image.mp hu2)).2
        rw [← h1, ← h2]
        exact (typeInt_eq_iff_classOn_eq (by omega) hO_prime _ _).mpr heq
      · intro τ hτ
        rcases Finset.mem_image.mp hτ with ⟨x, hxM', rfl⟩
        refine ⟨typeInt l O x, Finset.mem_image_of_mem _ hxM', ?_⟩
        have hspec := Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem (typeInt l O) hxM'))
        exact (typeInt_eq_iff_classOn_eq (by omega) hO_prime _ _).mp hspec.2
    have htypes_drop : (M.image (classOn l O)).card ≤
        (M'.image (classOn l O)).card + (M \ M').card := by
      have hsub : M.image (classOn l O) ⊆ M'.image (classOn l O) ∪ (M \ M').image (classOn l O) := by
        intro τ hτ
        rcases Finset.mem_image.mp hτ with ⟨x, hxM, rfl⟩
        by_cases hxM' : x ∈ M'
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxM')
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hxM, hxM'⟩))
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _))
    have hsdiff_card : (M \ M').card = M.card - M'.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hM'_sub]
    have hM_eq := card_eq_types_add_collisions l M O
    change collisionCount l M O ≤ R at hR
    rw [hU_eq]
    omega
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    exact typeInt_pos l hO_prime x
  · intro u hu q hq hqO
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    exact typeInt_coprime_of_not_mem l hO_prime hq hqO x
  · classical
    let rep : ℕ → ℕ := fun u =>
      if h : u ∈ U then Classical.choose (Finset.mem_image.mp h) else 0
    have hrep_mem : ∀ u ∈ U, rep u ∈ M' := fun u hu => by
      dsimp [rep]; rw [dif_pos hu]; exact (Classical.choose_spec (Finset.mem_image.mp hu)).1
    have hrep_eq : ∀ u ∈ U, typeInt l O (rep u) = u := fun u hu => by
      dsimp [rep]; rw [dif_pos hu]; exact (Classical.choose_spec (Finset.mem_image.mp hu)).2
    have hrep_inj : Set.InjOn rep (U : Set ℕ) := by
      intro u1 hu1 u2 hu2 heq
      rw [← hrep_eq u1 hu1, ← hrep_eq u2 hu2, heq]
    have hprod_eq : ∏ u ∈ U, u =
        ∏ p ∈ O, p ^ (∑ u ∈ U, (rep u).factorization p % l) := by
      calc
        ∏ u ∈ U, u = ∏ u ∈ U, typeInt l O (rep u) :=
          Finset.prod_congr rfl (fun u hu => (hrep_eq u hu).symm)
        _ = ∏ u ∈ U, ∏ p ∈ O, p ^ ((rep u).factorization p % l) := rfl
        _ = ∏ p ∈ O, ∏ u ∈ U, p ^ ((rep u).factorization p % l) := Finset.prod_comm
        _ = ∏ p ∈ O, p ^ (∑ u ∈ U, (rep u).factorization p % l) :=
          Finset.prod_congr rfl (fun p _ => Finset.prod_pow_eq_pow_sum _ _ _)
    rw [hprod_eq]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => Nat.pow_dvd_pow p ?_)
    have hle_sum : ∑ u ∈ U, (rep u).factorization p % l ≤ ∑ u ∈ U, (rep u).factorization p :=
      Finset.sum_le_sum (fun u _ => Nat.mod_le _ _)
    have himg_sub : U.image rep ⊆ M' := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      exact hrep_mem u hu
    have hle_M' : ∑ u ∈ U, (rep u).factorization p ≤ ∑ x ∈ M', x.factorization p := by
      rw [← Finset.sum_image (f := fun x : ℕ => x.factorization p)
        (fun u1 hu1 u2 hu2 h => hrep_inj hu1 hu2 h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => Nat.zero_le _)
    exact le_trans (le_trans hle_sum hle_M') (hM'_fac p hp)

/-! ## 4. Lemma C (Cube Count Inequality, Companion Paper Lemma 17) -/

/-- Exact cube upper bound `γ_3(p, k)` from Lemma 17:
`⌊(k - 1)/p⌋ + 1`, reduced by `1` when `p^2 ≥ k` and `3 ∣ ⌊(k - 1)/p⌋`. -/
def gamma3 (p k : ℕ) : ℕ :=
  let q := (k - 1) / p
  if k ≤ p * p ∧ 3 ∣ q then q else q + 1

/-- Number of multiples of `p` inside `[a, a + k - 1]` is at most `⌊(k - 1)/p⌋ + 1`. -/
theorem card_multiples_in_window_le (a k p : ℕ) (hk : 1 ≤ k) (hp : 1 ≤ p) :
    ((Finset.Icc a (a + k - 1)).filter (fun x => p ∣ x)).card ≤ (k - 1) / p + 1 := by
  let S := (Finset.Icc a (a + k - 1)).filter (fun x => p ∣ x)
  by_cases hne : S.Nonempty
  · let x0 := S.min' hne
    have hx0_mem : x0 ∈ S := Finset.min'_mem S hne
    have hx0_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hx0_mem).1
    have hx0_dvd : p ∣ x0 := (Finset.mem_filter.mp hx0_mem).2
    have hmaps : S.image (fun x => (x - x0) / p) ⊆ Finset.range ((k - 1) / p + 1) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
      have hx_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      have hge : x0 ≤ x := Finset.min'_le S x hx
      rw [Finset.mem_range]
      have hsub : x - x0 ≤ k - 1 := by omega
      have hdiv := Nat.div_le_div_right (c := p) hsub
      omega
    have hinj : Set.InjOn (fun x => (x - x0) / p) (S : Set ℕ) := by
      intro x hx y hy heq
      have hx_dvd : p ∣ x := (Finset.mem_filter.mp hx).2
      have hy_dvd : p ∣ y := (Finset.mem_filter.mp hy).2
      have hge_x : x0 ≤ x := Finset.min'_le S x hx
      have hge_y : x0 ≤ y := Finset.min'_le S y hy
      have hdx : p ∣ x - x0 := Nat.dvd_sub hx_dvd hx0_dvd
      have hdy : p ∣ y - x0 := Nat.dvd_sub hy_dvd hx0_dvd
      have hx_eq : x - x0 = p * ((x - x0) / p) := (Nat.mul_div_cancel' hdx).symm
      have hy_eq : y - x0 = p * ((y - x0) / p) := (Nat.mul_div_cancel' hdy).symm
      dsimp only at heq
      have hsub_eq : x - x0 = y - x0 := by rw [hx_eq, hy_eq, heq]
      omega
    calc
      S.card = (S.image (fun x => (x - x0) / p)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((k - 1) / p + 1)).card := Finset.card_le_card hmaps
      _ = (k - 1) / p + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change S.card ≤ (k - 1) / p + 1
    rw [hne]; exact Nat.zero_le _

/-- Fact (F3)+(F4) for cubes: for a prime `p < k` in a cube rough-deleted window with `a > k^3`,
the number `N'_p` of members `x ∈ M` with `3 ∤ v_p(x)` satisfies `N'_p ≤ gamma3 p k`. -/
theorem cube_nonzero_count_le_gamma3 {a k p : ℕ} {T : Finset ℕ}
    (hk : 4 ≤ k) (ha : k ^ 3 < a) (hp : Nat.Prime p) (hpk : p < k)
    (hw : IsRoughDeletedPowerWindow 3 a k T) :
    let M := Finset.Icc a (a + k - 1) \ T
    (M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)).card ≤ gamma3 p k := by
  intro M
  let mults := (Finset.Icc a (a + k - 1)).filter (fun x => p ∣ x)
  let nz := M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)
  have hsub_mults : nz ⊆ mults := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxM, hne0⟩
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxM).1, ?_⟩
    have hfac_pos : x.factorization p ≠ 0 := fun h0 => hne0 (by simp [h0])
    have hx_ne0 : x ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxM).1).1
      have := pow_pos (by omega : 0 < k) 3; omega
    exact (hp.dvd_iff_one_le_factorization hx_ne0).mpr (Nat.pos_of_ne_zero hfac_pos)
  have hmults_sub_M : mults ⊆ M := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxIcc, hdvd⟩
    exact Finset.mem_sdiff.mpr ⟨hxIcc, fun hxT => hw.2.1 x hxT p hp hpk hdvd⟩
  have hcard_le : mults.card ≤ (k - 1) / p + 1 :=
    card_multiples_in_window_le a k p (by omega) hp.pos
  unfold gamma3
  dsimp only
  split_ifs with hcond
  · rcases hcond with ⟨hk_le_sq, h3dvd⟩
    by_cases hlt : mults.card < (k - 1) / p + 1
    · exact le_trans (Finset.card_le_card hsub_mults) (by omega)
    · have hcard_eq : mults.card = (k - 1) / p + 1 := by omega
      have hne_eq : nz ≠ mults := by
        intro heq
        rcases hw.2.2 with ⟨y, hy⟩
        have hM_ne0 : ∀ x ∈ M, x ≠ 0 := by
          intro x hx
          have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1
          have := pow_pos (by omega : 0 < k) 3; omega
        have hsum_3dvd : 3 ∣ ∑ x ∈ M, x.factorization p := by
          have hfac := congr_arg (fun n => n.factorization p) hy
          rw [Nat.factorization_prod hM_ne0, Finsupp.finsetSum_apply,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
          exact ⟨y.factorization p, hfac.symm⟩
        have hsum_mults : ∑ x ∈ M, x.factorization p = ∑ x ∈ mults, x.factorization p := by
          symm
          refine Finset.sum_subset hmults_sub_M (fun x hxM hxnot => ?_)
          have hndvd : ¬ (p ∣ x) := fun hd =>
            hxnot (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxM).1, hd⟩)
          exact Nat.factorization_eq_zero_of_not_dvd hndvd
        rw [hsum_mults] at hsum_3dvd
        let sqMults := mults.filter (fun x => p * p ∣ x)
        have hsq_le1 : sqMults.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
          have hxd : p * p ∣ x := (Finset.mem_filter.mp hx).2
          have hyd : p * p ∣ y := (Finset.mem_filter.mp hy).2
          by_contra hxy
          rcases lt_or_gt_of_ne hxy with hlt' | hgt'
          · have hd := Nat.le_of_dvd (by omega) (Nat.dvd_sub hyd hxd); omega
          · have hd := Nat.le_of_dvd (by omega) (Nat.dvd_sub hxd hyd); omega
        have hnon_sq : ∀ x ∈ mults \ sqMults, x.factorization p = 1 := by
          intro x hx
          have hx_m := (Finset.mem_sdiff.mp hx).1
          have hpd : p ∣ x := (Finset.mem_filter.mp hx_m).2
          have hnp2 : ¬ (p * p ∣ x) := fun h =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hx_m, h⟩)
          have hx0 : x ≠ 0 := hM_ne0 x (hmults_sub_M hx_m)
          have hge1 : 1 ≤ x.factorization p := (hp.dvd_iff_one_le_factorization hx0).mp hpd
          have hlt2 : x.factorization p < 2 := by
            by_contra hge2
            have : p ^ 2 ∣ x := (hp.pow_dvd_iff_le_factorization hx0).mpr (by omega)
            exact hnp2 (by simpa [sq] using this)
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsq_le1 with hsq0 | hsq1
        · rw [Finset.card_eq_zero] at hsq0
          have hsum_eq : ∑ x ∈ mults, x.factorization p = mults.card := by
            have h1 : mults \ sqMults = mults := by simp [hsq0]
            calc
              ∑ x ∈ mults, x.factorization p = ∑ x ∈ mults, 1 :=
                Finset.sum_congr rfl (fun x hx => hnon_sq x (h1.symm ▸ hx))
              _ = mults.card := by simp
          rw [hsum_eq, hcard_eq] at hsum_3dvd
          rcases h3dvd with ⟨r, hr⟩; rw [hr] at hsum_3dvd; omega
        · rcases Finset.card_eq_one.mp hsq1 with ⟨x0, hx0_eq⟩
          have hx0_mem : x0 ∈ mults :=
            (Finset.mem_filter.mp (hx0_eq ▸ Finset.mem_singleton_self x0)).1
          have hx0_nz : (x0.factorization p : ZMod 3) ≠ 0 := by
            have : x0 ∈ nz := heq.symm ▸ hx0_mem
            exact (Finset.mem_filter.mp this).2
          have hsum_split : ∑ x ∈ mults, x.factorization p =
              x0.factorization p + (mults.card - 1) := by
            have herase : mults \ sqMults = mults.erase x0 := by
              rw [hx0_eq, Finset.sdiff_singleton_eq_erase]
            rw [← Finset.add_sum_erase _ _ hx0_mem]
            congr 1
            calc
              ∑ x ∈ mults.erase x0, x.factorization p = ∑ x ∈ mults.erase x0, 1 :=
                Finset.sum_congr rfl (fun x hx => hnon_sq x (herase.symm ▸ hx))
              _ = (mults.erase x0).card := by simp
              _ = mults.card - 1 := Finset.card_erase_of_mem hx0_mem
          rw [hsum_split, hcard_eq] at hsum_3dvd
          rcases h3dvd with ⟨r, hr⟩
          have : 3 ∣ x0.factorization p := by
            rw [hr] at hsum_3dvd
            have : x0.factorization p + (3 * r + 1 - 1) = x0.factorization p + 3 * r := by omega
            rw [this] at hsum_3dvd; omega
          exact hx0_nz ((ZMod.natCast_eq_zero_iff _ _).mpr this)
      have hssub : nz ⊂ mults := Finset.ssubset_iff_subset_ne.mpr ⟨hsub_mults, hne_eq⟩
      have hlt := Finset.card_lt_card hssub
      change nz.card ≤ (k - 1) / p
      omega
  · exact le_trans (Finset.card_le_card hsub_mults) hcard_le

/-- **Lemma C (`lemmaC_cube_count`, companion paper Lemma 17 eqs. `(C2)` and `(C1)`)**:
Pure-integer cube count bounds for `l = 3, k ≥ 4, a > k^3`. -/
theorem lemmaC_cube_count {a k : ℕ} {T S : Finset ℕ}
    (hk : 4 ≤ k) (ha : k ^ 3 < a)
    (hw : IsRoughDeletedPowerWindow 3 a k T) :
    let M := Finset.Icc a (a + k - 1) \ T
    let O := primesBelowFinset k \ S
    let n0 : ℤ := (typeFiber 3 M O 0).card
    let n1 : ℤ := (M.filter (fun x => (O.filter (fun p => (x.factorization p : ZMod 3) ≠ 0)).card = 1)).card
    let Opos := O.filter (fun p => (M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)).Nonempty)
    let H : ℤ := ∑ p ∈ O, ((M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)).card : ℤ)
    let B : ℤ := ((3 ^ (S.card + 1) - 1) / 2 : ℕ)
    n1 ≤ (Opos.card : ℤ) + B - n0 ^ 2 ∧
    2 * (M.card : ℤ) ≤ H + (Opos.card : ℤ) + B + 2 * n0 - n0 ^ 2 := by
  classical
  intro M O n0 n1 Opos H B
  have hm1 : 1 ≤ a := by have := pow_pos (by omega : 0 < k) 3; omega
  have hM_win : ∀ x ∈ M, a ≤ x ∧ x ≤ a + k - 1 :=
    fun x hx => Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
  have hM_rough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → 3 ∣ x.factorization p :=
    roughDeleted_rough_dvd hm1 hw
  let ep : O → (O → ZMod 3) := fun p q => if q = p then (1 : ZMod 3) else 0
  let xp : O → ℕ := fun p => (typeFiber 3 M O (ep p)).card
  let yp : O → ℕ := fun p => (typeFiber 3 M O (-(ep p))).card
  have hep_ne0 : ∀ p : O, ep p ≠ 0 := by
    intro p h0; have := congr_fun h0 p; simp [ep] at this
  have hneg_ep_ne0 : ∀ p : O, -(ep p) ≠ 0 := fun p h => hep_ne0 p (neg_eq_zero.mp h)
  have hep_inj : Function.Injective ep := by
    intro p q h; by_contra hne
    have := congr_fun h p; simp [ep, hne] at this
  have hep_ne_neg : ∀ p q : O, ep p ≠ -(ep q) := by
    intro p q h
    have hp := congr_fun h p
    by_cases hpq : p = q
    · subst hpq; simp [ep] at hp; revert hp; decide
    · simp [ep, hpq] at hp
  have hKa := lemmaK_a (l := 3) (S := S) (by decide) (by omega) ha hM_win hM_rough
  have hKc := lemmaK_c (S := S) (by omega) ha hM_win hM_rough
  dsimp only at hKa hKc
  have hJ1 : (3 - 1) / 2 = 1 := by decide
  rw [hJ1, one_mul] at hKa
  let T1 : Finset (O → ZMod 3) := Finset.univ.image ep
  let T2 : Finset (O → ZMod 3) := Finset.univ.image (fun p => -(ep p))
  have hdisj12 : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rcases Finset.mem_image.mp ht1 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨q, _, hq⟩
    exact hep_ne_neg p q hq.symm
  have h0_not_T1 : (0 : O → ZMod 3) ∉ T1 := by
    intro h; rcases Finset.mem_image.mp h with ⟨p, _, hp⟩; exact hep_ne0 p hp
  have h0_not_T2 : (0 : O → ZMod 3) ∉ T2 := by
    intro h; rcases Finset.mem_image.mp h with ⟨p, _, hp⟩; exact hneg_ep_ne0 p hp
  have hKa_sub :
      (typeFiber 3 M O 0).card * ((typeFiber 3 M O 0).card - 1) +
      (∑ p : O, (xp p * (xp p - 1) + yp p * (yp p - 1))) ≤ 3 ^ S.card - 1 := by
    have hsub : insert (0 : O → ZMod 3) (T1 ∪ T2) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      (f := fun τ : O → ZMod 3 => (typeFiber 3 M O τ).card * ((typeFiber 3 M O τ).card - 1))
    rw [Finset.sum_insert (by simp [h0_not_T1, h0_not_T2]),
      Finset.sum_union hdisj12,
      Finset.sum_image (fun p _ q _ h => hep_inj h),
      Finset.sum_image (fun p _ q _ h => hep_inj (neg_injective h)),
      ← Finset.sum_add_distrib] at hle
    exact le_trans hle hKa
  have hKc_sub :
      (typeFiber 3 M O 0).card * ((typeFiber 3 M O 0).card + 1) +
      2 * (∑ p : O, xp p * yp p) ≤ 2 * 3 ^ S.card := by
    have hsub : T1 ∪ T2 ⊆ (Finset.univ : Finset (O → ZMod 3)).erase 0 := by
      intro t ht
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h0; subst h0
      rcases Finset.mem_union.mp ht with h | h
      · exact h0_not_T1 h
      · exact h0_not_T2 h
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      (f := fun τ : O → ZMod 3 => (typeFiber 3 M O τ).card * (typeFiber 3 M O (-τ)).card)
    rw [Finset.sum_union hdisj12,
      Finset.sum_image (fun p _ q _ h => hep_inj h),
      Finset.sum_image (fun p _ q _ h => hep_inj (neg_injective h))] at hle
    have hT2_eq : ∑ p : O, (typeFiber 3 M O (-(ep p))).card * (typeFiber 3 M O (-(-(ep p)))).card =
        ∑ p : O, xp p * yp p :=
      Finset.sum_congr rfl (fun p _ => by simp [xp, yp, mul_comm])
    rw [hT2_eq] at hle
    have h2 : ∑ p : O, xp p * yp p + ∑ p : O, xp p * yp p = 2 * ∑ p : O, xp p * yp p := by ring
    rw [h2] at hle
    exact le_trans (Nat.add_le_add_left hle _) hKc
  let M1 := M.filter (fun x => (O.filter (fun p => (x.factorization p : ZMod 3) ≠ 0)).card = 1)
  have hM1_eq : M1.card = ∑ p : O, (xp p + yp p) := by
    have hM1_union : M1 = Finset.univ.biUnion (fun p : O =>
        typeFiber 3 M O (ep p) ∪ typeFiber 3 M O (-(ep p))) := by
      ext x
      simp only [M1, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_union, typeFiber]
      constructor
      · rintro ⟨hxM, hcard1⟩
        rcases Finset.card_eq_one.mp hcard1 with ⟨p, hp_eq⟩
        have hp_mem : p ∈ O.filter (fun q => (x.factorization q : ZMod 3) ≠ 0) :=
          hp_eq ▸ Finset.mem_singleton_self p
        rcases Finset.mem_filter.mp hp_mem with ⟨hpO, hxp_ne0⟩
        refine ⟨⟨p, hpO⟩, ?_⟩
        have hval : (x.factorization p : ZMod 3) = 1 ∨ (x.factorization p : ZMod 3) = 2 := by
          generalize (x.factorization p : ZMod 3) = z at hxp_ne0 ⊢
          fin_cases z
          · exact absurd rfl hxp_ne0
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hval with h1 | h2
        · left
          refine ⟨hxM, ?_⟩
          ext ⟨q, hqO⟩
          by_cases hqp : q = p
          · subst hqp; simp [classOn, ep, h1]
          · simp only [classOn, ep, Subtype.mk.injEq, if_neg hqp]
            by_contra hnz
            have : q ∈ O.filter (fun r => (x.factorization r : ZMod 3) ≠ 0) :=
              Finset.mem_filter.mpr ⟨hqO, hnz⟩
            rw [hp_eq, Finset.mem_singleton] at this
            exact hqp this
        · right
          refine ⟨hxM, ?_⟩
          ext ⟨q, hqO⟩
          by_cases hqp : q = p
          · subst hqp; simp [classOn, ep, h2]; decide
          · simp only [classOn, ep, Pi.neg_apply, Subtype.mk.injEq, if_neg hqp, neg_zero]
            by_contra hnz
            have : q ∈ O.filter (fun r => (x.factorization r : ZMod 3) ≠ 0) :=
              Finset.mem_filter.mpr ⟨hqO, hnz⟩
            rw [hp_eq, Finset.mem_singleton] at this
            exact hqp this
      · rintro ⟨⟨p, hpO⟩, (⟨hxM, htau⟩ | ⟨hxM, htau⟩)⟩
        · refine ⟨hxM, ?_⟩
          have hset : O.filter (fun q => (x.factorization q : ZMod 3) ≠ 0) = {p} := by
            ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hqO, hnz⟩
              have hq := congr_fun htau ⟨q, hqO⟩
              simp only [classOn, ep, Subtype.mk.injEq] at hq
              by_contra hne; rw [if_neg hne] at hq; exact hnz hq
            · rintro rfl
              have hq := congr_fun htau ⟨q, hpO⟩
              simp only [classOn, ep] at hq
              exact ⟨hpO, by rw [hq]; decide⟩
          rw [hset, Finset.card_singleton]
        · refine ⟨hxM, ?_⟩
          have hset : O.filter (fun q => (x.factorization q : ZMod 3) ≠ 0) = {p} := by
            ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hqO, hnz⟩
              have hq := congr_fun htau ⟨q, hqO⟩
              simp only [classOn, ep, Pi.neg_apply, Subtype.mk.injEq] at hq
              by_contra hne; rw [if_neg hne, neg_zero] at hq; exact hnz hq
            · rintro rfl
              have hq := congr_fun htau ⟨q, hpO⟩
              simp only [classOn, ep, Pi.neg_apply] at hq
              exact ⟨hpO, by rw [hq]; decide⟩
          rw [hset, Finset.card_singleton]
    rw [hM1_union, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hep_ne_neg p p ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    · intro p _ q _ hpq
      exact Finset.disjoint_left.mpr (fun x hx1 hx2 => by
        rcases Finset.mem_union.mp hx1 with h1 | h1 <;>
          rcases Finset.mem_union.mp hx2 with h2 | h2
        · exact hpq (hep_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        · exact hep_ne_neg p q ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        · exact hep_ne_neg q p ((Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h1).2)
        · exact hpq (hep_inj (neg_injective ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))))
  have h2_n1_bound :
      2 * M1.card + 2 * (typeFiber 3 M O 0).card ^ 2 ≤
      2 * Opos.card + (3 ^ (S.card + 1) - 1) := by
    let P1 := (Finset.univ : Finset O).filter (fun p => 1 ≤ xp p + yp p)
    have hP1_le : P1.card ≤ Opos.card := by
      have hmaps : P1.image Subtype.val ⊆ Opos := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        have hge1 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨p.2, ?_⟩
        by_cases hxp : 0 < xp p
        · rcases Finset.card_pos.mp hxp with ⟨x, hx⟩
          have hxM := (Finset.mem_filter.mp hx).1
          have ht := congr_fun (Finset.mem_filter.mp hx).2 p
          simp only [classOn, ep] at ht
          exact ⟨x, Finset.mem_filter.mpr ⟨hxM, by rw [ht]; decide⟩⟩
        · have hyp : 0 < yp p := by omega
          rcases Finset.card_pos.mp hyp with ⟨x, hx⟩
          have hxM := (Finset.mem_filter.mp hx).1
          have ht := congr_fun (Finset.mem_filter.mp hx).2 p
          simp only [classOn, ep, Pi.neg_apply] at ht
          exact ⟨x, Finset.mem_filter.mpr ⟨hxM, by rw [ht]; decide⟩⟩
      calc
        P1.card = (P1.image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ Opos.card := Finset.card_le_card hmaps
    have hsum_pointwise : 2 * ∑ p : O, (xp p + yp p) ≤
        2 * P1.card + (∑ p : O, (xp p * (xp p - 1) + yp p * (yp p - 1))) +
        2 * (∑ p : O, xp p * yp p) := by
      have hP1_sum : 2 * P1.card = ∑ p : O, if 1 ≤ xp p + yp p then 2 else 0 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
          mul_comm]
      rw [hP1_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun p _ => ?_)
      by_cases h0 : xp p + yp p = 0
      · have hx0 : xp p = 0 := by omega
        have hy0 : yp p = 0 := by omega
        simp [hx0, hy0]
      · rw [if_pos (by omega : 1 ≤ xp p + yp p)]
        have hstep : ∀ a b : ℕ, 1 ≤ a + b →
            2 * (a + b) ≤ 2 + (a * (a - 1) + b * (b - 1)) + 2 * (a * b) := by
          intro a b hab
          have hm : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
            rcases a with _ | a <;> rcases b with _ | b <;> simp <;> ring
          rw [add_assoc, ← hm]
          generalize hN : a + b = N at hab ⊢
          rcases N with _ | d
          · omega
          · rcases d with _ | d'
            · simp
            · change 2 * (d' + 2) ≤ 2 + (d' + 2) * (d' + 1)
              nlinarith
        exact hstep (xp p) (yp p) (by omega)
    have hn0_ident :
        (typeFiber 3 M O 0).card * ((typeFiber 3 M O 0).card - 1) +
        (typeFiber 3 M O 0).card * ((typeFiber 3 M O 0).card + 1) =
        2 * (typeFiber 3 M O 0).card ^ 2 := by
      rcases (typeFiber 3 M O 0).card with _ | d
      · simp
      · change (d + 1) * d + (d + 1) * (d + 2) = 2 * (d + 1) ^ 2
        ring
    have hpow3 : 3 ^ (S.card + 1) - 1 = (3 ^ S.card - 1) + 2 * 3 ^ S.card := by
      have hpos : 1 ≤ 3 ^ S.card := pow_pos (by decide : 0 < 3) _
      rw [pow_succ]; omega
    rw [hM1_eq, hpow3]
    omega
  have hB_eq : 2 * B = (3 ^ (S.card + 1) - 1 : ℕ) := by
    have h2dvd : 2 ∣ 3 ^ (S.card + 1) - 1 := by
      have hodd : 3 ^ (S.card + 1) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    have hnat : 2 * ((3 ^ (S.card + 1) - 1) / 2) = 3 ^ (S.card + 1) - 1 :=
      Nat.mul_div_cancel' h2dvd
    dsimp only [B]
    exact_mod_cast hnat
  have hC2 : n1 ≤ (Opos.card : ℤ) + B - n0 ^ 2 := by
    have hz : 2 * n1 + 2 * n0 ^ 2 ≤ 2 * (Opos.card : ℤ) + ((3 ^ (S.card + 1) - 1 : ℕ) : ℤ) := by
      dsimp only [n0, n1]
      exact_mod_cast h2_n1_bound
    linarith
  let M2 := M.filter (fun x => 2 ≤ (O.filter (fun p => (x.factorization p : ZMod 3) ≠ 0)).card)
  have hM_card_part : M.card = (typeFiber 3 M O 0).card + M1.card + M2.card := by
    have hM0_eq : typeFiber 3 M O 0 =
        M.filter (fun x => (O.filter (fun p => (x.factorization p : ZMod 3) ≠ 0)).card = 0) := by
      ext x; simp only [typeFiber, Finset.mem_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · rintro ⟨hxM, ht0⟩
        refine ⟨hxM, fun p hpO => ?_⟩
        simpa [classOn] using congr_fun ht0 ⟨p, hpO⟩
      · rintro ⟨hxM, hall⟩
        refine ⟨hxM, ?_⟩
        ext ⟨p, hpO⟩
        exact not_not.mp (hall hpO)
    have hu : M = (typeFiber 3 M O 0 ∪ M1) ∪ M2 := by
      ext x
      rw [hM0_eq]
      simp only [M1, M2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hxM
        by_cases h0 : (O.filter (fun p => (x.factorization p : ZMod 3) ≠ 0)).card = 0
        · exact Or.inl (Or.inl ⟨hxM, h0⟩)
        · by_cases h1 : (O.filter (fun p => (x.factorization p : ZMod 3) ≠ 0)).card = 1
          · exact Or.inl (Or.inr ⟨hxM, h1⟩)
          · exact Or.inr ⟨hxM, by omega⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint (typeFiber 3 M O 0) M1 := by
      rw [hM0_eq, Finset.disjoint_left]; intro x h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (typeFiber 3 M O 0 ∪ M1) M2 := by
      rw [hM0_eq, Finset.disjoint_left]; intro x h1 h2
      have c := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · have a := (Finset.mem_filter.mp h).2; omega
      · have b := (Finset.mem_filter.mp h).2; omega
    conv_lhs => rw [hu]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hH_ge : M1.card + 2 * M2.card ≤
      ∑ p ∈ O, (M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)).card := by
    have hswap : ∑ p ∈ O, (M.filter (fun x => (x.factorization p : ZMod 3) ≠ 0)).card =
        ∑ x ∈ M, (O.filter (fun p => (x.factorization p : ZMod 3) ≠ 0)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    have hd12 : Disjoint M1 M2 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hsub : M1 ∪ M2 ⊆ M := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc
      M1.card + 2 * M2.card = (∑ _x ∈ M1, 1) + (∑ _x ∈ M2, 2) := by simp [mul_comm]
      _ ≤ (∑ x ∈ M1, (O.filter (fun p => (x.factorization p : ZMod 3) ≠ 0)).card) +
          (∑ x ∈ M2, (O.filter (fun p => (x.factorization p : ZMod 3) ≠ 0)).card) := by
        apply Nat.add_le_add
        · exact Finset.sum_le_sum (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
        · exact Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
      _ = ∑ x ∈ M1 ∪ M2, (O.filter (fun p => (x.factorization p : ZMod 3) ≠ 0)).card :=
        (Finset.sum_union hd12).symm
      _ ≤ ∑ x ∈ M, (O.filter (fun p => (x.factorization p : ZMod 3) ≠ 0)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hC1 : 2 * (M.card : ℤ) ≤ H + (Opos.card : ℤ) + B + 2 * n0 - n0 ^ 2 := by
    have hpart_z : (M.card : ℤ) = n0 + n1 + (M2.card : ℤ) := by
      dsimp only [n0, n1]; exact_mod_cast hM_card_part
    have hH_z : n1 + 2 * (M2.card : ℤ) ≤ H := by
      dsimp only [n1, H]; rw [← Nat.cast_sum]; exact_mod_cast hH_ge
    linarith
  exact ⟨hC2, hC1⟩

/-- Final form of Lemma C: `2 * T.card ≥ 2 * k - ∑_{p ∈ O} gamma3 p k - O.card - (3^(S.card + 1) + 1) / 2`. -/
theorem lemmaC_cube_V {a k : ℕ} {T S : Finset ℕ}
    (hk : 4 ≤ k) (ha : k ^ 3 < a)
    (hw : IsRoughDeletedPowerWindow 3 a k T) :
    let O := primesBelowFinset k \ S
    (2 * (k : ℤ) - (∑ p ∈ O, (gamma3 p k : ℤ)) - (O.card : ℤ) -
      (((3 ^ (S.card + 1) + 1) / 2 : ℕ) : ℤ)) ≤ 2 * (T.card : ℤ) := by
  intro O
  have ⟨_, hC1⟩ := lemmaC_cube_count (S := S) hk ha hw
  have hM_card : (Finset.Icc a (a + k - 1) \ T).card = k - T.card := by
    have hT_sub : T ⊆ Finset.Icc a (a + k - 1) := by
      intro t ht; have h := Finset.mem_Icc.mp (hw.1 ht); rw [Finset.mem_Icc]; omega
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, Nat.card_Icc]
    have : a + k - 1 + 1 - a = k := by omega
    rw [this]
  have hT_le : T.card ≤ k := by
    have hT_sub : T ⊆ Finset.Icc a (a + k - 1) := by
      intro t ht; have h := Finset.mem_Icc.mp (hw.1 ht); rw [Finset.mem_Icc]; omega
    have hc := Finset.card_le_card hT_sub
    rw [Nat.card_Icc] at hc; omega
  have hH_le : (∑ p ∈ O, (((Finset.Icc a (a + k - 1) \ T).filter
      (fun x => (x.factorization p : ZMod 3) ≠ 0)).card : ℤ)) ≤ ∑ p ∈ O, (gamma3 p k : ℤ) := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hp_mem := mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1
    exact_mod_cast cube_nonzero_count_le_gamma3 hk ha hp_mem.2 hp_mem.1 hw
  have hOpos_le : ((O.filter (fun p => ((Finset.Icc a (a + k - 1) \ T).filter
      (fun x => (x.factorization p : ZMod 3) ≠ 0)).Nonempty)).card : ℤ) ≤ O.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ O)
  have hquad : ∀ n : ℤ, 2 * n - n ^ 2 ≤ 1 := fun n => by nlinarith [sq_nonneg (n - 1)]
  have hB1 : (((3 ^ (S.card + 1) - 1) / 2 : ℕ) : ℤ) + 1 =
      (((3 ^ (S.card + 1) + 1) / 2 : ℕ) : ℤ) := by
    have hpos : 1 ≤ 3 ^ (S.card + 1) := pow_pos (by decide : 0 < 3) _
    have hnat : (3 ^ (S.card + 1) - 1) / 2 + 1 = (3 ^ (S.card + 1) + 1) / 2 := by omega
    exact_mod_cast hnat
  have hMz : ((Finset.Icc a (a + k - 1) \ T).card : ℤ) = (k : ℤ) - (T.card : ℤ) := by
    rw [hM_card]; omega
  rw [hMz] at hC1
  linarith [hquad ((typeFiber 3 (Finset.Icc a (a + k - 1) \ T) O 0).card : ℤ)]

/-! ## 5. Lemma Q (`(H4)` Exponent Bound & Monotonicity, Companion Paper eq. (lemmaQ)) -/

private theorem card_multiset_fixed_size (N h : ℕ) (hN : 1 ≤ N) :
    ((Fintype.piFinset (fun _ : Fin N => Finset.range (h + 1))).filter
      (fun c : Fin N → ℕ => ∑ i : Fin N, c i = h)).card = (N + h - 1).choose h := by
  induction N generalizing h with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero =>
      simp only [Nat.reduceAdd, Nat.add_sub_cancel_left]
      rw [Nat.choose_self]
      have hsing : ((Fintype.piFinset (fun _ : Fin 1 => Finset.range (h + 1))).filter
          (fun c : Fin 1 → ℕ => ∑ i : Fin 1, c i = h)) = {fun _ => h} := by
        ext c
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_one,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hc0⟩; ext i; fin_cases i; exact hc0
        · rintro rfl; exact ⟨fun _ => Nat.lt_succ_self h, rfl⟩
      rw [hsing, Finset.card_singleton]
    | succ M =>
      let S := (Fintype.piFinset (fun _ : Fin (M + 2) => Finset.range (h + 1))).filter
        (fun c : Fin (M + 2) → ℕ => ∑ i : Fin (M + 2), c i = h)
      have hmaps : ∀ c ∈ S, c 0 ∈ Finset.range (h + 1) := by
        intro c hc
        exact Finset.mem_range.mpr (by
          have := (Finset.mem_filter.mp hc).2
          rw [Fin.sum_univ_succ] at this; omega)
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib : ∀ a ∈ Finset.range (h + 1),
          (S.filter (fun c => c 0 = a)).card = (M + (h - a)).choose (h - a) := by
        intro a ha
        have ha_le : a ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hrec := ih (h - a) (by omega)
        have hsub : M + 1 + (h - a) - 1 = M + (h - a) := by omega
        rw [hsub] at hrec
        rw [← hrec]
        refine Finset.card_bij (fun c _ => fun i : Fin (M + 1) => c i.succ) ?_ ?_ ?_
        · intro c hc
          rcases Finset.mem_filter.mp hc with ⟨hcS, hc0⟩
          rcases Finset.mem_filter.mp hcS with ⟨_, hsum⟩
          rw [Fin.sum_univ_succ, hc0] at hsum
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), ?_⟩
          · have hi_le : c i.succ ≤ h - a := by
              have := Finset.single_le_sum (f := fun j : Fin (M + 1) => c j.succ)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            exact Finset.mem_range.mpr (by omega)
          · dsimp only; omega
        · intro c1 h1 c2 h2 heq
          have ha1 := (Finset.mem_filter.mp h1).2
          have ha2 := (Finset.mem_filter.mp h2).2
          ext i
          refine Fin.cases (ha1.trans ha2.symm) (fun j => congr_fun heq j) i
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hw_pi, hw_sum⟩
          refine ⟨Fin.cons a w, ?_, by ext j; simp⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp⟩
          · refine Fintype.mem_piFinset.mpr (fun i => Fin.cases ?_ ?_ i)
            · simp [Finset.mem_range]; omega
            · intro j
              have hj := Finset.mem_range.mp (Fintype.mem_piFinset.mp hw_pi j)
              simp [Finset.mem_range]; omega
          · rw [Fin.sum_univ_succ]; simp [hw_sum]; omega
      rw [Finset.sum_congr rfl hfib]
      have hreidx : ∑ a ∈ Finset.range (h + 1), (M + (h - a)).choose (h - a) =
          ∑ b ∈ Finset.range (h + 1), (M + b).choose b := by
        refine Finset.sum_bij (fun a _ => h - a) ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
        · intro a1 h1 a2 h2 heq; rw [Finset.mem_range] at h1 h2; omega
        · intro b hb; rw [Finset.mem_range] at hb
          exact ⟨h - b, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hreidx]
      have hsub_goal : M + 1 + 1 + h - 1 = M + h + 1 := by omega
      rw [hsub_goal]
      clear S hmaps hfib hreidx hsub_goal
      induction h with
      | zero => simp
      | succ h ihh =>
        rw [Finset.sum_range_succ, ihh]
        have h1 : M + (h + 1) + 1 = (M + h + 1) + 1 := by omega
        rw [h1, Nat.choose_succ_succ (M + h + 1) h]
        have h2 : M + h + 1 = M + (h + 1) := by omega
        rw [h2, add_comm]

/-- **Lemma Q (`lemmaQ_choose_le_pow`, companion paper eq. (lemmaQ))**:
For a rough-deleted `q`-th power window with `q ≥ 3, k ≥ 2, m > k ^ q` and a subset `F ⊆ M`
whose `O`-types are all `0`, `Nat.choose (F.card + q - 2) (q - 1) ≤ q ^ S.card`. -/
theorem lemmaQ_choose_le_pow {q k m : ℕ} [NeZero q] {M S F : Finset ℕ}
    (hq : 3 ≤ q) (hk : 2 ≤ k) (hm : k ^ q < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → q ∣ x.factorization p)
    (hFM : F ⊆ M) (hFpos : 1 ≤ F.card)
    (hFsupp : ∀ x ∈ F, classOn q (primesBelowFinset k \ S) x = 0) :
    (F.card + q - 2).choose (q - 1) ≤ q ^ S.card := by
  classical
  let N := F.card
  let e : Fin N ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let dom := (Fintype.piFinset (fun _ : Fin N => Finset.range q)).filter
    (fun c : Fin N → ℕ => ∑ i : Fin N, c i = q - 1)
  have hdom_card : dom.card = (N + (q - 1) - 1).choose (q - 1) := by
    simpa [dom, Nat.sub_add_cancel (by omega : 1 ≤ q)] using card_multiset_fixed_size N (q - 1) hFpos
  have hsub_eq : N + (q - 1) - 1 = F.card + q - 2 := by omega
  rw [← hsub_eq, ← hdom_card]
  have huniv_card : (Finset.univ : Finset (S → ZMod q)).card = q ^ S.card := by
    rw [Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
  rw [← huniv_card]
  let cS := classOn q S
  let tau := classOn q (primesBelowFinset k \ S)
  let msOf : (Fin N → ℕ) → Multiset ℕ :=
    fun c => ∑ i : Fin N, Multiset.replicate (c i) (e i).1
  refine Finset.card_le_card_of_injOn
    (fun c => ((msOf c).map cS).sum) (fun _ _ => Finset.mem_univ _) ?_
  intro c1 hc1 c2 hc2 heq
  rw [Finset.mem_coe, Finset.mem_filter] at hc1 hc2
  have hcard : ∀ c ∈ dom, (msOf c).card = q - 1 := by
    intro c hc
    dsimp only [msOf]
    rw [multiset_card_finset_sum]
    simp only [Multiset.card_replicate]
    exact (Finset.mem_filter.mp hc).2
  have hmemM : ∀ c, ∀ z ∈ msOf c, z ∈ M := by
    intro c z hz
    rcases Multiset.mem_sum.mp hz with ⟨i, _, hi⟩
    rw [(Multiset.mem_replicate.mp hi).2]
    exact hFM (e i).2
  have hO_zero : ∀ c, ((msOf c).map tau).sum = 0 := by
    intro c
    dsimp only [msOf]
    rw [multiset_map_finset_sum, multiset_sum_finset_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    simp only [Multiset.map_replicate, Multiset.sum_replicate]
    dsimp only [tau]
    rw [hFsupp (e i).1 (e i).2, smul_zero]
  have hms : msOf c1 = msOf c2 :=
    multiset_eq_of_classOn_sum_eq hq hk hm hM hrough
      (hmemM c1) (hmemM c2)
      (by rw [hcard c1 (Finset.mem_filter.mpr hc1)]; omega)
      (by rw [hcard c1 (Finset.mem_filter.mpr hc1), hcard c2 (Finset.mem_filter.mpr hc2)])
      (by rw [hcard c1 (Finset.mem_filter.mpr hc1)])
      heq ((hO_zero c1).trans (hO_zero c2).symm)
  ext i
  have hcnt := congr_arg (fun s => Multiset.count (e i).1 s) hms
  have hcnt_sum : ∀ c : Fin N → ℕ, Multiset.count (e i).1 (msOf c) = c i := by
    intro c
    have hadd : ∀ (T : Finset (Fin N)),
        Multiset.count (e i).1 (∑ r ∈ T, Multiset.replicate (c r) (e r).1) =
        ∑ r ∈ T, Multiset.count (e i).1 (Multiset.replicate (c r) (e r).1) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, Multiset.count_add, ih]
    rw [hadd Finset.univ, Finset.sum_eq_single i]
    · simp
    · intro r _ hri
      have hne : (e r).1 ≠ (e i).1 := fun h => hri (e.injective (Subtype.ext h))
      simp [Multiset.count_replicate, hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hcnt_sum c1, hcnt_sum c2] at hcnt
  exact hcnt

/-- Pure-`ℕ` monotonicity step for Lemma Q: if `j * (N - 1) ≤ (N - 1 - j) * q`, then
`q^j < C(N + q - 2, q - 1)` propagates from `q` to `q + 1`. -/
theorem lemmaQ_step_mono {N j q : ℕ}
    (hj_lt : j < N - 1) (hq : 2 ≤ q)
    (hcut : j * (N - 1) ≤ (N - 1 - j) * q)
    (hgt : q ^ j < (N + q - 2).choose (q - 1)) :
    (q + 1) ^ j < (N + (q + 1) - 2).choose q := by
  have hrec : (N + (q + 1) - 2).choose q * q =
      (N + q - 1) * (N + q - 2).choose (q - 1) := by
    have hmul := Nat.add_one_mul_choose_eq (N + q - 2) (q - 1)
    have h1 : N + (q + 1) - 2 = N + q - 2 + 1 := by omega
    have h2 : q = q - 1 + 1 := by omega
    have h3 : N + q - 2 + 1 = N + q - 1 := by omega
    rw [h3, ← h2] at hmul
    rw [h1, h3]
    exact hmul.symm
  have hj_lt_q : j < q := by
    by_cases hj0 : j = 0
    · omega
    · have : j * (N - 1) < (N - 1) * q := by
        have h1 : (N - 1 - j) * q < (N - 1) * q :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      rw [mul_comm (N - 1) q] at this
      exact Nat.lt_of_mul_lt_mul_right this
  have hbern : (q - j) * (q + 1) ^ j ≤ q * q ^ j := by
    have h := telescoping_bernoulli_nat (M := q) (d := 1) (R := q) (by omega) j (by omega)
    simpa using h
  have hq2_le : q * q ≤ (q - j) * (q + N - 1) := by
    zify [hj_lt.le, hj_lt_q.le, (by omega : 1 ≤ N), (by omega : 1 ≤ q + N)] at hcut ⊢
    nlinarith
  have hpow_cmp : q * (q + 1) ^ j ≤ (q + N - 1) * q ^ j := by
    have h1 : (q * q) * (q + 1) ^ j ≤ ((q - j) * (q + N - 1)) * (q + 1) ^ j :=
      Nat.mul_le_mul_right _ hq2_le
    have h2 : ((q - j) * (q + N - 1)) * (q + 1) ^ j ≤ (q + N - 1) * (q * q ^ j) := by
      calc
        ((q - j) * (q + N - 1)) * (q + 1) ^ j = (q + N - 1) * ((q - j) * (q + 1) ^ j) := by ring
        _ ≤ (q + N - 1) * (q * q ^ j) := Nat.mul_le_mul_left _ hbern
    have h3 : q * (q * (q + 1) ^ j) ≤ q * ((q + N - 1) * q ^ j) := by
      calc
        q * (q * (q + 1) ^ j) = (q * q) * (q + 1) ^ j := by ring
        _ ≤ (q + N - 1) * (q * q ^ j) := le_trans h1 h2
        _ = q * ((q + N - 1) * q ^ j) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hstrict : (q + 1) ^ j * q < (N + (q + 1) - 2).choose q * q := by
    rw [hrec]
    calc
      (q + 1) ^ j * q = q * (q + 1) ^ j := by ring
      _ ≤ (q + N - 1) * q ^ j := hpow_cmp
      _ < (q + N - 1) * (N + q - 2).choose (q - 1) :=
        Nat.mul_lt_mul_of_pos_left hgt (by omega)
      _ = (N + q - 1) * (N + q - 2).choose (q - 1) := by
        have : q + N - 1 = N + q - 1 := by omega
        rw [this]
  exact Nat.lt_of_mul_lt_mul_right hstrict

/-- All-`q ≥ L` monotonicity corollary of Lemma Q: if `L ≥ 2`, `j < N - 1`,
`j * (N - 1) ≤ (N - 1 - j) * L`, and `L^j < C(N + L - 2, L - 1)`, then
`q^j < C(N + q - 2, q - 1)` for EVERY `q ≥ L`. -/
theorem lemmaQ_gt_for_all_ge {N j L : ℕ}
    (hj_lt : j < N - 1) (hL : 2 ≤ L)
    (hcut : j * (N - 1) ≤ (N - 1 - j) * L)
    (hgt : L ^ j < (N + L - 2).choose (L - 1)) :
    ∀ q, L ≤ q → q ^ j < (N + q - 2).choose (q - 1) := by
  intro q hLq
  obtain ⟨d, rfl⟩ : ∃ d, q = L + d := ⟨q - L, by omega⟩
  clear hLq
  induction d with
  | zero => simpa using hgt
  | succ d ih =>
    have hcut' : j * (N - 1) ≤ (N - 1 - j) * (L + d) :=
      le_trans hcut (Nat.mul_le_mul_left _ (by omega))
    have hstep := lemmaQ_step_mono hj_lt (by omega : 2 ≤ L + d) hcut' ih
    have heq : L + (d + 1) = (L + d) + 1 := by omega
    rw [heq]
    exact hstep

end ConsecutiveComposites
