module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Challenge
public import ConsecutiveComposites
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.SplitIfs

/-!
# Hypothesis-Satisfiability Witnesses, the Conditional Receipt, and Definition Tests

This file checks the trusted definition surface of `Challenge.lean` from the outside:

1. **Hypothesis-satisfiability witnesses.** After setting aside `AtomicLiteratureHyp` and
   `Phase45BaseHyp`, the `_nonvacuous` theorems give examples for each compared statement
   with remaining hypotheses except `lemmaC_complete`, covered by the equivalence below.
   Examples include the composite blocks `[4, 9]`, `[8, 9]`, `[626, 630]`, the subset
   `M = {27}` of the interval `[27, 28]` with `l = 3, k = 2`, and the singleton `B_3`-set `{0}`.
2. **Conditional receipt.** The hypotheses of `lemmaC_complete` (a rough-deleted cube window
   with `k ≥ 4`, `a > k ^ 3`) are satisfiable exactly when the registered open problem
   `CubeRoughWindowConjecture` fails; `lemmaC_complete_conditional` proves that equivalence.
3. **Definition tests.** Selected definitions in `Challenge.lean` have positive and negative
   tests, chosen to catch off-by-one interval ends, strict versus non-strict prime cutoffs,
   the modulus of exponent classes, and argument order. For `CubeRoughWindowConjecture`,
   this file proves only the conditional equivalence above.

Every theorem here is proved from the definitions and Mathlib alone; no compared theorem of
`Challenge.lean` is used.
-/

@[expose] public section

namespace ConsecutiveCompositesChallenge

section NonVacuityWitnesses

/-- `[4, 9]` is a composite block. -/
theorem sanity_IsCompositeBlock_pos : IsCompositeBlock 4 9 := by
  unfold IsCompositeBlock
  decide

/-- `[626, 630]` is a composite block of span `5` starting above `5 ^ 4 = 625`. -/
theorem sanity_IsCompositeBlock_pos_626 : IsCompositeBlock 626 630 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩

theorem theorem1_unique_composite_power_from_literature_nonvacuous :
    ∃ (a : ℕ) (b : ℕ) (l : ℕ) (_ : 3 ≤ l) (_ : IsCompositeBlock a b), True :=
  ⟨4, 9, 3, le_rfl, sanity_IsCompositeBlock_pos, trivial⟩

theorem theorem1_interval_endpoints_from_literature_nonvacuous :
    ∃ (u : ℕ) (v : ℕ) (_l : ℕ) (_ : 2 ≤ u) (_ : u ≤ v) (_ : 2 ≤ (compositesFinset u v).card),
      True :=
  ⟨8, 9, 3, by norm_num, by norm_num, by decide, trivial⟩

theorem theorem5_unique_composite_power_from_phase45_nonvacuous :
    ∃ (a : ℕ) (b : ℕ) (l : ℕ) (_ : 3 ≤ l) (_ : IsCompositeBlock a b), True :=
  ⟨4, 9, 3, le_rfl, sanity_IsCompositeBlock_pos, trivial⟩

theorem theorem5_interval_endpoints_from_phase45_nonvacuous :
    ∃ (u : ℕ) (v : ℕ) (_l : ℕ) (_ : 2 ≤ u) (_ : u ≤ v) (_ : 2 ≤ (compositesFinset u v).card),
      True :=
  ⟨8, 9, 3, by norm_num, by norm_num, by decide, trivial⟩

theorem unique_composite_power_le_500_nonvacuous :
    ∃ (a : ℕ) (b : ℕ) (l : ℕ) (_ : b ≤ 500) (_ : 3 ≤ l) (_ : IsCompositeBlock a b), True :=
  ⟨4, 9, 3, by norm_num, le_rfl, sanity_IsCompositeBlock_pos, trivial⟩

theorem theoremG_unconditional_nonvacuous :
    ∃ (q : ℕ) (m : ℕ) (k : ℕ) (_T : Finset ℕ)
      (_ : q = 4 ∧ 5 ≤ k ∧ k ≤ 2184 ∨ Nat.Prime q ∧ 5 ≤ q ∧ q ≤ 109 ∧ 5 ≤ k ∧ k ≤ 318)
      (_ : k ^ q < m), True :=
  ⟨4, 626, 5, ∅, Or.inl ⟨rfl, by norm_num, by norm_num⟩, by norm_num, trivial⟩

theorem theorem4_unconditional_nonvacuous :
    ∃ (q : ℕ) (a : ℕ) (b : ℕ) (k : ℕ) (_ : IsCompositeBlock a b) (_ : k = b - a + 1)
      (_ : q = 4 ∧ 5 ≤ k ∧ k ≤ 2184 ∨ Nat.Prime q ∧ 5 ≤ q ∧ q ≤ 109 ∧ 5 ≤ k ∧ k ≤ 318)
      (_ : k ^ q < a), True :=
  ⟨4, 626, 630, 5, sanity_IsCompositeBlock_pos_626, by norm_num,
    Or.inl ⟨rfl, by norm_num, by norm_num⟩, by norm_num, trivial⟩

theorem lemmaP_packing_bound_nonvacuous :
    ∃ (l : ℕ) (k : ℕ) (m : ℕ) (M : Finset ℕ) (S : Finset ℕ) (F : Finset ℕ) (_ : 3 ≤ l)
      (_ : 2 ≤ k) (_ : k ^ l < m) (_ : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
      (_ : ∀ x ∈ M, ∀ (p : ℕ), Nat.Prime p → k ≤ p → l ∣ x.factorization p) (_ : F ⊆ M)
      (_ : ∀ x ∈ F, ∀ (p : ℕ), Nat.Prime p → p < k → p ∉ S → l ∣ x.factorization p), True := by
  refine ⟨3, 2, 27, {27}, ∅, {27}, le_rfl, le_rfl, by norm_num, by simp, ?_, subset_rfl,
    ?_, trivial⟩
  · intro x hx p _ _
    rw [Finset.mem_singleton.mp hx, show (27 : ℕ) = 3 ^ 3 by norm_num,
      Nat.prime_three.factorization_pow, Finsupp.single_apply]
    split_ifs <;> simp
  · intro x _ p hp hp2
    exact absurd hp.two_le (by omega)

theorem lemmaS_distinct_class_sums_nonvacuous :
    ∃ (l : ℕ) (k : ℕ) (m : ℕ) (h : ℕ) (M : Finset ℕ) (_ : 3 ≤ l) (_ : 2 ≤ k) (_ : k ^ l < m)
      (_ : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
      (_ : ∀ x ∈ M, ∀ (p : ℕ), Nat.Prime p → k ≤ p → l ∣ x.factorization p) (_ : 1 ≤ h)
      (_ : h ≤ l - 1) (A : Multiset ℕ) (B : Multiset ℕ) (_ : ∀ x ∈ A, x ∈ M)
      (_ : ∀ x ∈ B, x ∈ M) (_ : A.card = h) (_ : B.card = h)
      (_ : (Multiset.map (classMod l (primesBelow k)) A).sum =
        (Multiset.map (classMod l (primesBelow k)) B).sum), True := by
  refine ⟨3, 2, 27, 1, {27}, le_rfl, le_rfl, by norm_num, by simp, ?_, le_rfl, by norm_num,
    {27}, {27}, by simp, by simp, by simp, by simp, rfl, trivial⟩
  intro x hx p _ _
  rw [Finset.mem_singleton.mp hx, show (27 : ℕ) = 3 ^ 3 by norm_num,
    Nat.prime_three.factorization_pow, Finsupp.single_apply]
  split_ifs <;> simp

/-- Every singleton is a `B_h`-set: two size-`h` multisets drawn from `{0}` are both
`replicate h 0`. -/
theorem sanity_IsBhSet_pos : IsBhSet 3 ({0} : Finset (Fin 3 → ZMod 4)) := by
  intro X Y hX hY hXc hYc _
  rw [Multiset.eq_replicate.mpr ⟨hXc, fun b hb => Finset.mem_singleton.mp (hX b hb)⟩,
    Multiset.eq_replicate.mpr ⟨hYc, fun b hb => Finset.mem_singleton.mp (hY b hb)⟩]

theorem b3Set_zmod4_cube_card_le_four_nonvacuous :
    ∃ (A : Finset (Fin 3 → ZMod 4)) (_ : IsBhSet 3 A), True :=
  ⟨{0}, sanity_IsBhSet_pos, trivial⟩

theorem lemmaK_complete_nonvacuous :
    ∃ (l : ℕ) (k : ℕ) (m : ℕ) (_ : NeZero l) (M : Finset ℕ) (_S : Finset ℕ) (_ : 3 ≤ l)
      (_ : 2 ≤ k) (_ : k ^ l < m) (_ : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
      (_ : ∀ x ∈ M, ∀ (p : ℕ), Nat.Prime p → k ≤ p → l ∣ x.factorization p), True := by
  refine ⟨3, 2, 27, ⟨by norm_num⟩, {27}, ∅, le_rfl, le_rfl, by norm_num, by simp, ?_, trivial⟩
  intro x hx p _ _
  rw [Finset.mem_singleton.mp hx, show (27 : ℕ) = 3 ^ 3 by norm_num,
    Nat.prime_three.factorization_pow, Finsupp.single_apply]
  split_ifs <;> simp

theorem lemmaW_complete_nonvacuous :
    ∃ (l : ℕ) (k : ℕ) (m : ℕ) (R : ℕ) (_inst : NeZero l) (M : Finset ℕ) (S : Finset ℕ)
      (_ : 3 ≤ l) (_ : 2 ≤ k) (_ : k ^ l < m) (_ : S ⊆ primesBelowFinset k)
      (_ : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
      (_ : collisionCount l M (primesBelowFinset k \ S) ≤ R), True := by
  refine ⟨3, 2, 27, 0, ⟨by norm_num⟩, {27}, ∅, le_rfl, le_rfl, by norm_num, Finset.empty_subset _,
    by simp, ?_, trivial⟩
  apply le_of_eq
  unfold collisionCount typeFiber
  exact Finset.sum_eq_zero fun τ _ =>
    Nat.sub_eq_zero_of_le ((Finset.card_filter_le _ _).trans (by simp))

end NonVacuityWitnesses

section ConditionalReceipt

/-- The hypotheses of `lemmaC_complete` are satisfiable exactly when the registered open
problem `CubeRoughWindowConjecture` fails (the extra `S : Finset ℕ` is inhabited by `∅`). -/
theorem lemmaC_complete_conditional :
    (∃ (a : ℕ) (k : ℕ) (T : Finset ℕ) (_S : Finset ℕ) (_ : 4 ≤ k) (_ : k ^ 3 < a)
      (_ : IsRoughDeletedPowerWindow 3 a k T), True) ↔ ¬ CubeRoughWindowConjecture := by
  constructor
  · rintro ⟨a, k, T, _, hk, ha, hw, -⟩ hC
    exact hC a k T hk ha hw
  · intro h
    by_contra hne
    exact h fun a k T hk ha hw => hne ⟨a, k, T, ∅, hk, ha, hw, trivial⟩

end ConditionalReceipt

section DefinitionTests

/-! ### Composites, composite products and blocks -/

theorem sanity_IsComposite_pos : IsComposite 4 ∧ IsComposite 9 := by decide

/-- `5` is prime, so not composite. -/
theorem sanity_IsComposite_neg : ¬ IsComposite 5 := by decide

/-- `0` and `1` are not prime but are not composite either (the `4 ≤ n` clause). -/
theorem sanity_IsComposite_neg_small : ¬ IsComposite 1 ∧ ¬ IsComposite 0 := by decide

/-- Closed interval `[8, 10]`: `8 * 9 * 10`. -/
theorem sanity_compositeProd_pos : compositeProd 8 10 = 720 := by decide

/-- The cube witness `4 * 6 * 8 * 9 = 12 ^ 3`, primes `5, 7` skipped. -/
theorem sanity_compositeProd_pos_4_9 : compositeProd 4 9 = 1728 := by decide

/-- A half-open `[8, 10)` would give `72`. -/
theorem sanity_compositeProd_neg : compositeProd 8 10 ≠ 72 := by decide

/-- Including the primes `5, 7` would give `60480`. -/
theorem sanity_compositeProd_neg_primes : compositeProd 4 9 ≠ 4 * 5 * 6 * 7 * 8 * 9 := by decide

theorem sanity_compositesFinset_pos : compositesFinset 4 10 = {4, 6, 8, 9, 10} := by decide

/-- The right endpoint is included. -/
theorem sanity_compositesFinset_neg : compositesFinset 8 9 ≠ {8} := by decide

theorem sanity_IsCompositeBlock_pos_8_9 : IsCompositeBlock 8 9 := by
  unfold IsCompositeBlock
  decide

/-- `a < b` is strict. -/
theorem sanity_IsCompositeBlock_neg_eq : ¬ IsCompositeBlock 9 9 := by
  unfold IsCompositeBlock
  decide

/-- The right endpoint `7` is prime. -/
theorem sanity_IsCompositeBlock_neg : ¬ IsCompositeBlock 4 7 := by
  unfold IsCompositeBlock
  decide

/-! ### Perfect powers and rough-deleted windows -/

/-- `IsPerfectPower l N` reads "`N` is an `l`-th power": `8 = 2 ^ 3`. -/
theorem sanity_IsPerfectPower_pos : IsPerfectPower 3 8 := ⟨2, by norm_num⟩

theorem sanity_IsPerfectPower_pos_cube : IsPerfectPower 3 (compositeProd 4 9) :=
  ⟨12, by decide⟩

/-- `12` is not a cube. -/
theorem sanity_IsPerfectPower_neg : ¬ IsPerfectPower 3 12 := by
  rintro ⟨m, hm⟩
  have hlt : m < 3 := by
    by_contra h
    have h3 : 3 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (not_lt.mp h) 3
    rw [hm] at h3
    norm_num at h3
  interval_cases m <;> norm_num at hm

/-- Argument order: `3` is not an `8`-th power (whereas `8` is a cube). -/
theorem sanity_IsPerfectPower_neg_order : ¬ IsPerfectPower 8 3 := by
  rintro ⟨m, hm⟩
  have hlt : m < 2 := by
    by_contra h
    have h3 : 2 ^ 8 ≤ m ^ 8 := Nat.pow_le_pow_left (not_lt.mp h) 8
    rw [hm] at h3
    norm_num at h3
  interval_cases m <;> norm_num at hm

/-- `[2, 4]` with the `3`-rough interior point `3` deleted: `2 * 4 = 2 ^ 3`. -/
theorem sanity_IsRoughDeletedPowerWindow_pos : IsRoughDeletedPowerWindow 3 2 3 {3} := by
  refine ⟨by decide, ?_, ⟨2, by decide⟩⟩
  intro t ht p hp hpk
  rw [Finset.mem_singleton.mp ht]
  interval_cases p
  · exact absurd hp Nat.not_prime_zero
  · exact absurd hp Nat.not_prime_one
  · decide

/-- `[1, 4]` minus `{2, 3}` multiplies to the square `4`, but `2` has the prime factor
`2 < 4`, so the deletion is not rough. -/
theorem sanity_IsRoughDeletedPowerWindow_neg : ¬ IsRoughDeletedPowerWindow 2 1 4 {2, 3} := by
  rintro ⟨-, hr, -⟩
  exact hr 2 (by simp) 2 Nat.prime_two (by norm_num) (dvd_refl 2)

/-- Without deletion, `2 * 3 * 4 = 24` is not a cube. -/
theorem sanity_IsRoughDeletedPowerWindow_neg_product :
    ¬ IsRoughDeletedPowerWindow 3 2 3 ∅ := by
  rintro ⟨-, -, m, hm⟩
  have hm' : m ^ 3 = 24 := by rw [hm]; decide
  have hlt : m < 3 := by
    by_contra h
    have h3 : 3 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (not_lt.mp h) 3
    rw [hm'] at h3
    norm_num at h3
  interval_cases m <;> norm_num at hm'

/-! ### Primes below a cutoff and exponent classes -/

/-- Strictly below `7`. -/
theorem sanity_primesBelow_pos : primesBelow 7 = [2, 3, 5] := by decide

theorem sanity_primesBelow_neg : primesBelow 7 ≠ [2, 3, 5, 7] := by decide

theorem sanity_primesBelowFinset_pos : primesBelowFinset 8 = {2, 3, 5, 7} := by decide

/-- The cutoff is strict: `7 ∉ primesBelowFinset 7`. -/
theorem sanity_primesBelowFinset_neg : 7 ∉ primesBelowFinset 7 := by decide

/-- `4 = 2 ^ 2`: the exponent of the first listed prime `2` is `2 (mod 3)`. -/
theorem sanity_classMod_pos : classMod 3 [2, 3] 4 ⟨0, by decide⟩ = 2 := by
  show ((Nat.factorization 4 2 : ℕ) : ZMod 3) = 2
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  decide

/-- Index `1` is the prime `3`, which does not divide `4`. -/
theorem sanity_classMod_pos_index : classMod 3 [2, 3] 4 ⟨1, by decide⟩ = 0 := by
  show ((Nat.factorization 4 3 : ℕ) : ZMod 3) = 0
  rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4)]
  decide

/-- `8 = 2 ^ 3`: exponent `3 ≡ 0 (mod 3)`. -/
theorem sanity_classMod_pos_wrap : classMod 3 [2, 3] 8 ⟨0, by decide⟩ = 0 := by
  show ((Nat.factorization 8 2 : ℕ) : ZMod 3) = 0
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  decide

theorem sanity_classMod_neg : classMod 3 [2, 3] 4 ⟨0, by decide⟩ ≠ 0 := by
  show ((Nat.factorization 4 2 : ℕ) : ZMod 3) ≠ 0
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  decide

/-- `8 = 2 ^ 3`: on `O = {2}` its class is `0` modulo `3`. -/
theorem sanity_classOn_pos : classOn 3 {2} 8 = fun _ => 0 := by
  funext p
  obtain ⟨p, hp⟩ := p
  rw [Finset.mem_singleton] at hp
  subst hp
  show ((Nat.factorization 8 2 : ℕ) : ZMod 3) = 0
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  decide

/-- `4 = 2 ^ 2`: on `O = {2}` its class is nonzero modulo `3`. -/
theorem sanity_classOn_neg : classOn 3 {2} 4 ≠ fun _ => 0 := by
  intro h
  have h2 := congrFun h ⟨2, Finset.mem_singleton_self 2⟩
  change ((Nat.factorization 4 2 : ℕ) : ZMod 3) = 0 at h2
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow,
    Finsupp.single_eq_same] at h2
  exact absurd h2 (by decide)

theorem sanity_typeFiber_pos : typeFiber 3 {4, 8} {2} (fun _ => 0) = {8} := by
  unfold typeFiber
  rw [Finset.filter_insert, ite_eq_right_of_eq_false _ _ (eq_false sanity_classOn_neg),
    Finset.filter_singleton, ite_eq_left_of_eq_true _ _ (eq_true sanity_classOn_pos)]

theorem sanity_typeFiber_neg : 4 ∉ typeFiber 3 {4, 8} {2} (fun _ => 0) := fun h =>
  sanity_classOn_neg (Finset.mem_filter.mp h).2

/-- Different classes on `O = {2}`: every fiber of `{4, 8}` has at most one element. -/
theorem sanity_collisionCount_pos : collisionCount 3 {4, 8} {2} = 0 := by
  unfold collisionCount
  refine Finset.sum_eq_zero fun τ _ => ?_
  have hle : (typeFiber 3 {4, 8} {2} τ).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [typeFiber, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ⟨rfl | rfl, ha⟩ <;> rcases hb with ⟨rfl | rfl, hb⟩
    · rfl
    · exact absurd (ha.trans (hb.symm.trans sanity_classOn_pos)) sanity_classOn_neg
    · exact absurd (hb.trans (ha.symm.trans sanity_classOn_pos)) sanity_classOn_neg
    · rfl
  omega

/-- With `O = ∅` every element of `{8, 27}` has the same type: one collision. -/
theorem sanity_collisionCount_pos_one : collisionCount 3 {8, 27} ∅ = 1 := by
  have h : ∀ τ : (∅ : Finset ℕ) → ZMod 3, typeFiber 3 {8, 27} ∅ τ = {8, 27} := by
    intro τ
    unfold typeFiber
    refine Finset.filter_true_of_mem fun x _ => ?_
    funext p
    exact absurd p.2 (Finset.notMem_empty _)
  unfold collisionCount
  simp only [h]
  simp

/-- The count is `|F| - 1` summed, not zero, when two elements share a type. -/
theorem sanity_collisionCount_neg : collisionCount 3 {8, 27} ∅ ≠ 0 := by
  rw [sanity_collisionCount_pos_one]
  decide

/-! ### Signed-combination balls and the packing bound `ν` -/

theorem sanity_posCompWays_pos : posCompWays 3 2 = 2 ∧ posCompWays 0 0 = 1 := by decide

/-- No composition of a positive integer into zero parts. -/
theorem sanity_posCompWays_neg : posCompWays 3 0 ≠ 1 := by decide

theorem sanity_weakCompWays_pos : weakCompWays 3 2 = 6 ∧ weakCompWays 0 0 = 1 := by decide

theorem sanity_weakCompWays_neg : weakCompWays 0 1 ≠ 1 := by decide

/-- Length-`2` vectors with positive part `1` and negative part `1`: `(1, -1)`, `(-1, 1)`. -/
theorem sanity_signedCount_pos : signedCount 2 1 1 = 2 := by decide

theorem sanity_signedCount_neg : signedCount 2 1 1 ≠ 1 := by decide

/-- `|V_0(2)| = 3` for `l = 3`: `(0, 0), (1, -1), (-1, 1)`. -/
theorem sanity_ballCount_pos : ballCount 3 2 0 = 3 ∧ ballCount 3 2 1 = 2 := by decide

theorem sanity_ballCount_neg : ballCount 3 2 0 ≠ 2 := by decide

/-- `β_3(2) = max(3, 2) = 3`. -/
theorem sanity_beta_pos : beta 3 2 = 3 := by decide

/-- A `min` would give `2`. -/
theorem sanity_beta_neg : beta 3 2 ≠ 2 := by decide

theorem sanity_nuAux_pos : nuAux 3 3 0 3 = 2 ∧ nuAux 3 100 7 0 = 7 := by decide

theorem sanity_nuAux_neg : nuAux 3 3 0 3 ≠ 3 := by decide

/-- `ν_3(1) = 2` since `β_3(2) = 3 ≤ 3 ^ 1`. -/
theorem sanity_nu_pos : nu 3 1 = 2 := by decide

theorem sanity_nu_neg : nu 3 1 ≠ 1 := by decide

/-- `∑_{i ≤ 1} 2 ^ i * C(2, i) * C(1, i) = 1 + 4`. -/
theorem sanity_l1BallCount_pos : l1BallCount 1 2 = 5 := by decide

/-- Dropping the factor `2 ^ i` would give `3`. -/
theorem sanity_l1BallCount_neg : l1BallCount 1 2 ≠ 3 := by decide

/-- `γ_3(2, 10) = ⌊9 / 2⌋ + 1 = 5`, and `γ_3(5, 16) = 3` (reduced: `16 ≤ 25`, `3 ∣ 3`). -/
theorem sanity_gamma3_pos : gamma3 2 10 = 5 ∧ gamma3 5 16 = 3 := by decide

theorem sanity_gamma3_neg : gamma3 5 16 ≠ 4 := by decide

/-! ### `B_h`-sets, difference sets and rough composites -/

/-- `0 + 0 = 1 + 1` in `ZMod 2`. -/
theorem sanity_IsBhSet_neg : ¬ IsBhSet 2 ({0, 1} : Finset (ZMod 2)) := by
  intro h
  have hXY := h {0, 0} {1, 1} (by decide) (by decide) (by decide) (by decide) (by decide)
  exact absurd hXY (by decide)

/-- `0 + 2 = 1 + 1` in `ℕ`. -/
theorem sanity_IsBhSet_neg_nat : ¬ IsBhSet 2 ({0, 1, 2} : Finset ℕ) := by
  intro h
  have hXY := h {0, 2} {1, 1} (by decide) (by decide) (by decide) (by decide) (by decide)
  exact absurd hXY (by decide)

theorem sanity_zmod4CubeB3Witness_pos : zmod4CubeB3Witness.card = 4 := by decide

theorem sanity_zmod4CubeB3Witness_neg :
    (fun _ => 1 : Fin 3 → ZMod 4) ∉ zmod4CubeB3Witness := by decide

theorem sanity_diffSet_pos : diffSet ({0, 1} : Finset (ZMod 5)) = {0, 1, 4} := by decide

theorem sanity_diffSet_neg : (2 : ZMod 5) ∉ diffSet ({0, 1} : Finset (ZMod 5)) := by decide

/-- `2A - A` for `A = {0, 1}` in `ZMod 5`: `{-1, 0, 1, 2}`. -/
theorem sanity_twoASubA_pos : twoASubA ({0, 1} : Finset (ZMod 5)) = {0, 1, 2, 4} := by decide

theorem sanity_twoASubA_neg : (3 : ZMod 5) ∉ twoASubA ({0, 1} : Finset (ZMod 5)) := by decide

/-- Composites `≤ 25` coprime to `6`: only `25` (inclusive bound). -/
theorem sanity_roughCompositesUpTo_pos : roughCompositesUpTo {2, 3} 25 = {25} := by decide

/-- `1` has no prime factor and is not prime, but is not composite. -/
theorem sanity_roughCompositesUpTo_neg : 1 ∉ roughCompositesUpTo {2, 3} 25 := by decide

theorem sanity_roughCompositesUpTo_neg_bound : roughCompositesUpTo {2, 3} 24 ≠ {25} := by decide

/-- The named Proposition 10 set `{0, 1, 4} ⊆ ZMod 13` has exactly three elements. -/
theorem sanity_bajnokA_pos : bajnokA = {0, 1, 4} ∧ bajnokA.card = 3 := by decide

/-- `2 ∉ {0, 1, 4}`: the set is not `{0, 1, 2}` (catches a misread element). -/
theorem sanity_bajnokA_neg : (2 : ZMod 13) ∉ bajnokA := by decide

end DefinitionTests

end ConsecutiveCompositesChallenge
