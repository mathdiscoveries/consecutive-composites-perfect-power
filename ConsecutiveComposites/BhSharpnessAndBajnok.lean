module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ConsecutiveComposites.SpanExclusionsAndMain

/-!
# `B_h`-Set Sharpness, Signed-Ball Polynomial `ballCount_five_zero`, & Refutation of Bajnok (2017) Thm C.8

Pure-kernel Lean 4 theorems strengthening `LemmaP.lean` and
`SpanExclusionsAndMain.lean` (zero `sorry`, zero `native_decide`, standard 3 axioms only):
1. **Signed-ball polynomial identity (`ballCount_five_zero`)**:
   exact closed form `ballCount 5 N 0 = 6 * C(N, 4) + 6 * C(N, 3) + 4 * C(N, 2) + 1`
   for `N : ℕ`. Under the nonempty `B_4`-set hypothesis of Bravo–Ruiz–Trujillo (2012,
   Theorem 7), this polynomial agrees with `|2A - 2A|` (just as `ballCount_four_one`
   agrees with `|2A - A|` for nonempty `B_3`-sets in their Theorem 3). The Lean
   declarations prove the combinatorial `ballCount` identities over `ℕ`, not the general
   group sumset theorems.
2. **Refutation of Bajnok (2017 v2, `arXiv:1705.07444v2`, p. 152, Theorem C.8)**:
   `A = {0, 1, 4} ⊂ ZMod 13` is a `B_3`-set of size `3` (`|3A| = 10`) with
   `A - A ⊆ 2A - A` (`|A - A| = 7`, `|2A - A| = 12`, `|(2A - A) ∩ (A - A)| = 7`),
   refuting Bajnok's claimed disjointness and bound `|A| ≤ ⌊(2 |G| - 2)^{1/3}⌋`
   (`3^3 = 27 > 24 = 2 * 13 - 2`).
3. **Exact Sharpness of Lemma P in `(ZMod 4)^3`: `σ((ZMod 4)^3, 3) = 4 < 5 = ν_4(3)`**:
   - Pure algebraic coset-sum upper bound (`b3Set_zmod4_cube_card_le_four`): every `B_3`-set
     `A ⊆ (Fin 3 → ZMod 4)` has `A.card ≤ 4` (zero brute force!).
   - Explicit 4-element witness (`b3Set_zmod4_cube_witness_four`): `{0, e_0, e_1, e_2}`.
   - Tightened Lemma P support bound at `(l, |S|) = (4, 3)` for `LemmaXLocallyFeasible 4 k`
     (`lemmaX_four_card_le_four_of_card_three`).
4. **Universal Active-Set Obstruction (`lemmaX_active_card_ne_exp`)**:
   for every `l ≥ 3` and `(a, c)` witnessing `LemmaXLocallyFeasible l k`,
   `(lemmaXActiveSet k a).card ≠ l` (from column-sum vanishing contradicting `(X2)` at
   `h = l - 1`), yielding immediate pure-algebraic proofs of:
   - `lemmaX_infeasible_four_6 : ¬ LemmaXLocallyFeasible 4 6`;
   - `lemmaX_infeasible_three_4 : ¬ LemmaXLocallyFeasible 3 4`;
   - `lemmaX_infeasible_ge_four_7 : ∀ l ≥ 4, ¬ LemmaXLocallyFeasible l 7`.
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. Signed-Ball Polynomial Closed Form (`l = 5`, `s = 0`) -/

private theorem signedCount_two_two (N : ℕ) :
    signedCount N 2 2 = 6 * Nat.choose N 4 + 6 * Nat.choose N 3 + 2 * Nat.choose N 2 := by
  have hlt2 : ∀ n ≤ 1, signedCount n 2 2 = 0 := by
    intro n hn
    interval_cases n <;> decide
  rcases le_or_gt N 1 with hN1 | hN2
  · rw [hlt2 N hN1]
    interval_cases N <;> decide
  · unfold signedCount posCompWays weakCompWays
    have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.range (N + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      have hN1_ne : N - 1 ≠ 0 := by omega
      simp only [(by decide : (2 : ℕ) ≠ 0), (by decide : (1 : ℕ) ≠ 0), ↓reduceIte,
        hN1_ne, Nat.choose_one_right, Nat.choose_zero_right, Nat.choose_self, mul_one,
        (by decide : 1 - 1 = 0), (by decide : 2 - 1 = 1)]
      have hN1_eq : N - 1 + 2 - 1 = N := by omega
      rw [hN1_eq]
      rcases eq_or_lt_of_le (by omega : 2 ≤ N) with rfl | hN3
      · decide
      · have hN2_ne : N - 2 ≠ 0 := by omega
        have hN2_eq : N - 2 + 2 - 1 = N - 1 := by omega
        simp only [hN2_ne, ↓reduceIte, hN2_eq]
        obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
        have hsub1 : m + 3 - 1 = m + 2 := by omega
        rw [hsub1]
        have hc2 : ∀ k : ℕ, 2 * Nat.choose k 2 = k * (k - 1) := fun k => by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
        have hc3 : ∀ k : ℕ, 6 * Nat.choose (k + 3) 3 = (k + 3) * (k + 2) * (k + 1) := by
          intro k
          induction k with
          | zero => decide
          | succ k ih =>
            rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.choose_succ_succ]
            have h2 := hc2 (k + 3)
            have hsub' : k + 3 - 1 = k + 2 := by omega
            rw [hsub'] at h2
            nlinarith
        have hc4 : ∀ k : ℕ, 24 * Nat.choose (k + 3) 4 = (k + 3) * (k + 2) * (k + 1) * k := by
          intro k
          induction k with
          | zero => decide
          | succ k ih =>
            rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.choose_succ_succ]
            have h3 := hc3 k
            nlinarith
        have hc3m := hc3 m
        have hc4m := hc4 m
        have h2a := hc2 (m + 3)
        have h2b := hc2 (m + 2)
        have hsub_a : m + 3 - 1 = m + 2 := by omega
        have hsub_b : m + 2 - 1 = m + 1 := by omega
        rw [hsub_a] at h2a
        rw [hsub_b] at h2b
        nlinarith
    · intro i _ hi_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
      · simp
      · have hi3 : 1 < i - 1 := by omega
        have hchoose0 : Nat.choose (2 - 1) (i - 1) = 0 := Nat.choose_eq_zero_of_lt hi3
        simp [hchoose0]

/-- **Signed-ball polynomial closed form (`ballCount_five_zero`)**:
Exact combinatorial identity `ballCount 5 N 0 = 6 * C(N, 4) + 6 * C(N, 3) + 4 * C(N, 2) + 1`
for all `N : ℕ`. For nonempty `B_4`-sets of size `N`, this polynomial matches the sumset
cardinality `|2A - 2A|` of Bravo–Ruiz–Trujillo (2012, Theorem 7); the Lean theorem proves
the `ballCount` polynomial identity over `ℕ` (not the general group sumset equality, which
fails at `N = 0` or without the `B_4` hypothesis). -/
theorem ballCount_five_zero (N : ℕ) :
    ballCount 5 N 0 = 6 * Nat.choose N 4 + 6 * Nat.choose N 3 + 4 * Nat.choose N 2 + 1 := by
  have hpairs : (Finset.range 5 ×ˢ Finset.range 5).filter
      (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = 0 ∧ ab.1 + ab.2 ≤ 4) =
      {(0, 0), (1, 1), (2, 2)} := by
    decide
  rw [ballCount, hpairs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have hs00 : signedCount N 0 0 = 1 := by
    unfold signedCount posCompWays weakCompWays
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0; simp [hi0]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hs11 : signedCount N 1 1 = 2 * Nat.choose N 2 := by
    have hmul : 2 * Nat.choose N 2 = N * (N - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
    rw [hmul]
    cases N with
    | zero => decide
    | succ m =>
      unfold signedCount posCompWays weakCompWays
      rw [Finset.sum_eq_single 1]
      · cases m with
        | zero => simp
        | succ m' => simp [Nat.choose_one_right]
      · intro i _ hi1
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
        · simp
        · have hi2 : 2 ≤ i := by omega
          have hchoose0 : Nat.choose 0 (i - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hchoose0]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hs00, hs11, signedCount_two_two]
  omega

/-! ## 2. General `B_h`-Sets and Refutation of Bajnok (2017 v2) Theorem C.8 -/

/-- A finite subset `A` of an additive commutative monoid `G` is a `B_h`-set if every size-`h`
multiset of elements from `A` has a distinct sum in `G`. -/
def IsBhSet {G : Type*} [AddCommMonoid G] (h : ℕ) (A : Finset G) : Prop :=
  ∀ X Y : Multiset G,
    (∀ x ∈ X, x ∈ A) → (∀ y ∈ Y, y ∈ A) →
    X.card = h → Y.card = h → X.sum = Y.sum → X = Y

/-- Difference set `A - A = {a - b : a, b ∈ A}`. -/
def diffSet {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  (A ×ˢ A).image (fun p => p.1 - p.2)

/-- Signed sumset `2A - A = {a + b - c : a, b, c ∈ A}`. -/
def twoASubA {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  ((A ×ˢ A) ×ˢ A).image (fun p => p.1.1 + p.1.2 - p.2)

/-- `3`-fold sumset `3A = {a + b + c : a, b, c ∈ A}`. -/
def threeA {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G) : Finset G :=
  ((A ×ˢ A) ×ˢ A).image (fun p => p.1.1 + p.1.2 + p.2)

/-- Counterexample `A = {0, 1, 4} ⊂ ZMod 13` refuting Bajnok (2017 v2, `arXiv:1705.07444v2`,
p. 152, Theorem C.8). -/
def bajnokA : Finset (ZMod 13) := {0, 1, 4}

theorem bajnokA_card : bajnokA.card = 3 := by decide

theorem bajnokA_threeA_card : (threeA bajnokA).card = 10 := by decide

theorem bajnokA_diffSet_card : (diffSet bajnokA).card = 7 := by decide

theorem bajnokA_twoASubA_card : (twoASubA bajnokA).card = 12 := by decide

/-- `A - A ⊆ 2A - A` for `A = {0, 1, 4} ⊂ ZMod 13` (so `2A - A` and `A - A` are NOT disjoint!). -/
theorem bajnokA_diff_subset_twoASubA : diffSet bajnokA ⊆ twoASubA bajnokA := by decide

theorem bajnokA_inter_card : (twoASubA bajnokA ∩ diffSet bajnokA).card = 7 := by decide

private theorem multiset_card_three_eq {α : Type*} [DecidableEq α] {X : Multiset α}
    (h : X.card = 3) :
    ∃ a b c : α, X = {a, b, c} := by
  rcases Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < X.card) with ⟨a, ha⟩
  let X1 := X.erase a
  have h1 : X = a ::ₘ X1 := (Multiset.cons_erase ha).symm
  have hc1 : X1.card = 2 := by
    have := congr_arg Multiset.card h1
    simp at this
    omega
  rcases Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < X1.card) with ⟨b, hb⟩
  let X2 := X1.erase b
  have h2 : X1 = b ::ₘ X2 := (Multiset.cons_erase hb).symm
  have hc2 : X2.card = 1 := by
    have := congr_arg Multiset.card h2
    simp at this
    omega
  rcases Multiset.card_eq_one.mp hc2 with ⟨c, hc_eq⟩
  exact ⟨a, b, c, by rw [h1, h2, hc_eq]; rfl⟩

/-- `A = {0, 1, 4} ⊂ ZMod 13` is a genuine `B_3`-set (`|3A| = 10 = C(3 + 3 - 1, 3)`). -/
theorem bajnokA_isB3Set : IsBhSet 3 bajnokA := by
  intro X Y hXA hYA hXc hYc hsum
  rcases multiset_card_three_eq hXc with ⟨a, b, c, rfl⟩
  rcases multiset_card_three_eq hYc with ⟨d, e, f, rfl⟩
  have ha : a ∈ bajnokA := hXA a (by simp)
  have hb : b ∈ bajnokA := hXA b (by simp)
  have hc : c ∈ bajnokA := hXA c (by simp)
  have hd : d ∈ bajnokA := hYA d (by simp)
  have he : e ∈ bajnokA := hYA e (by simp)
  have hf : f ∈ bajnokA := hYA f (by simp)
  have hcheck : ∀ x₁ ∈ bajnokA, ∀ x₂ ∈ bajnokA, ∀ x₃ ∈ bajnokA,
      ∀ y₁ ∈ bajnokA, ∀ y₂ ∈ bajnokA, ∀ y₃ ∈ bajnokA,
      x₁ + x₂ + x₃ = y₁ + y₂ + y₃ →
      ({x₁, x₂, x₃} : Multiset (ZMod 13)) = {y₁, y₂, y₃} := by
    decide
  have hsum' : a + b + c = d + e + f := by
    simpa [add_assoc] using hsum
  exact hcheck a ha b hb c hc d hd e he f hf hsum'

/-- **Formal Refutation of Bajnok (2017 v2, p. 152, Theorem C.8)**:
Bajnok claims every `B_3`-set `A` in a finite abelian group `G` satisfies
`|2A - A| + |A - A| ≤ |G|` and hence `|A| ≤ ⌊(2|G| - 2)^{1/3}⌋`. For `G = ZMod 13`,
`A = {0, 1, 4}` is a `B_3`-set with `|2A - A| + |A - A| = 19 > 13` and
`|A|^3 = 27 > 24 = 2 * 13 - 2` (so `|A| = 3 > 2 = ⌊24^{1/3}⌋`). -/
theorem bajnok_thm_C8_refuted :
    ∃ A : Finset (ZMod 13),
      IsBhSet 3 A ∧
      13 < (twoASubA A).card + (diffSet A).card ∧
      2 * 13 - 2 < A.card ^ 3 :=
  ⟨bajnokA, bajnokA_isB3Set, by rw [bajnokA_twoASubA_card, bajnokA_diffSet_card]; decide,
    by rw [bajnokA_card]; decide⟩

/-! ## 3. Pure Algebraic Sharpness `σ((ZMod 4)^3, 3) = 4 < 5 = ν_4(3)` -/

/-- Any `B_3`-set `A` in `(Fin 3 → ZMod 4)` has distinct `2`-multiples (`2 • x ≠ 2 • y` for
`x ≠ y`), because `2 • x = 2 • y` implies `x + x + x = x + y + y`. -/
private theorem b3_two_smul_inj {A : Finset (Fin 3 → ZMod 4)} (hB3 : IsBhSet 3 A)
    {x y : Fin 3 → ZMod 4} (hx : x ∈ A) (hy : y ∈ A) (h2 : (2 : ZMod 4) • x = (2 : ZMod 4) • y) :
    x = y := by
  have hsum : ({x, x, x} : Multiset (Fin 3 → ZMod 4)).sum =
      ({x, y, y} : Multiset (Fin 3 → ZMod 4)).sum := by
    ext i
    have hi := congr_fun h2 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, Pi.add_apply]
    have hx2 : x i + x i = 2 * x i := (two_mul (x i)).symm
    have hy2 : y i + y i = 2 * y i := (two_mul (y i)).symm
    calc
      x i + (x i + x i) = x i + 2 * x i := by rw [hx2]
      _ = x i + 2 * y i := by rw [hi]
      _ = x i + (y i + y i) := by rw [hy2]
  have heq : ({x, x, x} : Multiset (Fin 3 → ZMod 4)) = {x, y, y} :=
    hB3 {x, x, x} {x, y, y}
      (fun t ht => by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> exact hx)
      (fun t ht => by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl; exact hx; exact hy; exact hy)
      (by simp) (by simp) hsum
  have hmem : y ∈ ({x, x, x} : Multiset (Fin 3 → ZMod 4)) := by rw [heq]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl <;> rfl

/-- Injectivity of `x + y - z` sums (`V_1`-style) for a `B_3`-set: if `x₁ + y₁ - z₁ = x₂ + y₂ - z₂`,
then `{x₁, y₁, z₂} = {x₂, y₂, z₁}` as multisets. -/
private theorem b3_v1_eq_multiset {G : Type*} [AddCommGroup G] {A : Finset G} (hB3 : IsBhSet 3 A)
    {x₁ y₁ z₁ x₂ y₂ z₂ : G}
    (hx₁ : x₁ ∈ A) (hy₁ : y₁ ∈ A) (hz₁ : z₁ ∈ A)
    (hx₂ : x₂ ∈ A) (hy₂ : y₂ ∈ A) (hz₂ : z₂ ∈ A)
    (heq : x₁ + y₁ - z₁ = x₂ + y₂ - z₂) :
    ({x₁, y₁, z₂} : Multiset G) = {x₂, y₂, z₁} := by
  apply hB3 {x₁, y₁, z₂} {x₂, y₂, z₁}
  · intro t ht
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · simp
  · simp
  · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    have h1 : x₁ + y₁ + z₂ = x₂ + y₂ + z₁ := by
      have h := congr_arg (· + z₁ + z₂) heq
      abel_nf at h ⊢
      exact h
    abel_nf at h1 ⊢
    exact h1

/-- Reduction mod `2` from `(Fin 3 → ZMod 4)` to `(Fin 3 → ZMod 2)` via `2 • v` (which lies in the
8-element subgroup `2 • (ZMod 4)^3`). -/
private def twiceMap (v : Fin 3 → ZMod 4) : Fin 3 → ZMod 4 := (2 : ZMod 4) • v

private theorem twiceMap_add (u v : Fin 3 → ZMod 4) :
    twiceMap (u + v) = twiceMap u + twiceMap v := smul_add 2 u v

private theorem twiceMap_sub (u v : Fin 3 → ZMod 4) :
    twiceMap (u - v) = twiceMap u + twiceMap v := by
  ext i
  simp only [twiceMap, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  have h : (2 : ZMod 4) * (-v i) = 2 * v i := by
    have : (- (2 : ZMod 4)) = 2 := by decide
    calc
      (2 : ZMod 4) * (-v i) = (-(2 : ZMod 4)) * v i := by ring
      _ = 2 * v i := by rw [this]
  rw [mul_sub, sub_eq_add_neg, ← mul_neg, h]

private theorem twiceMap_self_add (u : Fin 3 → ZMod 4) :
    twiceMap u + twiceMap u = 0 := by
  ext i
  simp only [twiceMap, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul]
  have : (2 : ZMod 4) + 2 = 0 := by decide
  calc
    2 * u i + 2 * u i = (2 + 2) * u i := by ring
    _ = 0 * u i := by rw [this]
    _ = 0 := zero_mul _

private theorem twiceMap_two_mul (u : Fin 3 → ZMod 4) :
    twiceMap (u + u) = 0 := by
  rw [twiceMap_add, twiceMap_self_add]

/-- Parametrization of `2 • (Fin 3 → ZMod 4)` by `Fin 3 → Fin 2`. -/
private def twiceParam (b : Fin 3 → Fin 2) : Fin 3 → ZMod 4 :=
  fun i => if (b i).1 = 0 then 0 else 2

private theorem twiceParam_inj : Function.Injective twiceParam := by
  intro b1 b2 h
  ext i
  have hi := congr_fun h i
  simp only [twiceParam] at hi
  have h1 : (b1 i).1 < 2 := (b1 i).2
  have h2 : (b2 i).1 < 2 := (b2 i).2
  split_ifs at hi with hb1 hb2 hb2
  · omega
  · exfalso; exact (by decide : (0 : ZMod 4) ≠ 2) hi
  · exfalso; exact (by decide : (2 : ZMod 4) ≠ 0) hi
  · omega

private theorem twiceMap_image_eq :
    Finset.univ.image twiceMap = Finset.univ.image twiceParam := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun i => ⟨(u i).val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
    ext i
    simp only [twiceParam, twiceMap, Pi.smul_apply, smul_eq_mul]
    have h : ∀ x : ZMod 4, (if x.val % 2 = 0 then (0 : ZMod 4) else 2) = 2 * x := by decide
    exact h (u i)
  · rintro ⟨b, rfl⟩
    refine ⟨fun i => if (b i).1 = 0 then 0 else 1, ?_⟩
    ext i
    simp only [twiceParam, twiceMap, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> decide

/-- The 7-element set of nonzero elements of `2 • (Fin 3 → ZMod 4)`. -/
private def twiceNonzero : Finset (Fin 3 → ZMod 4) :=
  (Finset.univ.image twiceMap).erase 0

private theorem twiceNonzero_card : twiceNonzero.card = 7 := by
  have h0 : (0 : Fin 3 → ZMod 4) ∈ Finset.univ.image twiceMap := by
    rw [Finset.mem_image]
    exact ⟨0, Finset.mem_univ _, by simp [twiceMap]⟩
  rw [twiceNonzero, Finset.card_erase_of_mem h0, twiceMap_image_eq,
      Finset.card_image_of_injective _ twiceParam_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  decide

/-- The 8-element coset `a + 2 • (Fin 3 → ZMod 4)` has cardinality `8` and element-sum `0`. -/
private def twiceCoset (a : Fin 3 → ZMod 4) : Finset (Fin 3 → ZMod 4) :=
  Finset.univ.filter (fun u => twiceMap u = twiceMap a)

private theorem twiceCoset_eq_image (a : Fin 3 → ZMod 4) :
    twiceCoset a = Finset.univ.image (fun b : Fin 3 → Fin 2 => a + twiceParam b) := by
  ext u
  simp only [twiceCoset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    have hsub : ∀ i : Fin 3, (u i - a i) = 0 ∨ (u i - a i) = 2 := by
      intro i
      have hi := congr_fun h i
      simp only [twiceMap, Pi.smul_apply, smul_eq_mul] at hi
      have hcheck : ∀ x y : ZMod 4, (2 : ZMod 4) * x = 2 * y → x - y = 0 ∨ x - y = 2 := by decide
      exact hcheck (u i) (a i) hi
    refine ⟨fun i => if u i - a i = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, ?_⟩
    ext i
    simp only [Pi.add_apply, twiceParam]
    rcases hsub i with h0 | h2
    · simp only [h0, ↓reduceIte]
      have : u i = a i := sub_eq_zero.mp h0
      rw [this, add_zero]
    · have hne : u i - a i ≠ 0 := by rw [h2]; decide
      simp only [hne, ↓reduceIte]
      have : u i = a i + 2 := by
        have := congr_arg (· + a i) h2
        simpa [sub_add_cancel, add_comm] using this
      rw [this]; simp
  · rintro ⟨b, rfl⟩
    ext i
    simp only [twiceMap, Pi.smul_apply, Pi.add_apply, smul_eq_mul, twiceParam]
    split_ifs <;> ring_nf
    have h4 : (4 : ZMod 4) = 0 := by decide
    simp [h4]

private theorem twiceCoset_card_and_sum (a : Fin 3 → ZMod 4) :
    (twiceCoset a).card = 8 ∧ ∑ u ∈ twiceCoset a, u = 0 := by
  have hinj : Function.Injective (fun b : Fin 3 → Fin 2 => a + twiceParam b) := by
    intro b1 b2 h
    exact twiceParam_inj (add_left_cancel h)
  rw [twiceCoset_eq_image a]
  constructor
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    decide
  · rw [Finset.sum_image (fun b1 _ b2 _ h => hinj h), Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.zero_apply]
    have h8a : ((2 ^ 3 : ℕ) • a i) = 0 := by
      have : ∀ x : ZMod 4, (8 : ℕ) • x = 0 := by decide
      exact this (a i)
    have hsum_param : (∑ b : Fin 3 → Fin 2, twiceParam b i) = 0 := by
      have hpi : ∀ j : Fin 3, (∑ b : Fin 3 → Fin 2, twiceParam b j) = 0 := by decide
      exact hpi i
    rw [h8a, hsum_param, add_zero]

private theorem five_subset_has_zero_sum_quad {S : Finset (Fin 3 → ZMod 4)}
    (hS : S.card = 5) (hSub : S ⊆ Finset.univ.image twiceMap) :
    ∃ a x y z w : Fin 3 → ZMod 4,
      a ∈ S ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ w ∈ S ∧
      a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ a ≠ w ∧
      x ≠ y ∧ x ≠ z ∧ x ≠ w ∧
      y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      a + x + y + z = 0 := by
  -- Every pair {u, v} ⊂ S has u + v ∈ twiceNonzero (card 7), while |powersetCard 2 S| = C(5,2) = 10 > 7!
  let P2 := S.powersetCard 2
  have hP2_card : P2.card = 10 := by
    rw [Finset.card_powersetCard, hS]
    decide
  have hmaps : ∀ p ∈ P2, p.sum id ∈ twiceNonzero := by
    intro p hp
    rcases Finset.mem_powersetCard.mp hp with ⟨hpS, hpc⟩
    rcases Finset.card_eq_two.mp hpc with ⟨u, v, huv, rfl⟩
    rw [Finset.sum_pair huv]
    have huS : u ∈ S := hpS (by simp)
    have hvS : v ∈ S := hpS (by simp)
    rcases Finset.mem_image.mp (hSub huS) with ⟨u0, _, rfl⟩
    rcases Finset.mem_image.mp (hSub hvS) with ⟨v0, _, rfl⟩
    rw [twiceNonzero, Finset.mem_erase, Finset.mem_image]
    refine ⟨?_, ⟨u0 + v0, Finset.mem_univ _, twiceMap_add u0 v0⟩⟩
    intro h0
    apply huv
    have hadd := congr_arg (· + twiceMap v0) h0
    simp only [id_eq, add_assoc, twiceMap_self_add, add_zero, zero_add] at hadd
    exact hadd
  have hnotinj : ¬ Set.InjOn (fun p : Finset (Fin 3 → ZMod 4) => p.sum id) (P2 : Set _) := by
    intro hinj
    have hle := Finset.card_le_card_of_injOn (fun p : Finset (Fin 3 → ZMod 4) => p.sum id)
      (fun p hp => hmaps p hp) hinj
    rw [hP2_card, twiceNonzero_card] at hle
    omega
  rw [Set.InjOn] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨p₁, hp₁, p₂, hp₂, hsum_eq, hp_ne⟩
  rcases Finset.mem_powersetCard.mp hp₁ with ⟨hp₁S, hp₁c⟩
  rcases Finset.mem_powersetCard.mp hp₂ with ⟨hp₂S, hp₂c⟩
  rcases Finset.card_eq_two.mp hp₁c with ⟨a, x, hax, rfl⟩
  rcases Finset.card_eq_two.mp hp₂c with ⟨y, z, hyz, rfl⟩
  simp only [Finset.sum_pair hax, Finset.sum_pair hyz, id_eq] at hsum_eq
  -- Check p1 and p2 are disjoint!
  have hay : a ≠ y := by
    intro h; subst h
    have hxz : x = z := add_left_cancel hsum_eq
    subst hxz; exact hp_ne rfl
  have haz : a ≠ z := by
    intro h; subst h
    have hxy : x = y := add_left_cancel (hsum_eq.trans (add_comm y a))
    exact hp_ne (by rw [hxy, Finset.pair_comm])
  have hxy : x ≠ y := by
    intro h; subst h
    have haz' : a = z := add_left_cancel (by rw [add_comm a x] at hsum_eq; exact hsum_eq)
    exact hp_ne (by rw [haz', Finset.pair_comm])
  have hxz : x ≠ z := by
    intro h; subst h
    have hay' : a = y := add_right_cancel hsum_eq
    subst hay'; exact hp_ne rfl
  have h4_sub : ({a, x, y, z} : Finset (Fin 3 → ZMod 4)) ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hp₁S (by simp)
    · exact hp₁S (by simp)
    · exact hp₂S (by simp)
    · exact hp₂S (by simp)
  have h4_card : ({a, x, y, z} : Finset (Fin 3 → ZMod 4)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hax, hay, haz]),
        Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_pair hyz]
  have hdiff_ne : (S \ {a, x, y, z}).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h4_sub, hS, h4_card]
    omega
  rcases hdiff_ne with ⟨w, hw⟩
  rcases Finset.mem_sdiff.mp hw with ⟨hwS, hw4⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw4
  have haS : a ∈ S := hp₁S (by simp)
  have hxS : x ∈ S := hp₁S (by simp)
  rcases Finset.mem_image.mp (hSub haS) with ⟨a0, _, ha0⟩
  rcases Finset.mem_image.mp (hSub hxS) with ⟨x0, _, hx0⟩
  have hquad0 : a + x + y + z = 0 := by
    calc
      a + x + y + z = (a + x) + (y + z) := by abel
      _ = (a + x) + (a + x) := by rw [← hsum_eq]
      _ = twiceMap (a0 + x0) + twiceMap (a0 + x0) := by rw [← ha0, ← hx0, twiceMap_add]
      _ = 0 := twiceMap_self_add (a0 + x0)
  exact ⟨a, x, y, z, w, hp₁S (by simp), hp₁S (by simp), hp₂S (by simp), hp₂S (by simp), hwS,
    hax, hay, haz, Ne.symm hw4.1, hxy, hxz, Ne.symm hw4.2.1, hyz, Ne.symm hw4.2.2.1,
    Ne.symm hw4.2.2.2, hquad0⟩

/-- Coset-sum identity for any `B_3`-set of size `≥ 5` containing a mod-`2` affine 2-plane
`{a, x, y, z}` and fifth point `w`: `a - x - y - z + 2 • w = 0`. -/
private theorem b3_zmod4_cube_coset_eq {A : Finset (Fin 3 → ZMod 4)} (hB3 : IsBhSet 3 A)
    {a x y z w : Fin 3 → ZMod 4}
    (ha : a ∈ A) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hw : w ∈ A)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (haw : a ≠ w)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hquad : twiceMap a + twiceMap x + twiceMap y + twiceMap z = 0) :
    a - x - y - z + (2 : ZMod 4) • w = 0 := by
  let v : Fin 8 → (Fin 3 → ZMod 4)
    | ⟨0, _⟩ => a + a - a
    | ⟨1, _⟩ => x + x - a
    | ⟨2, _⟩ => y + y - a
    | ⟨3, _⟩ => z + z - a
    | ⟨4, _⟩ => w + w - a
    | ⟨5, _⟩ => x + y - z
    | ⟨6, _⟩ => x + z - y
    | ⟨7, _⟩ => y + z - x
  -- Map each index to its triple (p, q, r) representing p + q - r
  let tr : Fin 8 → (Fin 3 → ZMod 4) × (Fin 3 → ZMod 4) × (Fin 3 → ZMod 4)
    | ⟨0, _⟩ => (a, a, a)
    | ⟨1, _⟩ => (x, x, a)
    | ⟨2, _⟩ => (y, y, a)
    | ⟨3, _⟩ => (z, z, a)
    | ⟨4, _⟩ => (w, w, a)
    | ⟨5, _⟩ => (x, y, z)
    | ⟨6, _⟩ => (x, z, y)
    | ⟨7, _⟩ => (y, z, x)
  have hv_tr : ∀ i : Fin 8, v i = (tr i).1 + (tr i).2.1 - (tr i).2.2 := by
    intro i; fin_cases i <;> rfl
  have htr_mem : ∀ i : Fin 8, (tr i).1 ∈ A ∧ (tr i).2.1 ∈ A ∧ (tr i).2.2 ∈ A := by
    intro i; fin_cases i <;> exact ⟨by assumption, by assumption, by assumption⟩
  -- Every v i lies in twiceCoset a
  have h2xyz : twiceMap x + twiceMap y + twiceMap z = twiceMap a := by
    have h := congr_arg (· + twiceMap a) hquad
    have h1 : twiceMap a + twiceMap x + twiceMap y + twiceMap z + twiceMap a =
        (twiceMap a + twiceMap a) + (twiceMap x + twiceMap y + twiceMap z) := by abel
    rw [h1, twiceMap_self_add, zero_add, zero_add] at h
    exact h
  have hv_coset : ∀ i : Fin 8, v i ∈ twiceCoset a := by
    intro i
    rw [twiceCoset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    fin_cases i
    · simp only [v, twiceMap_sub, twiceMap_two_mul, zero_add]
    · simp only [v, twiceMap_sub, twiceMap_two_mul, zero_add]
    · simp only [v, twiceMap_sub, twiceMap_two_mul, zero_add]
    · simp only [v, twiceMap_sub, twiceMap_two_mul, zero_add]
    · simp only [v, twiceMap_sub, twiceMap_two_mul, zero_add]
    · simp only [v, twiceMap_sub, twiceMap_add]
      exact h2xyz
    · simp only [v, twiceMap_sub, twiceMap_add]
      calc twiceMap x + twiceMap z + twiceMap y = twiceMap x + twiceMap y + twiceMap z := by abel
        _ = twiceMap a := h2xyz
    · simp only [v, twiceMap_sub, twiceMap_add]
      calc twiceMap y + twiceMap z + twiceMap x = twiceMap x + twiceMap y + twiceMap z := by abel
        _ = twiceMap a := h2xyz
  -- v is injective on Fin 8 by B_3!
  have hv_inj : Function.Injective v := by
    intro i j hij
    by_contra hne
    rw [hv_tr i, hv_tr j] at hij
    have hm := b3_v1_eq_multiset hB3
      (htr_mem i).1 (htr_mem i).2.1 (htr_mem i).2.2
      (htr_mem j).1 (htr_mem j).2.1 (htr_mem j).2.2 hij
    -- Distinct triples on 5 distinct elements {a,x,y,z,w} produce distinct 3-multisets
    have hcount := fun t => congr_arg (Multiset.count t) hm
    fin_cases i <;> fin_cases j <;>
      first
      | exact hne rfl
      | (have hc := hcount a; simp [tr, Multiset.insert_eq_cons, hax, hay, haz, haw, Ne.symm hax, Ne.symm hay, Ne.symm haz, Ne.symm haw] at hc; done)
      | (have hc := hcount x; simp [tr, Multiset.insert_eq_cons, hxy, hxz, hxw, Ne.symm hax, Ne.symm hxy, Ne.symm hxz] at hc; done)
      | (have hc := hcount y; simp [tr, Multiset.insert_eq_cons, hyz, hyw, Ne.symm hay, Ne.symm hxy] at hc; done)
      | (have hc := hcount z; simp [tr, Multiset.insert_eq_cons, hzw, Ne.symm haz] at hc)
  -- Therefore Finset.univ.image v = twiceCoset a (both have card 8)!
  have himg_eq : Finset.univ.image v = twiceCoset a := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact hv_coset i
    · rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin,
          (twiceCoset_card_and_sum a).1]
  have hsum0 : ∑ i : Fin 8, v i = 0 := by
    have hsi := Finset.sum_image (s := (Finset.univ : Finset (Fin 8))) (f := id) (g := v)
      (fun i _ j _ h => hv_inj h)
    simp only [id_eq] at hsi
    rw [← hsi, himg_eq]
    exact (twiceCoset_card_and_sum a).2
  rw [Fin.sum_univ_eight] at hsum0
  ext i
  have hi := congr_fun hsum0 i
  simp only [v, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  have h4 : ∀ t : ZMod 4, (4 : ZMod 4) * t = 0 := fun t => by
    have : (4 : ZMod 4) = 0 := by decide
    rw [this, zero_mul]
  have hstep : (a i - x i - y i - z i + 2 * w i) =
      (a i + a i - a i + (x i + x i - a i) + (y i + y i - a i) + (z i + z i - a i) +
       (w i + w i - a i) + (x i + y i - z i) + (x i + z i - y i) + (y i + z i - x i)) +
      4 * a i - 4 * x i - 4 * y i - 4 * z i := by ring
  rw [hstep, hi, h4, h4, h4, h4]
  ring

/-- **Exact Algebraic Upper Bound `σ((ZMod 4)^3, 3) ≤ 4 < 5 = ν_4(3)` (`b3Set_zmod4_cube_card_le_four`,
pure-kernel algebraic proof, zero brute force)**:
Every `B_3`-set in `(Fin 3 → ZMod 4)` has cardinality at most `4`. -/
theorem b3Set_zmod4_cube_card_le_four {A : Finset (Fin 3 → ZMod 4)} (hB3 : IsBhSet 3 A) :
    A.card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  rcases Finset.exists_subset_card_eq (by omega : 5 ≤ A.card) with ⟨B, hBA, hB5⟩
  have hB_b3 : IsBhSet 3 B := fun X Y hX hY =>
    hB3 X Y (fun x hx => hBA (hX x hx)) (fun y hy => hBA (hY y hy))
  have hinj : Set.InjOn twiceMap (B : Set _) := fun u hu v hv heq =>
    b3_two_smul_inj hB_b3 hu hv heq
  let S := B.image twiceMap
  have hS5 : S.card = 5 := by
    rw [Finset.card_image_of_injOn hinj, hB5]
  have hSsub : S ⊆ Finset.univ.image twiceMap :=
    Finset.image_subset_image (Finset.subset_univ B)
  rcases five_subset_has_zero_sum_quad hS5 hSsub with
    ⟨ta, tx, ty, tz, tw, hta, htx, hty, htz, htw,
     htax, htay, htaz, htaw, htxy, htxz, htxw, htyz, htyw, htzw, hquad⟩
  rcases Finset.mem_image.mp hta with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp htx with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hty with ⟨y, hy, rfl⟩
  rcases Finset.mem_image.mp htz with ⟨z, hz, rfl⟩
  rcases Finset.mem_image.mp htw with ⟨w, hw, rfl⟩
  have hne : ∀ {u v : Fin 3 → ZMod 4}, twiceMap u ≠ twiceMap v → u ≠ v :=
    fun h heq => h (congr_arg twiceMap heq)
  have hquad_sym : twiceMap x + twiceMap a + twiceMap y + twiceMap z = 0 := by
    rw [add_comm (twiceMap x) (twiceMap a)]; exact hquad
  have heq1 := b3_zmod4_cube_coset_eq hB_b3 ha hx hy hz hw
    (hne htax) (hne htay) (hne htaz) (hne htaw)
    (hne htxy) (hne htxz) (hne htxw) (hne htyz) (hne htyw) (hne htzw) hquad
  have heq2 := b3_zmod4_cube_coset_eq hB_b3 hx ha hy hz hw
    (hne htax.symm) (hne htxy) (hne htxz) (hne htxw)
    (hne htay) (hne htaz) (hne htaw) (hne htyz) (hne htyw) (hne htzw) hquad_sym
  have hsub := congr_arg₂ (· - ·) heq1 heq2
  have h2eq : twiceMap a = twiceMap x := by
    ext i
    have hi := congr_fun hsub i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_self,
      Pi.zero_apply] at hi
    simp only [twiceMap, Pi.smul_apply, smul_eq_mul]
    have hdiff : 2 * a i - 2 * x i =
        (a i - x i - y i - z i + 2 * w i) - (x i - a i - y i - z i + 2 * w i) := by ring
    exact sub_eq_zero.mp (hdiff.trans hi)
  exact htax h2eq

/-- Explicit 4-element `B_3`-set in `(Fin 3 → ZMod 4)` proving exact sharpness
`σ((ZMod 4)^3, 3) = 4 < 5 = ν_4(3)`. -/
def zmod4CubeB3Witness : Finset (Fin 3 → ZMod 4) :=
  { fun _ => 0,
    fun i => if i = 0 then 1 else 0,
    fun i => if i = 1 then 1 else 0,
    fun i => if i = 2 then 1 else 0 }

theorem b3Set_zmod4_cube_witness_four :
    IsBhSet 3 zmod4CubeB3Witness ∧ zmod4CubeB3Witness.card = 4 := by
  refine ⟨?_, by decide⟩
  intro X Y hXA hYA hXc hYc hsum
  -- For any multiset M of ≤ 3 elements from {0, e_0, e_1, e_2}, coordinate i of M.sum is
  -- (M.count e_i : ZMod 4), which uniquely determines M.count e_i since M.count e_i ≤ 3 < 4!
  let e0 : Fin 3 → ZMod 4 := fun i => if i = 0 then 1 else 0
  let e1 : Fin 3 → ZMod 4 := fun i => if i = 1 then 1 else 0
  let e2 : Fin 3 → ZMod 4 := fun i => if i = 2 then 1 else 0
  let z0 : Fin 3 → ZMod 4 := fun _ => 0
  have hmem_cases : ∀ v ∈ zmod4CubeB3Witness, v = z0 ∨ v = e0 ∨ v = e1 ∨ v = e2 := by
    intro v hv
    simp only [zmod4CubeB3Witness, Finset.mem_insert, Finset.mem_singleton] at hv
    exact hv
  have hne_pair : z0 ≠ e0 ∧ z0 ≠ e1 ∧ z0 ≠ e2 ∧ e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 := by decide
  have hcoord : ∀ (M : Multiset (Fin 3 → ZMod 4)),
      (∀ v ∈ M, v ∈ zmod4CubeB3Witness) →
      M.sum 0 = (M.count e0 : ZMod 4) ∧
      M.sum 1 = (M.count e1 : ZMod 4) ∧
      M.sum 2 = (M.count e2 : ZMod 4) ∧
      M.card = M.count z0 + M.count e0 + M.count e1 + M.count e2 := by
    intro M
    induction M using Multiset.induction_on with
    | empty => intro _; simp
    | cons v s ih =>
      intro hvs
      have hv := hmem_cases v (hvs v (Multiset.mem_cons_self v s))
      rcases ih (fun u hu => hvs u (Multiset.mem_cons_of_mem hu)) with ⟨h0, h1, h2, hcard⟩
      simp only [Multiset.sum_cons, Pi.add_apply, Multiset.card_cons]
      rcases hv with rfl | rfl | rfl | rfl
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Multiset.count_cons_of_ne hne_pair.1.symm, h0]; simp [z0]
        · rw [Multiset.count_cons_of_ne hne_pair.2.1.symm, h1]; simp [z0]
        · rw [Multiset.count_cons_of_ne hne_pair.2.2.1.symm, h2]; simp [z0]
        · rw [Multiset.count_cons_self, Multiset.count_cons_of_ne hne_pair.1.symm,
              Multiset.count_cons_of_ne hne_pair.2.1.symm,
              Multiset.count_cons_of_ne hne_pair.2.2.1.symm]
          omega
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Multiset.count_cons_self, h0]; simp [e0, add_comm]
        · rw [Multiset.count_cons_of_ne hne_pair.2.2.2.1.symm, h1]; simp [e0]
        · rw [Multiset.count_cons_of_ne hne_pair.2.2.2.2.1.symm, h2]; simp [e0]
        · rw [Multiset.count_cons_of_ne hne_pair.1, Multiset.count_cons_self,
              Multiset.count_cons_of_ne hne_pair.2.2.2.1.symm,
              Multiset.count_cons_of_ne hne_pair.2.2.2.2.1.symm]
          omega
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Multiset.count_cons_of_ne hne_pair.2.2.2.1, h0]; simp [e1]
        · rw [Multiset.count_cons_self, h1]; simp [e1, add_comm]
        · rw [Multiset.count_cons_of_ne hne_pair.2.2.2.2.2.symm, h2]; simp [e1]
        · rw [Multiset.count_cons_of_ne hne_pair.2.1, Multiset.count_cons_of_ne hne_pair.2.2.2.1,
              Multiset.count_cons_self, Multiset.count_cons_of_ne hne_pair.2.2.2.2.2.symm]
          omega
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Multiset.count_cons_of_ne hne_pair.2.2.2.2.1, h0]; simp [e2]
        · rw [Multiset.count_cons_of_ne hne_pair.2.2.2.2.2, h1]; simp [e2]
        · rw [Multiset.count_cons_self, h2]; simp [e2, add_comm]
        · rw [Multiset.count_cons_of_ne hne_pair.2.2.1,
              Multiset.count_cons_of_ne hne_pair.2.2.2.2.1,
              Multiset.count_cons_of_ne hne_pair.2.2.2.2.2, Multiset.count_cons_self]
          omega
  rcases hcoord X hXA with ⟨hX0, hX1, hX2, hXtot⟩
  rcases hcoord Y hYA with ⟨hY0, hY1, hY2, hYtot⟩
  have hce : ∀ {a b : ℕ}, a ≤ 3 → b ≤ 3 → (a : ZMod 4) = (b : ZMod 4) → a = b := by
    intro a b ha hb heq
    have hv := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  have heq0 : X.count e0 = Y.count e0 := hce (by omega) (by omega) (hX0.symm.trans ((congr_fun hsum 0).trans hY0))
  have heq1 : X.count e1 = Y.count e1 := hce (by omega) (by omega) (hX1.symm.trans ((congr_fun hsum 1).trans hY1))
  have heq2 : X.count e2 = Y.count e2 := hce (by omega) (by omega) (hX2.symm.trans ((congr_fun hsum 2).trans hY2))
  have heqz : X.count z0 = Y.count z0 := by omega
  ext v
  by_cases hv : v ∈ zmod4CubeB3Witness
  · rcases hmem_cases v hv with rfl | rfl | rfl | rfl
    · exact heqz
    · exact heq0
    · exact heq1
    · exact heq2
  · rw [Multiset.count_eq_zero.mpr (fun hm => hv (hXA v hm)),
        Multiset.count_eq_zero.mpr (fun hm => hv (hYA v hm))]

/-- **Tightened Lemma P Bound at `(l, |S|) = (4, 3)` (`lemmaX_four_card_le_four_of_card_three`,
pure-kernel Lean proof)**:
In any `LemmaXLocallyFeasible 4 k` configuration `(a, c)`, at most `4` active positions have their
classes supported on any 3-prime subset `S ⊆ primesBelowFinset k` (tightening `ν_4(3) = 5` to `4`!). -/
theorem lemmaX_four_card_le_four_of_card_three {k : ℕ}
    {a : primesBelowFinset k → ℕ} {c : ℕ → primesBelowFinset k → ZMod 4}
    (hX2 : ∀ h : ℕ, 1 ≤ h → h ≤ 3 → ∀ A B : Multiset ℕ,
      (∀ i ∈ A, i ∈ lemmaXActiveSet k a) → (∀ i ∈ B, i ∈ lemmaXActiveSet k a) →
      A.card = h → B.card = h → (A.map c).sum = (B.map c).sum → A = B)
    {S : Finset ℕ} (hS : S ⊆ primesBelowFinset k) (hS3 : S.card = 3) :
    ((lemmaXActiveSet k a).filter
      (fun i => ∀ p : primesBelowFinset k, p.1 ∉ S → c i p = 0)).card ≤ 4 := by
  let F := (lemmaXActiveSet k a).filter
    (fun i => ∀ p : primesBelowFinset k, p.1 ∉ S → c i p = 0)
  have hEquiv : Nonempty (Fin 3 ≃ S) := by
    rw [← Fintype.card_eq]
    simp [hS3]
  rcases hEquiv with ⟨e⟩
  let f : ℕ → (Fin 3 → ZMod 4) := fun i idx => c i ⟨(e idx).1, hS (e idx).2⟩
  have hf_sum_eq : ∀ {M₁ M₂ : Multiset ℕ},
      (∀ i ∈ M₁, i ∈ F) → (∀ i ∈ M₂, i ∈ F) →
      (M₁.map f).sum = (M₂.map f).sum → (M₁.map c).sum = (M₂.map c).sum := by
    intro M₁ M₂ hM₁ hM₂ hfeq
    ext p
    by_cases hpS : p.1 ∈ S
    · let idx := e.symm ⟨p.1, hpS⟩
      have he_eq : (e idx).1 = p.1 := by simp [idx]
      have hp_eq : (⟨(e idx).1, hS (e idx).2⟩ : primesBelowFinset k) = p := Subtype.ext he_eq
      have heval := congr_fun hfeq idx
      have hms : ∀ M : Multiset ℕ, (M.map f).sum idx = (M.map c).sum p := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, f, hp_eq]
      rwa [hms M₁, hms M₂] at heval
    · have hzero : ∀ M : Multiset ℕ, (∀ i ∈ M, i ∈ F) → (M.map c).sum p = 0 := by
        intro M hMF
        induction M using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          have hxF := hMF x (Multiset.mem_cons_self x s)
          have hx0 : c x p = 0 := (Finset.mem_filter.mp hxF).2 p hpS
          simp [Multiset.map_cons, Multiset.sum_cons, hx0,
            ih (fun y hy => hMF y (Multiset.mem_cons_of_mem hy))]
      rw [hzero M₁ hM₁, hzero M₂ hM₂]
  have hf_inj : Set.InjOn f (F : Set ℕ) := by
    intro i hi j hj hij
    have h1 : ({i} : Multiset ℕ) = {j} := hX2 1 le_rfl (by decide) {i} {j}
      (fun t ht => by rw [Multiset.mem_singleton.mp ht]; exact (Finset.mem_filter.mp hi).1)
      (fun t ht => by rw [Multiset.mem_singleton.mp ht]; exact (Finset.mem_filter.mp hj).1)
      (by simp) (by simp)
      (hf_sum_eq (fun t ht => by rwa [Multiset.mem_singleton.mp ht])
        (fun t ht => by rwa [Multiset.mem_singleton.mp ht]) (by simpa using hij))
    exact Multiset.singleton_inj.mp h1
  let A := F.image f
  have hA_card : A.card = F.card := Finset.card_image_of_injOn hf_inj
  rw [← hA_card]
  apply b3Set_zmod4_cube_card_le_four
  intro X Y hXA hYA hXc hYc hsum
  -- Lift multisets X, Y from A = F.image f back to F
  have hlift : ∀ M : Multiset (Fin 3 → ZMod 4), (∀ u ∈ M, u ∈ A) →
      ∃ L : Multiset ℕ, (∀ i ∈ L, i ∈ F) ∧ L.card = M.card ∧ L.map f = M := by
    intro M
    induction M using Multiset.induction_on with
    | empty => intro _; exact ⟨0, by simp, rfl, rfl⟩
    | cons u s ih =>
      intro hus
      rcases Finset.mem_image.mp (hus u (Multiset.mem_cons_self u s)) with ⟨i, hiF, rfl⟩
      rcases ih (fun v hv => hus v (Multiset.mem_cons_of_mem hv)) with ⟨L, hLF, hLc, hLmap⟩
      refine ⟨i ::ₘ L, ?_, by simp [hLc], by simp [hLmap]⟩
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hxL
      · exact hiF
      · exact hLF x hxL
  rcases hlift X hXA with ⟨LX, hLXF, hLXc, rfl⟩
  rcases hlift Y hYA with ⟨LY, hLYF, hLYc, rfl⟩
  have hLeq : LX = LY := hX2 3 (by decide) le_rfl LX LY
    (fun i hi => (Finset.mem_filter.mp (hLXF i hi)).1)
    (fun i hi => (Finset.mem_filter.mp (hLYF i hi)).1)
    (hLXc.trans hXc) (hLYc.trans hYc) (hf_sum_eq hLXF hLYF hsum)
  rw [hLeq]

/-! ## 4. Universal Active-Set Size Obstruction (`|I| ≠ l`) and Immediate Span Corollaries -/

/-- **Universal Active-Set Size Obstruction (`lemmaX_active_card_ne_exp`, pure-kernel Lean proof)**:
For every `l ≥ 3` and `(a, c)` satisfying column-sum vanishing and `(X2)` of
`LemmaXLocallyFeasible l k`, `(lemmaXActiveSet k a).card ≠ l`, because if `I` had size `l`
then picking `x ∈ I` gives `∑_{i ∈ I \ {x}} c i = -c x = (l - 1) • c x`, contradicting `(X2)`
at `h = l - 1`. -/
theorem lemmaX_active_card_ne_exp {l k : ℕ} (hl : 3 ≤ l)
    {a : primesBelowFinset k → ℕ} {c : ℕ → primesBelowFinset k → ZMod l}
    (hcol : ∀ p : primesBelowFinset k, ∑ i ∈ lemmaXActiveSet k a, c i p = 0)
    (hX2 : ∀ h : ℕ, 1 ≤ h → h ≤ l - 1 → ∀ A B : Multiset ℕ,
      (∀ i ∈ A, i ∈ lemmaXActiveSet k a) → (∀ i ∈ B, i ∈ lemmaXActiveSet k a) →
      A.card = h → B.card = h → (A.map c).sum = (B.map c).sum → A = B) :
    (lemmaXActiveSet k a).card ≠ l := by
  intro hcard
  let I := lemmaXActiveSet k a
  have hne : I.Nonempty := Finset.card_pos.mp (by dsimp [I]; omega)
  rcases hne with ⟨x, hxI⟩
  let A : Multiset ℕ := (I.erase x).val
  let B : Multiset ℕ := Multiset.replicate (l - 1) x
  have hAc : A.card = l - 1 := by
    change (I.erase x).card = l - 1
    rw [Finset.card_erase_of_mem hxI, hcard]
  have hBc : B.card = l - 1 := Multiset.card_replicate (l - 1) x
  have hsum_eq : (A.map c).sum = (B.map c).sum := by
    ext p
    have hp0 : ∑ i ∈ I, c i p = 0 := hcol p
    rw [← Finset.add_sum_erase _ _ hxI] at hp0
    have hA_eval : (A.map c).sum p = ∑ i ∈ I.erase x, c i p := by
      change ((I.erase x).val.map c).sum p = _
      have hgen : ∀ s : Finset ℕ, (s.val.map c).sum p = ∑ i ∈ s, c i p := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons y t hyt ih =>
          simp only [Finset.cons_val, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply,
            Finset.sum_cons, ih]
      exact hgen (I.erase x)
    have hB_eval : (B.map c).sum p = ((l - 1 : ℕ) : ZMod l) * c x p := by
      simp only [B, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
      simp [Pi.mul_apply]
    rw [hA_eval, hB_eval]
    have hl_zero : ((l : ℕ) : ZMod l) = 0 := ZMod.natCast_self l
    have hpred : ((l - 1 : ℕ) : ZMod l) + 1 = 0 := by
      have h1 : (l - 1) + 1 = l := by omega
      have h2 : (((l - 1) + 1 : ℕ) : ZMod l) = 0 := by rw [h1]; exact hl_zero
      simpa [Nat.cast_add] using h2
    have hneg : ((l - 1 : ℕ) : ZMod l) * c x p = - c x p := by
      have h1 := congr_arg (· * c x p) hpred
      rw [add_mul, one_mul, zero_mul] at h1
      exact eq_neg_of_add_eq_zero_left h1
    rw [hneg]
    exact eq_neg_of_add_eq_zero_right hp0
  have hAB : A = B := hX2 (l - 1) (by omega) le_rfl A B
    (fun i hi => Finset.mem_of_mem_erase hi)
    (fun i hi => by rw [Multiset.eq_of_mem_replicate hi]; exact hxI)
    hAc hBc hsum_eq
  have hx_in_B : x ∈ B := Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  rw [← hAB] at hx_in_B
  exact (Finset.notMem_erase x I) hx_in_B

/-- **100% Unconditional Pure-Algebraic Exclusion of `(l = 4, k = 6)`**:
Combines `σ((ZMod 4)^3, 3) = 4` (`|I| ≤ 4`), `lemmaX_active_card_ne_exp` (`|I| ≠ 4`), and the
trivial parity bound `|I| ≥ 4` (zero residue search!). -/
theorem lemmaX_infeasible_four_6 : ¬ LemmaXLocallyFeasible 4 6 := by
  rintro ⟨a, c, _, _, hcol, _, hX2, _⟩
  have h3 : (primesBelowFinset 6).card = 3 := by decide
  have hle4 : (lemmaXActiveSet 6 a).card ≤ 4 := by
    have h := lemmaX_four_card_le_four_of_card_three hX2 (Finset.Subset.refl _) h3
    have hfilt : (lemmaXActiveSet 6 a).filter
        (fun i => ∀ p : primesBelowFinset 6, p.1 ∉ primesBelowFinset 6 → c i p = 0) =
        lemmaXActiveSet 6 a := by
      apply Finset.filter_true_of_mem
      intro _ _ p hp
      exact absurd p.2 hp
    rwa [hfilt] at h
  have hne4 : (lemmaXActiveSet 6 a).card ≠ 4 := lemmaX_active_card_ne_exp (by decide) hcol hX2
  -- Show |I| ≥ 4: endpoints 0 and 5 are active, plus all 3 positions congruent to a 2 mod 2!
  have h2mem : 2 ∈ primesBelowFinset 6 := by decide
  let r2 := a ⟨2, h2mem⟩ % 2
  have hge4 : 4 ≤ (lemmaXActiveSet 6 a).card := by
    have hr2 : r2 = 0 ∨ r2 = 1 := by dsimp [r2]; omega
    rcases hr2 with h0 | h1
    · have hsub : ({0, 2, 4, 5} : Finset ℕ) ⊆ lemmaXActiveSet 6 a := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [lemmaXActiveSet, Finset.mem_filter, Finset.mem_range]
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨by decide, Or.inl rfl⟩
        · exact ⟨by decide, Or.inr (Or.inr ⟨⟨2, h2mem⟩, by dsimp [r2] at h0 ⊢; omega⟩)⟩
        · exact ⟨by decide, Or.inr (Or.inr ⟨⟨2, h2mem⟩, by dsimp [r2] at h0 ⊢; omega⟩)⟩
        · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
      exact le_trans (by decide : 4 ≤ ({0, 2, 4, 5} : Finset ℕ).card) (Finset.card_le_card hsub)
    · have hsub : ({0, 1, 3, 5} : Finset ℕ) ⊆ lemmaXActiveSet 6 a := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [lemmaXActiveSet, Finset.mem_filter, Finset.mem_range]
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨by decide, Or.inl rfl⟩
        · exact ⟨by decide, Or.inr (Or.inr ⟨⟨2, h2mem⟩, by dsimp [r2] at h1 ⊢; omega⟩)⟩
        · exact ⟨by decide, Or.inr (Or.inr ⟨⟨2, h2mem⟩, by dsimp [r2] at h1 ⊢; omega⟩)⟩
        · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
      exact le_trans (by decide : 4 ≤ ({0, 1, 3, 5} : Finset ℕ).card) (Finset.card_le_card hsub)
  omega

/-- **100% Unconditional Pure-Algebraic Exclusion of `(l = 3, k = 4)`**:
`primesBelowFinset 4 = {2, 3}` has `nu 3 2 = 3`, while `|I| ≥ 3` and `|I| ≠ 3`. -/
theorem lemmaX_infeasible_three_4 : ¬ LemmaXLocallyFeasible 3 4 := by
  rintro ⟨a, c, _, _, hcol, hX1, hX2, _⟩
  have h2 : (primesBelowFinset 4).card = 2 := by decide
  have hle3 : (lemmaXActiveSet 4 a).card ≤ 3 := by
    have h := hX1 (primesBelowFinset 4) (Finset.Subset.refl _)
    have hfilt : (lemmaXActiveSet 4 a).filter
        (fun i => ∀ p : primesBelowFinset 4, p.1 ∉ primesBelowFinset 4 → c i p = 0) =
        lemmaXActiveSet 4 a := by
      apply Finset.filter_true_of_mem
      intro _ _ p hp
      exact absurd p.2 hp
    rw [hfilt, h2, nu_two (by decide)] at h
    exact h
  have hne3 : (lemmaXActiveSet 4 a).card ≠ 3 := lemmaX_active_card_ne_exp (by decide) hcol hX2
  have h2mem : 2 ∈ primesBelowFinset 4 := by decide
  have hge3 : 3 ≤ (lemmaXActiveSet 4 a).card := by
    rcases (by omega : a ⟨2, h2mem⟩ % 2 = 0 ∨ a ⟨2, h2mem⟩ % 2 = 1) with h0 | h1
    · have hsub : ({0, 2, 3} : Finset ℕ) ⊆ lemmaXActiveSet 4 a := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [lemmaXActiveSet, Finset.mem_filter, Finset.mem_range]
        rcases hi with rfl | rfl | rfl
        · exact ⟨by decide, Or.inl rfl⟩
        · exact ⟨by decide, Or.inr (Or.inr ⟨⟨2, h2mem⟩, by dsimp; omega⟩)⟩
        · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
      exact le_trans (by decide : 3 ≤ ({0, 2, 3} : Finset ℕ).card) (Finset.card_le_card hsub)
    · have hsub : ({0, 1, 3} : Finset ℕ) ⊆ lemmaXActiveSet 4 a := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [lemmaXActiveSet, Finset.mem_filter, Finset.mem_range]
        rcases hi with rfl | rfl | rfl
        · exact ⟨by decide, Or.inl rfl⟩
        · exact ⟨by decide, Or.inr (Or.inr ⟨⟨2, h2mem⟩, by dsimp; omega⟩)⟩
        · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
      exact le_trans (by decide : 3 ≤ ({0, 1, 3} : Finset ℕ).card) (Finset.card_le_card hsub)
  omega

/-- **Universal Packing Bound `nu l 3 ≤ 4` for EVERY Exponent `l ≥ 5`**:
Combines direct kernel check for `5 ≤ l ≤ 10` with the exact `ℕ` lower bound
`∑_{k=1}^m 10 k (k^2 - 1) = (5/2) m (m+1)(m^2 + m - 2) > l^3` for all `l ≥ 11` (`m = (l - 1)/2`). -/
theorem nu_three_le_four_of_five_le {l : ℕ} (hl : 5 ≤ l) : nu l 3 ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ nu l 3 := by omega
  have hle : beta l 5 ≤ l ^ 3 := (le_nu_iff (by omega)).mp h5
  by_cases hl11 : l ≤ 10
  · interval_cases l
    · exact absurd hle (by rw [← fastBeta_eq_beta (by decide) (by decide)]; decide)
    · exact absurd hle (by rw [← fastBeta_eq_beta (by decide) (by decide)]; decide)
    · exact absurd hle (by rw [← fastBeta_eq_beta (by decide) (by decide)]; decide)
    · exact absurd hle (by rw [← fastBeta_eq_beta (by decide) (by decide)]; decide)
    · exact absurd hle (by rw [← fastBeta_eq_beta (by decide) (by decide)]; decide)
    · exact absurd hle (by rw [← fastBeta_eq_beta (by decide) (by decide)]; decide)
  · have hge11 : 11 ≤ l := by omega
    let m := (l - 1) / 2
    have hm5 : 5 ≤ m := by dsimp [m]; omega
    have h2m : 2 * m + 1 ≤ l := by dsimp [m]; omega
    have hl_le : l ≤ 2 * m + 2 := by dsimp [m]; omega
    have hball_lb : (∑ k ∈ Finset.Icc 1 m, signedCount 5 k k) ≤ ballCount l 5 0 := by
      unfold ballCount
      have hsub : (Finset.Icc 1 m).image (fun k => (k, k)) ⊆
          (Finset.range l ×ˢ Finset.range l).filter
            (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = 0 ∧ ab.1 + ab.2 ≤ l - 1) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
        rw [Finset.mem_Icc] at hk
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      calc
        ∑ k ∈ Finset.Icc 1 m, signedCount 5 k k
            = ∑ p ∈ (Finset.Icc 1 m).image (fun k => (k, k)), signedCount 5 p.1 p.2 := by
                rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
        _ ≤ ∑ p ∈ (Finset.range l ×ˢ Finset.range l).filter _, signedCount 5 p.1 p.2 :=
              Finset.sum_le_sum_of_subset hsub
    have hterm_lb : ∀ k : ℕ, 1 ≤ k → 10 * k * (k * k - 1) ≤ signedCount 5 k k := by
      intro k hk1
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · simp
      · unfold signedCount posCompWays weakCompWays
        have hsub23 : ({2, 3} : Finset ℕ) ⊆ Finset.range (5 + 1) := by decide
        have hle_sum := Finset.sum_le_sum_of_subset
          (f := fun i => (Nat.choose 5 i *
            (if k = 0 then if i = 0 then 1 else 0 else if i = 0 then 0 else Nat.choose (k - 1) (i - 1))) *
            (if k = 0 then 1 else if 5 - i = 0 then 0 else Nat.choose (5 - i + k - 1) k)) hsub23
        rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at hle_sum
        refine le_trans ?_ hle_sum
        have hk0 : k ≠ 0 := by omega
        by_cases hk3 : 3 ≤ k
        · simp only [hk0, ↓reduceIte, (by decide : (2 : ℕ) ≠ 0), (by decide : (3 : ℕ) ≠ 0),
            (by decide : Nat.choose 5 2 = 10), (by decide : Nat.choose 5 3 = 10),
            (by decide : 2 - 1 = 1), (by decide : 3 - 1 = 2),
            (by decide : 5 - 2 = 3)]
          have hc1 : Nat.choose (k - 1) 1 = k - 1 := Nat.choose_one_right (k - 1)
          have hsub3 : 3 + k - 1 = k + 2 := by omega
          have hsub2 : 5 - 3 + k - 1 = k + 1 := by omega
          rw [hc1, hsub3, hsub2]
          have hck2 : 2 * Nat.choose (k + 2) k = (k + 2) * (k + 1) := by
            rw [← Nat.choose_symm (by omega : k ≤ k + 2), show k + 2 - k = 2 by omega,
              Nat.choose_two_right]
            exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 2)).two_dvd
          have hck1 : Nat.choose (k + 1) k = k + 1 := by
            rw [← Nat.choose_symm (by omega : k ≤ k + 1), show k + 1 - k = 1 by omega,
              Nat.choose_one_right]
          have hc_km1 : 2 * Nat.choose (k - 1) 2 = (k - 1) * (k - 2) := by
            rw [Nat.choose_two_right]
            exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k - 1)).two_dvd
          rw [hck1]
          have hkk : 1 ≤ k * k := by nlinarith
          have hk2_le : 2 ≤ k := by omega
          zify [hkk, hk1, hk2_le] at hck2 hc_km1 ⊢
          nlinarith
        · have hk_eq2 : k = 2 := by omega
          subst hk_eq2
          decide
    have hsum_formula : ∀ n : ℕ, 2 * ∑ k ∈ Finset.Icc 1 n, 10 * k * (k * k - 1) =
        5 * n * (n + 1) * (n * n + n - 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), mul_add, ih]
        cases n with
        | zero => decide
        | succ n' =>
          have h1 : 1 ≤ (n' + 1 + 1) * (n' + 1 + 1) := by nlinarith
          have h2 : 2 ≤ (n' + 1) * (n' + 1) + (n' + 1) := by nlinarith
          have h3 : 2 ≤ (n' + 1 + 1) * (n' + 1 + 1) + (n' + 1 + 1) := by nlinarith
          zify [h1, h2, h3]
          ring
    have hsum_le : ∑ k ∈ Finset.Icc 1 m, 10 * k * (k * k - 1) ≤ ballCount l 5 0 :=
      le_trans (Finset.sum_le_sum (fun k hk => hterm_lb k (Finset.mem_Icc.mp hk).1)) hball_lb
    have hball_le_beta : ballCount l 5 0 ≤ beta l 5 := le_max_left _ _
    have hfinal : 5 * m * (m + 1) * (m * m + m - 2) ≤ 2 * l ^ 3 := by
      rw [← hsum_formula m]
      omega
    have hge2 : 2 ≤ m * m + m := by nlinarith
    have hcontra : 2 * (2 * m + 2) ^ 3 < 5 * m * (m + 1) * (m * m + m - 2) := by
      zify [hge2]
      have hm_z : (5 : ℤ) ≤ m := by exact_mod_cast hm5
      nlinarith [sq_nonneg ((m : ℤ) - 5), mul_nonneg (by linarith : (0 : ℤ) ≤ m - 5) (sq_nonneg (m : ℤ))]
    have hl_cub : l ^ 3 ≤ (2 * m + 2) ^ 3 := Nat.pow_le_pow_left hl_le 3
    omega

/-- **100% Unconditional Exclusion of Span `k = 7` for EVERY Exponent `l ≥ 4`
(`lemmaX_infeasible_ge_four_7`)**:
Covers `l = 4` AND every `l ≥ 5` (including all primes `q ≥ 5`, even `q > 109`!) in one stroke! -/
theorem lemmaX_infeasible_ge_four_7 {l : ℕ} (hl : 4 ≤ l) : ¬ LemmaXLocallyFeasible l 7 := by
  rintro ⟨a, c, _, _, _, hX1, hX2, _⟩
  have h3 : (primesBelowFinset 7).card = 3 := by decide
  have hle4 : (lemmaXActiveSet 7 a).card ≤ 4 := by
    rcases eq_or_lt_of_le hl with rfl | hl5
    · have h := lemmaX_four_card_le_four_of_card_three hX2 (Finset.Subset.refl _) h3
      have hfilt : (lemmaXActiveSet 7 a).filter
          (fun i => ∀ p : primesBelowFinset 7, p.1 ∉ primesBelowFinset 7 → c i p = 0) =
          lemmaXActiveSet 7 a := by
        apply Finset.filter_true_of_mem
        intro _ _ p hp
        exact absurd p.2 hp
      rwa [hfilt] at h
    · have h := hX1 (primesBelowFinset 7) (Finset.Subset.refl _)
      have hfilt : (lemmaXActiveSet 7 a).filter
          (fun i => ∀ p : primesBelowFinset 7, p.1 ∉ primesBelowFinset 7 → c i p = 0) =
          lemmaXActiveSet 7 a := by
        apply Finset.filter_true_of_mem
        intro _ _ p hp
        exact absurd p.2 hp
      rw [hfilt, h3] at h
      exact le_trans h (nu_three_le_four_of_five_le hl5)
  -- At k = 7, endpoints 0 and 6 plus multiples of 2 and 3 give at least 5 active positions!
  have h2mem : 2 ∈ primesBelowFinset 7 := by decide
  have h3mem : 3 ∈ primesBelowFinset 7 := by decide
  let r2 := a ⟨2, h2mem⟩ % 2
  let r3 := a ⟨3, h3mem⟩ % 3
  have hr2 : r2 < 2 := Nat.mod_lt _ (by decide)
  have hr3 : r3 < 3 := Nat.mod_lt _ (by decide)
  have hge5 : 5 ≤ (lemmaXActiveSet 7 a).card := by
    have hsub : (Finset.range 7).filter (fun i => i = 0 ∨ i = 6 ∨ i % 2 = r2 ∨ i % 3 = r3) ⊆
        lemmaXActiveSet 7 a := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hc⟩
      rw [lemmaXActiveSet, Finset.mem_filter]
      refine ⟨hir, ?_⟩
      rcases hc with rfl | rfl | h2 | h3
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨⟨2, h2mem⟩, h2⟩)
      · exact Or.inr (Or.inr ⟨⟨3, h3mem⟩, h3⟩)
    have hcard5 : ∀ u < 2, ∀ v < 3,
        5 ≤ ((Finset.range 7).filter (fun i => i = 0 ∨ i = 6 ∨ i % 2 = u ∨ i % 3 = v)).card := by
      decide
    exact le_trans (hcard5 r2 hr2 r3 hr3) (Finset.card_le_card hsub)
  omega

end ConsecutiveComposites
