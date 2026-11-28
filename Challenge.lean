module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Palomar Challenge: Products of Consecutive Composite Integers as Perfect l-th Powers (l >= 3)

Self-contained definitions of composite integers, the product `compositeProd a b` of all
composite integers in `[a, b]`, composite blocks (`a < b`, both endpoints composite), perfect
`l`-th powers, interior-rough-deleted windows, prime-exponent classes `classMod`, signed
combination balls `ballCount` / `beta` / `nu`, and `B_h`-sets, together with the 12 compared
statements from the companion paper (its 11 Lean-formalized claims plus the explicit 4-element
sharpness witness `{0, e_0, e_1, e_2}` for Theorem 9).

Scope, stated plainly:

* `theorem5_unique_composite_power_from_phase45` and `theorem5_interval_endpoints_from_phase45`
  (companion paper Theorem 3 and Corollary 4: unique block `[4, 9]` for every `l ≥ 3` and its
  interval form) take the structure `Phase45BaseHyp` as an explicit hypothesis. Its five fields
  `(H1)`–`(H5)` are NOT proved in Lean: they are the upstream analytic, cubic, and Diophantine
  reductions proved in writing in the companion paper (Proposition 7) from cited literature bounds
  and external computations. One field (`phase5_thm1_cubes`) is the complete cube case `l = 3`
  itself.
* All other 10 compared statements carry no external hypothesis.
* This file contains the 12 expected Palomar challenge statement `sorry` placeholders; the
  proof-bearing files (`Solution.lean` and `ConsecutiveComposites/*.lean`) contain zero `sorry`.
* The square case `l = 2` is not claimed (`witness_14_21_square` exhibits `5040 ^ 2`).
-/

@[expose] public section

namespace ConsecutiveCompositesChallenge

/-- A natural number `n` is composite if `4 ≤ n` and `n` is not prime. -/
def IsComposite (n : ℕ) : Prop :=
  4 ≤ n ∧ ¬ Nat.Prime n

instance instDecidablePredIsComposite : DecidablePred IsComposite :=
  fun n => inferInstanceAs (Decidable (4 ≤ n ∧ ¬ Nat.Prime n))

/-- The `Finset` of composite integers in the closed interval `[a, b]`. -/
def compositesFinset (a b : ℕ) : Finset ℕ :=
  (Finset.Icc a b).filter IsComposite

/-- The product of all composite integers in `[a, b]`. -/
def compositeProd (a b : ℕ) : ℕ :=
  ∏ n ∈ (Finset.Icc a b).filter IsComposite, n

/-- A composite block `[a, b]`: both endpoints are composite and `a < b`. -/
def IsCompositeBlock (a b : ℕ) : Prop :=
  IsComposite a ∧ IsComposite b ∧ a < b

/-- `N` is a perfect `l`-th power if `m ^ l = N` for some `m : ℕ`. -/
def IsPerfectPower (l N : ℕ) : Prop :=
  ∃ m : ℕ, m ^ l = N

/-- A window `[m, m + k - 1]` with a deleted interior subset `T ⊆ [m + 1, m + k - 2]`, no element
of which has a prime factor `< k`, whose remaining members multiply to a perfect `l`-th power. -/
def IsRoughDeletedPowerWindow (l m k : ℕ) (T : Finset ℕ) : Prop :=
  T ⊆ Finset.Icc (m + 1) (m + k - 2) ∧
  (∀ t ∈ T, ∀ p, Nat.Prime p → p < k → ¬ (p ∣ t)) ∧
  IsPerfectPower l (∏ x ∈ Finset.Icc m (m + k - 1) \ T, x)

/-- Sorted `List` of all primes strictly below `k`. -/
def primesBelow (k : ℕ) : List ℕ :=
  (List.range k).filter (fun p => decide (Nat.Prime p))

/-- Prime-exponent class map `c(n) ∈ (ZMod l)^j` on a given list `primes` of `j` primes. -/
def classMod (l : ℕ) (primes : List ℕ) (n : ℕ) : Fin primes.length → ZMod l :=
  fun i => (n.factorization (primes.get i) : ZMod l)

/-- Number of compositions of `a` into `i` positive integer parts. -/
def posCompWays (a i : ℕ) : ℕ :=
  if a = 0 then (if i = 0 then 1 else 0)
  else if i = 0 then 0
  else Nat.choose (a - 1) (i - 1)

/-- Number of weak compositions of `b` into `m` non-negative integer parts. -/
def weakCompWays (m b : ℕ) : ℕ :=
  if b = 0 then 1
  else if m = 0 then 0
  else Nat.choose (m + b - 1) b

/-- Number of length-`N` integer vectors whose positive entries sum to `a` and whose negative
entries sum to `-b`. -/
def signedCount (N a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (N + 1),
    Nat.choose N i * posCompWays a i * weakCompWays (N - i) b

/-- Closed-form signed-combination ball size `|V_s(N)|`. -/
def ballCount (l N : ℕ) (s : ℤ) : ℕ :=
  ∑ ab ∈ (Finset.range l ×ˢ Finset.range l).filter
      (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = s ∧ ab.1 + ab.2 ≤ l - 1),
    signedCount N ab.1 ab.2

/-- Larger of the two signed-combination ball sizes `β_l(N) = max(|V_0(N)|, |V_1(N)|)`. -/
def beta (l N : ℕ) : ℕ :=
  max (ballCount l N 0) (ballCount l N 1)

/-- Bounded search computing `ν_l(j) = max {N : β_l(N) ≤ l ^ j}` for `l ≥ 2`. -/
def nuAux (l cap cur : ℕ) : ℕ → ℕ
  | 0 => cur
  | fuel + 1 =>
    if beta l (cur + 1) ≤ cap then nuAux l cap (cur + 1) fuel else cur

/-- Exact signed-combination packing bound `ν_l(j)`. -/
def nu (l j : ℕ) : ℕ :=
  nuAux l (l ^ j) 0 (l ^ j)

/-- The five upstream reductions `(H1)`–`(H5)` that the main classification takes as a hypothesis.
None of these fields is proved in Lean; the companion paper proves them in writing (Proposition 7)
from cited analytic and Diophantine results and external computations. -/
structure Phase45BaseHyp : Prop where
  /-- Hypothesis `(H1)`: lower bound `a > k ^ l` (with `k = b - a + 1`) for every `l`-th power
  composite block other than `[4, 9]`, `l ≥ 3`. -/
  phase4_lower_bound_R :
    ∀ a b l : ℕ, 3 ≤ l → IsCompositeBlock a b → ¬ (a = 4 ∧ b = 9) →
      IsPerfectPower l (compositeProd a b) → (b - a + 1) ^ l < a
  /-- Hypothesis `(H2)`: the complete cube case, `[4, 9]` is the only composite block whose
  product is a cube. -/
  phase5_thm1_cubes :
    ∀ a b : ℕ, IsCompositeBlock a b → IsPerfectPower 3 (compositeProd a b) → a = 4 ∧ b = 9
  /-- Hypothesis `(H3)`: fourth-power composite blocks have span `k ≤ 2184`. -/
  phase5_thm2_span_four :
    ∀ a b : ℕ, IsCompositeBlock a b → IsPerfectPower 4 (compositeProd a b) → b - a + 1 ≤ 2184
  /-- Hypothesis `(H4)`: for a prime `q ≥ 5`, `q`-th power composite blocks have span
  `9 ≤ k ≤ 318` and `q ≤ 109`. -/
  phase5_thm2_3_primes :
    ∀ a b q : ℕ, Nat.Prime q → 5 ≤ q → IsCompositeBlock a b →
      IsPerfectPower q (compositeProd a b) →
      9 ≤ b - a + 1 ∧ b - a + 1 ≤ 318 ∧ q ≤ 109
  /-- Hypothesis `(H5)`: no composite block of span `4` has a fourth-power product. -/
  span4_no_fourth_power :
    ∀ a : ℕ, IsCompositeBlock a (a + 3) → ¬ IsPerfectPower 4 (compositeProd a (a + 3))

/-- A finite subset `A` of an additive commutative monoid is a `B_h`-set if every size-`h`
multiset of elements of `A` has a distinct sum. -/
def IsBhSet {G : Type*} [AddCommMonoid G] (h : ℕ) (A : Finset G) : Prop :=
  ∀ X Y : Multiset G,
    (∀ x ∈ X, x ∈ A) → (∀ y ∈ Y, y ∈ A) →
    X.card = h → Y.card = h → X.sum = Y.sum → X = Y

/-- Explicit 4-element `B_3`-set `{0, e_0, e_1, e_2}` in `(Fin 3 → ZMod 4)`. -/
def zmod4CubeB3Witness : Finset (Fin 3 → ZMod 4) :=
  { fun _ => 0,
    fun i => if i = 0 then 1 else 0,
    fun i => if i = 1 then 1 else 0,
    fun i => if i = 2 then 1 else 0 }

/-- Difference set `A - A`. -/
def diffSet {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  (A ×ˢ A).image (fun p => p.1 - p.2)

/-- Signed sumset `2A - A`. -/
def twoASubA {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  ((A ×ˢ A) ×ˢ A).image (fun p => p.1.1 + p.1.2 - p.2)

/-- Companion paper Theorem 3 (machine-checked reduction, conditional on `Phase45BaseHyp`): for
every `l ≥ 3` and every composite block `[a, b]`, the product of the composite integers in `[a, b]`
is a perfect `l`-th power if and only if `a = 4`, `b = 9` and `l = 3`. -/
theorem theorem5_unique_composite_power_from_phase45
    (h45 : Phase45BaseHyp)
    {a b l : ℕ} (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) :
    IsPerfectPower l (compositeProd a b) ↔ a = 4 ∧ b = 9 ∧ l = 3 := by
  sorry

/-- Companion paper Corollary 4 (interval form, conditional on `Phase45BaseHyp`): for `2 ≤ u ≤ v`
with at least two composite integers in `[u, v]`, the composite product is a perfect `l`-th power
with `l ≥ 3` if and only if `u ∈ {2, 3, 4}`, `v = 9` and `l = 3`. -/
theorem theorem5_interval_endpoints_from_phase45
    (h45 : Phase45BaseHyp)
    {u v l : ℕ} (hu2 : 2 ≤ u) (huv : u ≤ v) (hcard : 2 ≤ (compositesFinset u v).card) :
    IsPerfectPower l (compositeProd u v) ∧ 3 ≤ l ↔
      (u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 9 ∧ l = 3 := by
  sorry

/-- Companion paper Proposition 12 (hypothesis-free small range): for composite blocks `[a, b]` with
`b ≤ 500` and every `l ≥ 3`, the composite product is a perfect `l`-th power if and only if
`a = 4`, `b = 9`, `l = 3`. -/
theorem unique_composite_power_le_500 {a b l : ℕ}
    (hb : b ≤ 500) (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) :
    IsPerfectPower l (compositeProd a b) ↔ a = 4 ∧ b = 9 ∧ l = 3 := by
  sorry

/-- Companion paper Theorem 5 (hypothesis-free finite box, rough-deleted form): for `q = 4` with
`5 ≤ k ≤ 2184`, or a prime `5 ≤ q ≤ 109` with `5 ≤ k ≤ 318`, every `m > k ^ q` and every interior
`< k`-rough subset `T`, the window `[m, m + k - 1]` with `T` deleted does not multiply to a
perfect `q`-th power. -/
theorem theoremG_unconditional {q m k : ℕ} {T : Finset ℕ}
    (hqk : (q = 4 ∧ 5 ≤ k ∧ k ≤ 2184) ∨ (Nat.Prime q ∧ 5 ≤ q ∧ q ≤ 109 ∧ 5 ≤ k ∧ k ≤ 318))
    (hm : k ^ q < m) :
    ¬ IsRoughDeletedPowerWindow q m k T := by
  sorry

/-- Companion paper Corollary 6 (hypothesis-free finite box, composite-block form): on the same
`(q, k)` box, no composite block `[a, b]` of span `k = b - a + 1` with `k ^ q < a` has a perfect
`q`-th power product. -/
theorem theorem4_unconditional {q a b k : ℕ}
    (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1)
    (hqk : (q = 4 ∧ 5 ≤ k ∧ k ≤ 2184) ∨ (Nat.Prime q ∧ 5 ≤ q ∧ q ≤ 109 ∧ 5 ≤ k ∧ k ≤ 318))
    (hm : k ^ q < a) :
    ¬ IsPerfectPower q (compositeProd a b) := by
  sorry

/-- Companion paper Theorem 8 (signed-combination packing bound): for `l ≥ 3`, `k ≥ 2`, `m > k ^ l`,
a rough window subset `M`, and a subset `F ⊆ M` whose prime-exponent classes modulo `l` are
supported on `S`, we have `|F| ≤ nu l |S|`. -/
theorem lemmaP_packing_bound {l k m : ℕ} {M S F : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p)
    (hFM : F ⊆ M)
    (hvanish : ∀ x ∈ F, ∀ p, Nat.Prime p → p < k → p ∉ S → l ∣ x.factorization p) :
    F.card ≤ nu l S.card := by
  sorry

/-- Companion paper Lemma 14 (distinct class sums): for `l ≥ 3`, `k ≥ 2`, `m > k ^ l`,
`1 ≤ h ≤ l - 1`, and a rough window subset `M`, any two size-`h` multisets from `M` with equal
class sums modulo `l` are equal. -/
theorem lemmaS_distinct_class_sums {l k m h : ℕ} {M : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p)
    (_hh1 : 1 ≤ h) (hhl : h ≤ l - 1)
    {A B : Multiset ℕ}
    (hAM : ∀ x ∈ A, x ∈ M) (hBM : ∀ x ∈ B, x ∈ M)
    (hAcard : A.card = h) (hBcard : B.card = h)
    (hsum : (A.map (classMod l (primesBelow k))).sum = (B.map (classMod l (primesBelow k))).sum) :
    A = B := by
  sorry

/-- Companion paper Theorem 9 (exact upper bound for `B_3`-sets in `(ZMod 4)^3`): every `B_3`-set
`A ⊆ (Fin 3 → ZMod 4)` has cardinality at most `4` (one less than `nu 4 3 = 5`). -/
theorem b3Set_zmod4_cube_card_le_four {A : Finset (Fin 3 → ZMod 4)} (hB3 : IsBhSet 3 A) :
    A.card ≤ 4 := by
  sorry

/-- Sharpness witness for companion paper Theorem 9: `{0, e_0, e_1, e_2}` is a `B_3`-set of
cardinality `4` in `(Fin 3 → ZMod 4)`. -/
theorem b3Set_zmod4_cube_witness_four :
    IsBhSet 3 zmod4CubeB3Witness ∧ zmod4CubeB3Witness.card = 4 := by
  sorry

/-- Companion paper Lemma 11 (cube witness): `[4, 9]` is a composite block with product `12 ^ 3`,
and that product is not a perfect `l`-th power for any `l ≥ 4`. -/
theorem witness_4_9_cube :
    IsCompositeBlock 4 9 ∧
    compositeProd 4 9 = 12 ^ 3 ∧
    ∀ l ≥ 4, ¬ IsPerfectPower l (compositeProd 4 9) := by
  sorry

/-- Companion paper Lemma 13 (square companion, outside the `l ≥ 3` theorem): `[14, 21]` is a
composite block with product `5040 ^ 2`, and that product is not a perfect `l`-th power for any
`l ≥ 3`. -/
theorem witness_14_21_square :
    IsCompositeBlock 14 21 ∧
    compositeProd 14 21 = 5040 ^ 2 ∧
    ∀ l ≥ 3, ¬ IsPerfectPower l (compositeProd 14 21) := by
  sorry

/-- Companion paper Proposition 10 (counterexample to Bajnok (2017), Theorem C.8, as printed in
`arXiv:1705.07444v2`, Aug 2017; cited sections Chapter C pp. 149-172, Chapter G Section G.1 p. 337,
and proofs pp. 385-396 and 440 read in full plus full-text search across all 488 pp. of v2;
unrelated chapters and the 2018 CRC Press print edition have not been checked): some `A ⊆ ZMod 13`
is a `B_3`-set with `|2A - A| + |A - A| > 13` and `|A| ^ 3 > 2 * 13 - 2`. -/
theorem bajnok_thm_C8_refuted :
    ∃ A : Finset (ZMod 13),
      IsBhSet 3 A ∧
      13 < (twoASubA A).card + (diffSet A).card ∧
      2 * 13 - 2 < A.card ^ 3 := by
  sorry

end ConsecutiveCompositesChallenge
