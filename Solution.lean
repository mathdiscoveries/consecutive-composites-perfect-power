module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
public import ConsecutiveComposites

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

/-! ## Bridges to the `ConsecutiveComposites` library (all definitional). -/

private theorem compositeProd_eq (a b : ℕ) :
    compositeProd a b = ConsecutiveComposites.compositeProd a b := rfl

private theorem compositesFinset_eq (a b : ℕ) :
    compositesFinset a b = ConsecutiveComposites.compositesFinset a b := rfl

private theorem isCompositeBlock_iff (a b : ℕ) :
    IsCompositeBlock a b ↔ ConsecutiveComposites.IsCompositeBlock a b := Iff.rfl

private theorem isPerfectPower_iff (l N : ℕ) :
    IsPerfectPower l N ↔ ConsecutiveComposites.IsPerfectPower l N := Iff.rfl

private theorem isRoughDeletedPowerWindow_iff (l m k : ℕ) (T : Finset ℕ) :
    IsRoughDeletedPowerWindow l m k T ↔
      ConsecutiveComposites.IsRoughDeletedPowerWindow l m k T := Iff.rfl

private theorem nuAux_eq (l cap cur fuel : ℕ) :
    nuAux l cap cur fuel = ConsecutiveComposites.nuAux l cap cur fuel := by
  induction fuel generalizing cur with
  | zero => rfl
  | succ f ih =>
    unfold nuAux ConsecutiveComposites.nuAux
    change (if beta l (cur + 1) ≤ cap then nuAux l cap (cur + 1) f else cur) =
      (if beta l (cur + 1) ≤ cap then ConsecutiveComposites.nuAux l cap (cur + 1) f else cur)
    split_ifs with h
    · exact ih (cur + 1)
    · rfl

private theorem nu_eq (l j : ℕ) : nu l j = ConsecutiveComposites.nu l j :=
  nuAux_eq l (l ^ j) 0 (l ^ j)

/-- The Challenge hypothesis bundle is field-for-field the library's `Phase45BaseHyp`. -/
private theorem toPhase45 (h : Phase45BaseHyp) : ConsecutiveComposites.Phase45BaseHyp where
  phase4_lower_bound_R := h.phase4_lower_bound_R
  phase5_thm1_cubes := h.phase5_thm1_cubes
  phase5_thm2_span_four := h.phase5_thm2_span_four
  phase5_thm2_3_primes := h.phase5_thm2_3_primes
  span4_no_fourth_power := h.span4_no_fourth_power

/-- Main classification, conditional on `Phase45BaseHyp`: for every `l ≥ 3` and every composite
block `[a, b]`, the product of the composite integers in `[a, b]` is a perfect `l`-th power if
and only if `a = 4`, `b = 9` and `l = 3`. -/
theorem theorem5_unique_composite_power_from_phase45
    (h45 : Phase45BaseHyp)
    {a b l : ℕ} (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) :
    IsPerfectPower l (compositeProd a b) ↔ a = 4 ∧ b = 9 ∧ l = 3 :=
  ConsecutiveComposites.theorem5_unique_composite_power_from_phase45 (toPhase45 h45) hl hblk

/-- Interval form, conditional on `Phase45BaseHyp`: for `2 ≤ u ≤ v` with at least two composite
integers in `[u, v]`, the composite product is a perfect `l`-th power with `l ≥ 3` if and only if
`u ∈ {2, 3, 4}`, `v = 9` and `l = 3`. -/
theorem theorem5_interval_endpoints_from_phase45
    (h45 : Phase45BaseHyp)
    {u v l : ℕ} (hu2 : 2 ≤ u) (huv : u ≤ v) (hcard : 2 ≤ (compositesFinset u v).card) :
    IsPerfectPower l (compositeProd u v) ∧ 3 ≤ l ↔
      (u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 9 ∧ l = 3 :=
  ConsecutiveComposites.theorem5_interval_endpoints_from_phase45 (toPhase45 h45) hu2 huv hcard

/-- Hypothesis-free small range: for composite blocks `[a, b]` with `b ≤ 500` and every `l ≥ 3`,
the composite product is a perfect `l`-th power if and only if `a = 4`, `b = 9`, `l = 3`. -/
theorem unique_composite_power_le_500 {a b l : ℕ}
    (hb : b ≤ 500) (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) :
    IsPerfectPower l (compositeProd a b) ↔ a = 4 ∧ b = 9 ∧ l = 3 :=
  ConsecutiveComposites.unique_composite_power_le_500 hb hl hblk

/-- Hypothesis-free finite box, rough-deleted form: for `q = 4` with `5 ≤ k ≤ 2184`, or a prime
`5 ≤ q ≤ 109` with `5 ≤ k ≤ 318`, every `m > k ^ q` and every interior `< k`-rough subset `T`,
the window `[m, m + k - 1]` with `T` deleted does not multiply to a perfect `q`-th power. -/
theorem theoremG_unconditional {q m k : ℕ} {T : Finset ℕ}
    (hqk : (q = 4 ∧ 5 ≤ k ∧ k ≤ 2184) ∨ (Nat.Prime q ∧ 5 ≤ q ∧ q ≤ 109 ∧ 5 ≤ k ∧ k ≤ 318))
    (hm : k ^ q < m) :
    ¬ IsRoughDeletedPowerWindow q m k T :=
  ConsecutiveComposites.theoremG_unconditional hqk hm

/-- Hypothesis-free finite box, composite-block form: on the same `(q, k)` box, no composite block
`[a, b]` of span `k = b - a + 1` with `k ^ q < a` has a perfect `q`-th power product. -/
theorem theorem4_unconditional {q a b k : ℕ}
    (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1)
    (hqk : (q = 4 ∧ 5 ≤ k ∧ k ≤ 2184) ∨ (Nat.Prime q ∧ 5 ≤ q ∧ q ≤ 109 ∧ 5 ≤ k ∧ k ≤ 318))
    (hm : k ^ q < a) :
    ¬ IsPerfectPower q (compositeProd a b) :=
  ConsecutiveComposites.theorem4_unconditional hblk hk_eq hqk hm

/-- Signed-combination packing bound: for `l ≥ 3`, `k ≥ 2`, `m > k ^ l`, a rough window subset `M`,
and a subset `F ⊆ M` whose prime-exponent classes modulo `l` are supported on `S`, we have
`|F| ≤ nu l |S|`. -/
theorem lemmaP_packing_bound {l k m : ℕ} {M S F : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p)
    (hFM : F ⊆ M)
    (hvanish : ∀ x ∈ F, ∀ p, Nat.Prime p → p < k → p ∉ S → l ∣ x.factorization p) :
    F.card ≤ nu l S.card := by
  rw [nu_eq]
  exact ConsecutiveComposites.lemmaP_packing_bound hl hk hm hM hrough hFM hvanish

/-- Distinct class sums: for `l ≥ 3`, `k ≥ 2`, `m > k ^ l`, `1 ≤ h ≤ l - 1`, and a rough window
subset `M`, any two size-`h` multisets from `M` with equal class sums modulo `l` are equal. -/
theorem lemmaS_distinct_class_sums {l k m h : ℕ} {M : Finset ℕ}
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hm : k ^ l < m)
    (hM : ∀ x ∈ M, m ≤ x ∧ x ≤ m + k - 1)
    (hrough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p)
    (_hh1 : 1 ≤ h) (hhl : h ≤ l - 1)
    {A B : Multiset ℕ}
    (hAM : ∀ x ∈ A, x ∈ M) (hBM : ∀ x ∈ B, x ∈ M)
    (hAcard : A.card = h) (hBcard : B.card = h)
    (hsum : (A.map (classMod l (primesBelow k))).sum = (B.map (classMod l (primesBelow k))).sum) :
    A = B :=
  ConsecutiveComposites.lemmaS_distinct_class_sums hl hk hm hM hrough _hh1 hhl hAM hBM hAcard hBcard hsum

/-- Exact upper bound for `B_3`-sets in `(ZMod 4)^3`: every `B_3`-set `A ⊆ (Fin 3 → ZMod 4)` has
cardinality at most `4` (one less than `nu 4 3 = 5`). -/
theorem b3Set_zmod4_cube_card_le_four {A : Finset (Fin 3 → ZMod 4)} (hB3 : IsBhSet 3 A) :
    A.card ≤ 4 :=
  ConsecutiveComposites.b3Set_zmod4_cube_card_le_four hB3

/-- Sharpness witness for `b3Set_zmod4_cube_card_le_four`: `{0, e_0, e_1, e_2}` is a `B_3`-set
of cardinality `4` in `(Fin 3 → ZMod 4)`. -/
theorem b3Set_zmod4_cube_witness_four :
    IsBhSet 3 zmod4CubeB3Witness ∧ zmod4CubeB3Witness.card = 4 :=
  ConsecutiveComposites.b3Set_zmod4_cube_witness_four

/-- Hypothesis-free span 2: no composite block `[a, a + 1]` has a perfect `l`-th power product for
any `l ≥ 2`. -/
theorem no_composite_power_span_2 {a l : ℕ} (hl : 2 ≤ l) (hblk : IsCompositeBlock a (a + 1)) :
    ¬ IsPerfectPower l (compositeProd a (a + 1)) :=
  ConsecutiveComposites.no_composite_power_span_2 hl hblk

/-- Hypothesis-free span 3: no composite block `[a, a + 2]` has a perfect `l`-th power product for
any even `l ≥ 2`. -/
theorem no_composite_even_power_span_3 {a l : ℕ}
    (_hl : 2 ≤ l) (heven : 2 ∣ l) (hblk : IsCompositeBlock a (a + 2)) :
    ¬ IsPerfectPower l (compositeProd a (a + 2)) :=
  ConsecutiveComposites.no_composite_even_power_span_3 _hl heven hblk

/-- Witness: `[4, 9]` is a composite block with product `12 ^ 3`, and that product is not a
perfect `l`-th power for any `l ≥ 4`. -/
theorem witness_4_9_cube :
    IsCompositeBlock 4 9 ∧
    compositeProd 4 9 = 12 ^ 3 ∧
    ∀ l ≥ 4, ¬ IsPerfectPower l (compositeProd 4 9) :=
  ConsecutiveComposites.witness_4_9_cube

/-- Square companion (outside the `l ≥ 3` theorem): `[14, 21]` is a composite block with product
`5040 ^ 2`, and that product is not a perfect `l`-th power for any `l ≥ 3`. -/
theorem witness_14_21_square :
    IsCompositeBlock 14 21 ∧
    compositeProd 14 21 = 5040 ^ 2 ∧
    ∀ l ≥ 3, ¬ IsPerfectPower l (compositeProd 14 21) :=
  ConsecutiveComposites.witness_14_21_square

/-- Counterexample to Bajnok (2017), Theorem C.8, as printed in `arXiv:1705.07444v2` (Aug 2017;
the 2018 CRC Press print edition has not been checked): some `A ⊆ ZMod 13` is a `B_3`-set with
`|2A - A| + |A - A| > 13` and `|A| ^ 3 > 2 * 13 - 2`. -/
theorem bajnok_thm_C8_refuted :
    ∃ A : Finset (ZMod 13),
      IsBhSet 3 A ∧
      13 < (twoASubA A).card + (diffSet A).card ∧
      2 * 13 - 2 < A.card ^ 3 :=
  ConsecutiveComposites.bajnok_thm_C8_refuted

end ConsecutiveCompositesChallenge
