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
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.SplitIfs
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

/-- Open problem (companion paper, Conjecture "Rough-deleted windows of every span", case
`l = 3`, `k ≥ 4`): no window `[a, a + k - 1]` with `a > k ^ 3` and a rough deleted interior
subset `T` has a perfect-cube product of its remaining members. -/
def CubeRoughWindowConjecture : Prop :=
  ∀ a k : ℕ, ∀ T : Finset ℕ, 4 ≤ k → k ^ 3 < a → ¬ IsRoughDeletedPowerWindow 3 a k T

/-- Sorted `List` of all primes strictly below `k`. -/
def primesBelow (k : ℕ) : List ℕ :=
  (List.range k).filter (fun p => decide (Nat.Prime p))

/-- `Finset` of all primes strictly below `k`. -/
def primesBelowFinset (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter Nat.Prime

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

/-- The five upstream reductions `(H1)`–`(H5)` of companion paper Proposition 7; all five are now
proved inside Lean 4's pure kernel from `AtomicLiteratureHyp` via `phase45BaseHyp_of_literature`
with zero external compute certificates. -/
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

/-- The 7 atomic published analytic and Diophantine number theory theorems cited in Section 3.4 of
the companion paper and not yet in Mathlib, with zero original proof glue and zero external compute
certificates bundled inside. -/
structure AtomicLiteratureHyp : Prop where
  /-- **Erdős–Selfridge (1975), Theorem 1**: no product of `k ≥ 2` consecutive positive integers
  is a perfect `l`-th power for any `l ≥ 2`. -/
  erdos_selfridge_1975 :
    ∀ a k l : ℕ, 1 ≤ a → 2 ≤ k → 2 ≤ l →
      ¬ IsPerfectPower l (∏ x ∈ Finset.Icc a (a + k - 1), x)
  /-- **Bennett (2004), Theorem 1.2** (case `A = 1, B = 2^c`, `1 ≤ c < l`, `l ≥ 3`):
  the only positive integer solution to `|x^l - 2^c * y^l| = 1` with `l ≥ 3, 1 ≤ c < l`
  is `c = 1, x = 1, y = 1`. -/
  bennett_2004_thm1_2 :
    ∀ l c x y : ℕ, 3 ≤ l → 1 ≤ c → c < l → 1 ≤ x → 1 ≤ y →
      (x ^ l + 1 = 2 ^ c * y ^ l ∨ 2 ^ c * y ^ l + 1 = x ^ l) →
      c = 1 ∧ x = 1 ∧ y = 1
  /-- **Saradha–Shorey (2001, 2003, 2008 p. 650)** (one omitted term, `k ≥ 4`):
  the only perfect powers (`l ≥ 2`) equal to the product of `k - 1` out of `k ≥ 4` consecutive
  positive integers are `6!/5 = 144`, `10!/7 = 518400`, and `4!/3 = 8`. -/
  saradha_shorey_one_omitted :
    ∀ a k d l : ℕ, 1 ≤ a → 4 ≤ k → a < d → d < a + k - 1 → 2 ≤ l →
      IsPerfectPower l (∏ x ∈ (Finset.Icc a (a + k - 1)).erase d, x) →
      (∏ x ∈ (Finset.Icc a (a + k - 1)).erase d, x) = 144 ∨
      (∏ x ∈ (Finset.Icc a (a + k - 1)).erase d, x) = 518400 ∨
      (∏ x ∈ (Finset.Icc a (a + k - 1)).erase d, x) = 8
  /-- **Saradha–Shorey (2008), Corollary 2** (two omitted terms, `k ≥ 4`, prime `q ≥ 3`):
  a product of `k - 2` out of `k ≥ 4` consecutive positive integers is a perfect `q`-th power
  for prime `q ≥ 3` only when `q = 3`. -/
  saradha_shorey_2008_cor2 :
    ∀ a k d1 d2 q : ℕ, 1 ≤ a → 4 ≤ k → a < d1 → d1 < d2 → d2 < a + k - 1 →
      Nat.Prime q → 3 ≤ q →
      IsPerfectPower q (∏ x ∈ ((Finset.Icc a (a + k - 1)).erase d1).erase d2, x) →
      q = 3
  /-- **Dusart (2010), Proposition 6.8** (on the explicitly treated range `x ≥ 3,800,000`):
  there is a prime `p` in `(x, x * (1 + 1 / (25 * log^2 x))]`. -/
  dusart_2010_prop6_8 :
    ∀ x : ℝ, 3800000 ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧
        (p : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2))
  /-- **Dusart (2010), Theorem 6.9** (for `k ≥ 200`):
  `π(k) ≤ (k / log k) * (1 + 1.2762 / log k)`. -/
  dusart_2010_thm6_9 :
    ∀ k : ℕ, 200 ≤ k →
      ((primesBelowFinset (k + 1)).card : ℝ) ≤
        ((k : ℝ) / Real.log k) * (1 + 1.2762 / Real.log k)
  /-- **Explicit Brun–Titchmarsh** (Montgomery–Vaughan 1973, quoted from Heath-Brown 2002 Sec. 3,
  `x, y ≥ 2`): `π(x + y) - π(x) ≤ 2 * y / log y`. -/
  montgomery_vaughan_1973 :
    ∀ x y : ℕ, 2 ≤ x → 2 ≤ y →
      (((Finset.Icc (x + 1) (x + y)).filter Nat.Prime).card : ℝ) ≤
        2 * (y : ℝ) / Real.log y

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

/-- Prime-exponent class vector modulo `l` on a finite set of primes `A`. -/
def classOn (l : ℕ) (A : Finset ℕ) (x : ℕ) : A → ZMod l :=
  fun p => (x.factorization p.1 : ZMod l)

/-- Fiber of elements of `M` having a given `O`-type `τ : O → ZMod l`. -/
def typeFiber (l : ℕ) (M O : Finset ℕ) (τ : O → ZMod l) : Finset ℕ :=
  M.filter (fun x => classOn l O x = τ)

/-- Total number of collisions `R = ∑_τ max(|F_τ| - 1, 0)` across all `O`-types. -/
def collisionCount (l : ℕ) [NeZero l] (M O : Finset ℕ) : ℕ :=
  ∑ τ : O → ZMod l, ((typeFiber l M O τ).card - 1)

/-- Closed form of the `L¹` ball cardinality: `∑_{i=0}^J 2^i * C(N, i) * C(J, i)`. -/
def l1BallCount (J N : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (J + 1), 2 ^ i * N.choose i * J.choose i

/-- Composite positive integers `≤ c` having no prime factor in `S`. -/
def roughCompositesUpTo (S : Finset ℕ) (c : ℕ) : Finset ℕ :=
  (Finset.Icc 4 c).filter (fun n => ¬ Nat.Prime n ∧ ∀ p ∈ S, ¬ p ∣ n)

/-- Exact cube upper bound `γ_3(p, k)` from Lemma 17:
`⌊(k - 1)/p⌋ + 1`, reduced by `1` when `p^2 ≥ k` and `3 ∣ ⌊(k - 1)/p⌋`. -/
def gamma3 (p k : ℕ) : ℕ :=
  let q := (k - 1) / p
  if k ≤ p * p ∧ 3 ∣ q then q else q + 1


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

/-- Reverse definitional bridge from the library's `Phase45BaseHyp` to the Challenge structure. -/
private theorem fromPhase45 (h : ConsecutiveComposites.Phase45BaseHyp) : Phase45BaseHyp where
  phase4_lower_bound_R := h.phase4_lower_bound_R
  phase5_thm1_cubes := h.phase5_thm1_cubes
  phase5_thm2_span_four := h.phase5_thm2_span_four
  phase5_thm2_3_primes := h.phase5_thm2_3_primes
  span4_no_fourth_power := h.span4_no_fourth_power

/-- The Challenge literature interface is field-for-field `ConsecutiveComposites.AtomicLiteratureHyp`. -/
private theorem toAtomicLit (h : AtomicLiteratureHyp) : ConsecutiveComposites.AtomicLiteratureHyp where
  erdos_selfridge_1975 := h.erdos_selfridge_1975
  bennett_2004_thm1_2 := h.bennett_2004_thm1_2
  saradha_shorey_one_omitted := h.saradha_shorey_one_omitted
  saradha_shorey_2008_cor2 := h.saradha_shorey_2008_cor2
  dusart_2010_prop6_8 := h.dusart_2010_prop6_8
  dusart_2010_thm6_9 := h.dusart_2010_thm6_9
  montgomery_vaughan_1973 := h.montgomery_vaughan_1973

/-- Companion paper Proposition 7 (zero-compute-cert discharge of `(H1)`–`(H5)`): derives all five
fields of `Phase45BaseHyp` inside Lean 4's pure kernel solely from `AtomicLiteratureHyp`, with
zero external compute certificates and zero unformalized original proof glue. -/
theorem phase45BaseHyp_of_literature (hLit : AtomicLiteratureHyp) : Phase45BaseHyp :=
  fromPhase45 (ConsecutiveComposites.phase45BaseHyp_of_literature (toAtomicLit hLit))

/-- Companion paper Theorem 1 (zero-compute-cert global classification from `AtomicLiteratureHyp`):
for every `l ≥ 3` and every composite block `[a, b]`, the product of the composite integers in
`[a, b]` is a perfect `l`-th power if and only if `a = 4`, `b = 9`, and `l = 3`, depending solely
on the 7 published theorems in `AtomicLiteratureHyp` with zero external compute certificates. -/
theorem theorem1_unique_composite_power_from_literature
    (hLit : AtomicLiteratureHyp)
    {a b l : ℕ} (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) :
    IsPerfectPower l (compositeProd a b) ↔ a = 4 ∧ b = 9 ∧ l = 3 :=
  ConsecutiveComposites.theorem1_unique_composite_power_from_literature (toAtomicLit hLit) hl hblk

/-- Interval form of companion paper Theorem 1 (combining Corollary 4 and Proposition 7 from
`AtomicLiteratureHyp`): for `2 ≤ u ≤ v` with at least two composite integers in `[u, v]`, the
composite product is a perfect `l`-th power with `l ≥ 3` if and only if `u ∈ {2, 3, 4}`, `v = 9`,
and `l = 3`, depending solely on `AtomicLiteratureHyp` with zero external compute certificates. -/
theorem theorem1_interval_endpoints_from_literature
    (hLit : AtomicLiteratureHyp)
    {u v l : ℕ} (hu2 : 2 ≤ u) (huv : u ≤ v) (hcard : 2 ≤ (compositesFinset u v).card) :
    IsPerfectPower l (compositeProd u v) ∧ 3 ≤ l ↔
      (u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 9 ∧ l = 3 :=
  ConsecutiveComposites.theorem1_interval_endpoints_from_literature (toAtomicLit hLit) hu2 huv hcard

/-- Companion paper Theorem 3 (machine-checked reduction, conditional on `Phase45BaseHyp`): for
every `l ≥ 3` and every composite block `[a, b]`, the product of the composite integers in `[a, b]`
is a perfect `l`-th power if and only if `a = 4`, `b = 9` and `l = 3`. -/
theorem theorem5_unique_composite_power_from_phase45
    (h45 : Phase45BaseHyp)
    {a b l : ℕ} (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) :
    IsPerfectPower l (compositeProd a b) ↔ a = 4 ∧ b = 9 ∧ l = 3 :=
  ConsecutiveComposites.theorem5_unique_composite_power_from_phase45 (toPhase45 h45) hl hblk

/-- Companion paper Corollary 4 (interval form, conditional on `Phase45BaseHyp`): for `2 ≤ u ≤ v`
with at least two composite integers in `[u, v]`, the composite product is a perfect `l`-th power
with `l ≥ 3` if and only if `u ∈ {2, 3, 4}`, `v = 9` and `l = 3`. -/
theorem theorem5_interval_endpoints_from_phase45
    (h45 : Phase45BaseHyp)
    {u v l : ℕ} (hu2 : 2 ≤ u) (huv : u ≤ v) (hcard : 2 ≤ (compositesFinset u v).card) :
    IsPerfectPower l (compositeProd u v) ∧ 3 ≤ l ↔
      (u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 9 ∧ l = 3 :=
  ConsecutiveComposites.theorem5_interval_endpoints_from_phase45 (toPhase45 h45) hu2 huv hcard

/-- Companion paper Proposition 12 (hypothesis-free small range): for composite blocks `[a, b]` with
`b ≤ 500` and every `l ≥ 3`, the composite product is a perfect `l`-th power if and only if
`a = 4`, `b = 9`, `l = 3`. -/
theorem unique_composite_power_le_500 {a b l : ℕ}
    (hb : b ≤ 500) (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) :
    IsPerfectPower l (compositeProd a b) ↔ a = 4 ∧ b = 9 ∧ l = 3 :=
  ConsecutiveComposites.unique_composite_power_le_500 hb hl hblk

/-- Companion paper Theorem 5 (hypothesis-free finite box, rough-deleted form): for `q = 4` with
`5 ≤ k ≤ 2184`, or a prime `5 ≤ q ≤ 109` with `5 ≤ k ≤ 318`, every `m > k ^ q` and every interior
`< k`-rough subset `T`, the window `[m, m + k - 1]` with `T` deleted does not multiply to a
perfect `q`-th power. -/
theorem theoremG_unconditional {q m k : ℕ} {T : Finset ℕ}
    (hqk : (q = 4 ∧ 5 ≤ k ∧ k ≤ 2184) ∨ (Nat.Prime q ∧ 5 ≤ q ∧ q ≤ 109 ∧ 5 ≤ k ∧ k ≤ 318))
    (hm : k ^ q < m) :
    ¬ IsRoughDeletedPowerWindow q m k T :=
  ConsecutiveComposites.theoremG_unconditional hqk hm

/-- Companion paper Corollary 6 (hypothesis-free finite box, composite-block form): on the same
`(q, k)` box, no composite block `[a, b]` of span `k = b - a + 1` with `k ^ q < a` has a perfect
`q`-th power product. -/
theorem theorem4_unconditional {q a b k : ℕ}
    (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1)
    (hqk : (q = 4 ∧ 5 ≤ k ∧ k ≤ 2184) ∨ (Nat.Prime q ∧ 5 ≤ q ∧ q ≤ 109 ∧ 5 ≤ k ∧ k ≤ 318))
    (hm : k ^ q < a) :
    ¬ IsPerfectPower q (compositeProd a b) :=
  ConsecutiveComposites.theorem4_unconditional hblk hk_eq hqk hm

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
  rw [nu_eq]
  exact ConsecutiveComposites.lemmaP_packing_bound hl hk hm hM hrough hFM hvanish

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
    A = B :=
  ConsecutiveComposites.lemmaS_distinct_class_sums hl hk hm hM hrough _hh1 hhl hAM hBM hAcard hBcard hsum

/-- Companion paper Theorem 9 (exact upper bound for `B_3`-sets in `(ZMod 4)^3`): every `B_3`-set
`A ⊆ (Fin 3 → ZMod 4)` has cardinality at most `4` (one less than `nu 4 3 = 5`). -/
theorem b3Set_zmod4_cube_card_le_four {A : Finset (Fin 3 → ZMod 4)} (hB3 : IsBhSet 3 A) :
    A.card ≤ 4 :=
  ConsecutiveComposites.b3Set_zmod4_cube_card_le_four hB3

/-- Sharpness witness for companion paper Theorem 9: `{0, e_0, e_1, e_2}` is a `B_3`-set of
cardinality `4` in `(Fin 3 → ZMod 4)`. -/
theorem b3Set_zmod4_cube_witness_four :
    IsBhSet 3 zmod4CubeB3Witness ∧ zmod4CubeB3Witness.card = 4 :=
  ConsecutiveComposites.b3Set_zmod4_cube_witness_four

/-- Companion paper Lemma 11 (cube witness): `[4, 9]` is a composite block with product `12 ^ 3`,
and that product is not a perfect `l`-th power for any `l ≥ 4`. -/
theorem witness_4_9_cube :
    IsCompositeBlock 4 9 ∧
    compositeProd 4 9 = 12 ^ 3 ∧
    ∀ l ≥ 4, ¬ IsPerfectPower l (compositeProd 4 9) :=
  ConsecutiveComposites.witness_4_9_cube

/-- Companion paper Lemma 13 (square companion, outside the `l ≥ 3` theorem): `[14, 21]` is a
composite block with product `5040 ^ 2`, and that product is not a perfect `l`-th power for any
`l ≥ 3`. -/
theorem witness_14_21_square :
    IsCompositeBlock 14 21 ∧
    compositeProd 14 21 = 5040 ^ 2 ∧
    ∀ l ≥ 3, ¬ IsPerfectPower l (compositeProd 14 21) :=
  ConsecutiveComposites.witness_14_21_square

/-- Companion paper Proposition 10 (counterexample to Bajnok (2017), Theorem C.8, as printed in
`arXiv:1705.07444v2`, Aug 2017; cited sections Chapter C pp. 149-172, Chapter G Section G.1 p. 337,
and proofs pp. 385-396 and 440 read in full plus full-text search across all 488 pp. of v2;
unrelated chapters and the 2018 CRC Press print edition have not been checked): some `A ⊆ ZMod 13`
is a `B_3`-set with `|2A - A| + |A - A| > 13` and `|A| ^ 3 > 2 * 13 - 2`. -/
theorem bajnok_thm_C8_refuted :
    ∃ A : Finset (ZMod 13),
      IsBhSet 3 A ∧
      13 < (twoASubA A).card + (diffSet A).card ∧
      2 * 13 - 2 < A.card ^ 3 :=
  ConsecutiveComposites.bajnok_thm_C8_refuted

/-- The Proposition 10 counterexample named in the companion paper: `A = {0, 1, 4} ⊆ ZMod 13`. -/
def bajnokA : Finset (ZMod 13) := {0, 1, 4}

/-- Companion paper Proposition 10 for the named set `A = {0, 1, 4} ⊆ ZMod 13`: `A` is a
`B_3`-set with `|A| = 3`, `|2A - A| = 12`, `|A - A| = 7`, `A - A ⊆ 2A - A` (so the two are not
disjoint), `|2A - A| + |A - A| > 13`, and `|A| ^ 3 > 2 * 13 - 2`. -/
theorem bajnokA_refutes_thm_C8 :
    IsBhSet 3 bajnokA ∧
      bajnokA.card = 3 ∧
      (twoASubA bajnokA).card = 12 ∧
      (diffSet bajnokA).card = 7 ∧
      diffSet bajnokA ⊆ twoASubA bajnokA ∧
      13 < (twoASubA bajnokA).card + (diffSet bajnokA).card ∧
      2 * 13 - 2 < bajnokA.card ^ 3 := by
  have hA : bajnokA.card = 3 := ConsecutiveComposites.bajnokA_card
  have h2 : (twoASubA bajnokA).card = 12 := ConsecutiveComposites.bajnokA_twoASubA_card
  have hd : (diffSet bajnokA).card = 7 := ConsecutiveComposites.bajnokA_diffSet_card
  refine ⟨ConsecutiveComposites.bajnokA_isB3Set, hA, h2, hd,
    ConsecutiveComposites.bajnokA_diff_subset_twoASubA, ?_, ?_⟩
  · rw [h2, hd]; decide
  · rw [hA]; decide


/-- Companion paper Lemma 15 (`lemmaK_complete`, collision bounds parts (a), (b), and (c)):
for `l ≥ 3, k ≥ 2, m > k ^ l`, a rough window subset `M ⊆ [m, m + k - 1]`, and any finite set `S`,
bounds fiber collisions by `(l ^ |S| - 1) / (2 * J)`, by `2 * N` via `l1BallCount`, and gives the
cube-specific pairing bound for `l = 3`. -/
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
        2 * 3 ^ S.card) :=
  ConsecutiveComposites.lemmaK_complete hl hk hm hM hrough

/-- Companion paper Lemma 16 (`lemmaW_complete`, size-weighted inequality eq. `(W0)` and parts (a), (b)):
single-declaration conjunction of eq. `(W0)` (truncated natural-number cardinality
`t = max(0, |M| - |O| - R)` written `M.card - O.card - R` in `ℕ`, divisibility,
and logarithmic inequality), part `(a)`, and analytic tail part `(b)`. -/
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
        (s : ℝ) * (Real.log k + η) + ((S.card : ℝ) - 1 / 2) * Real.log k + 1 + lam + θ) :=
  ConsecutiveComposites.lemmaW_complete hl hk hm hS_sub hM hR

/-- Companion paper Lemma 17 (`lemmaC_complete`, cube count inequality eqs. `(C2)`, `(C1)`, and `2D ≥ V(k)`):
single-declaration conjunction of all three inequalities of Lemma 17 for `l = 3, k ≥ 4, a > k ^ 3`. -/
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
        (((3 ^ (S'.card + 1) + 1) / 2 : ℕ) : ℤ)) ≤ 2 * (T.card : ℤ)) :=
  ConsecutiveComposites.lemmaC_complete hk ha hw

end ConsecutiveCompositesChallenge
