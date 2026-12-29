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
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify

/-!
# Consecutive Composites Multiplying to Perfect Powers: Definitions, Witnesses & `b ≤ 500` Theorem

Formalizes the core objects for products of consecutive composite integers as perfect powers
(companion paper Draft 2):
- `IsComposite`, `compositesFinset`, `compositesIn`, `compositeProd`, `IsCompositeBlock`,
  and canonical interval trimming `interval_trim_to_compositeBlock`;
- `IsPerfectPower` and the unconditional exponent reduction (`exists_four_or_odd_prime_dvd`,
  `exists_three_or_four_or_prime_ge_five_dvd`, `power_exponent_reduction`);
- Unconditional `[4, 9]` cube witness (`4 * 6 * 8 * 9 = 1728 = 12 ^ 3`, not an `l`-th power for
  any `l ≥ 4`) and `[14, 21]` square witness (`5040 ^ 2`, not an `l`-th power for any `l ≥ 3`);
- **100% unconditional small-range classification (`unique_composite_power_le_500`)**: across all
  `4 ≤ a < b ≤ 500` and **all** `l ≥ 3`, the unique `l`-th power composite block is
  `a = 4 ∧ b = 9 ∧ l = 3`, proved in Lean's pure kernel (`decide`, zero `native_decide`) via
  exact prime-valuation GCD obstruction.
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. Composite Numbers and Equivalence Characterizations -/

/-- A natural number `n` is composite if `4 ≤ n` and `n` is not prime. -/
def IsComposite (n : ℕ) : Prop :=
  4 ≤ n ∧ ¬ Nat.Prime n

instance instDecidablePredIsComposite : DecidablePred IsComposite :=
  fun n => inferInstanceAs (Decidable (4 ≤ n ∧ ¬ Nat.Prime n))

/-- `IsComposite n` is equivalent to the standard textbook definition `2 ≤ n ∧ ¬ Nat.Prime n`,
since `2` and `3` are both prime. -/
theorem isComposite_iff_two_le_not_prime (n : ℕ) :
    IsComposite n ↔ 2 ≤ n ∧ ¬ Nat.Prime n := by
  unfold IsComposite
  constructor
  · rintro ⟨h4, hnp⟩
    exact ⟨by omega, hnp⟩
  · rintro ⟨h2, hnp⟩
    refine ⟨?_, hnp⟩
    by_contra hlt
    interval_cases n
    · exact hnp Nat.prime_two
    · exact hnp Nat.prime_three

theorem IsComposite.four_le {n : ℕ} (h : IsComposite n) : 4 ≤ n :=
  h.1

theorem IsComposite.pos {n : ℕ} (h : IsComposite n) : 0 < n := by
  have := h.1; omega

theorem IsComposite.ne_zero {n : ℕ} (h : IsComposite n) : n ≠ 0 := by
  have := h.1; omega

theorem not_isComposite_of_prime {p : ℕ} (hp : Nat.Prime p) : ¬ IsComposite p :=
  fun h => h.2 hp

/-- Any proper divisor `2 ≤ d < n` witnesses `IsComposite n`. -/
theorem isComposite_of_dvd {d n : ℕ} (hd2 : 2 ≤ d) (hdn : d < n) (hdvd : d ∣ n) :
    IsComposite n := by
  rw [isComposite_iff_two_le_not_prime]
  refine ⟨by omega, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

/-- `IsComposite n` holds iff `n` has a proper divisor `2 ≤ d < n`. -/
theorem isComposite_iff_exists_dvd (n : ℕ) :
    IsComposite n ↔ ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n := by
  constructor
  · intro h
    rw [isComposite_iff_two_le_not_prime] at h
    rcases h with ⟨h2, hnp⟩
    refine ⟨n.minFac, (Nat.minFac_prime (by omega)).two_le, ?_, Nat.minFac_dvd n⟩
    have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      rw [heq] at hp
      exact hnp hp
    · exact hlt
  · rintro ⟨d, hd2, hdn, hdvd⟩
    exact isComposite_of_dvd hd2 hdn hdvd

/-! ## 2. Composite Intervals, Products, Blocks, and Canonical Trimming -/

/-- The `Finset` of composite integers in the closed interval `[a, b]`. -/
def compositesFinset (a b : ℕ) : Finset ℕ :=
  (Finset.Icc a b).filter IsComposite

/-- The sorted `List` of composite integers in the closed interval `[a, b]`. -/
def compositesIn (a b : ℕ) : List ℕ :=
  if a ≤ b then
    (List.range' a (b - a + 1)).filter (fun n => decide (IsComposite n))
  else
    []

/-- The product of all composite integers in `[a, b]`. -/
def compositeProd (a b : ℕ) : ℕ :=
  ∏ n ∈ (Finset.Icc a b).filter IsComposite, n

theorem mem_compositesFinset {a b n : ℕ} :
    n ∈ compositesFinset a b ↔ a ≤ n ∧ n ≤ b ∧ IsComposite n := by
  simp [compositesFinset, Finset.mem_Icc, and_assoc]

private theorem range'_pairwise_lt (s : ℕ) : ∀ len : ℕ, List.Pairwise (· < ·) (List.range' s len)
  | 0 => List.Pairwise.nil
  | len + 1 => by
    rw [List.range'_1_concat, List.pairwise_append]
    refine ⟨range'_pairwise_lt s len, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    rw [List.mem_range'] at hx
    rcases hx with ⟨i, hi, rfl⟩
    omega

theorem compositesIn_pairwise_lt (a b : ℕ) : List.Pairwise (· < ·) (compositesIn a b) := by
  unfold compositesIn
  split_ifs with h
  · exact (range'_pairwise_lt a (b - a + 1)).filter _
  · exact List.Pairwise.nil

theorem compositesIn_nodup (a b : ℕ) : (compositesIn a b).Nodup :=
  (compositesIn_pairwise_lt a b).imp ne_of_lt

theorem mem_compositesIn {a b n : ℕ} :
    n ∈ compositesIn a b ↔ a ≤ n ∧ n ≤ b ∧ IsComposite n := by
  unfold compositesIn
  split_ifs with h
  · simp only [List.mem_filter, List.mem_range', decide_eq_true_eq]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hc⟩
      exact ⟨by omega, by omega, hc⟩
    · rintro ⟨ha, hb, hc⟩
      exact ⟨⟨n - a, by omega, by omega⟩, hc⟩
  · simp only [List.not_mem_nil, false_iff]
    omega

theorem compositesIn_toFinset (a b : ℕ) :
    (compositesIn a b).toFinset = compositesFinset a b := by
  ext n
  rw [List.mem_toFinset, mem_compositesIn, mem_compositesFinset]

theorem compositesIn_length (a b : ℕ) :
    (compositesIn a b).length = (compositesFinset a b).card := by
  rw [← compositesIn_toFinset, List.toFinset_card_of_nodup (compositesIn_nodup a b)]

theorem compositesIn_prod (a b : ℕ) :
    (compositesIn a b).prod = compositeProd a b := by
  unfold compositeProd
  have hfg : (Finset.Icc a b).filter IsComposite = compositesFinset a b := rfl
  rw [hfg, ← compositesIn_toFinset, List.prod_toFinset _ (compositesIn_nodup a b)]
  simp

theorem compositeProd_pos (a b : ℕ) : 0 < compositeProd a b := by
  unfold compositeProd
  apply Finset.prod_pos
  intro n hn
  rw [Finset.mem_filter] at hn
  exact hn.2.pos

theorem compositeProd_ne_zero (a b : ℕ) : compositeProd a b ≠ 0 :=
  (compositeProd_pos a b).ne'

private theorem eq_of_pairwise_lt_iff_mem :
    ∀ {l₁ l₂ : List ℕ},
      List.Pairwise (· < ·) l₁ →
      List.Pairwise (· < ·) l₂ →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, hmem => by
    exfalso
    exact List.not_mem_nil ((hmem y).mpr List.mem_cons_self)
  | x :: xs, [], _, _, hmem => by
    exfalso
    exact List.not_mem_nil ((hmem x).mp List.mem_cons_self)
  | x :: xs, y :: ys, hp₁, hp₂, hmem => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hx_in : x ∈ y :: ys := (hmem x).mp List.mem_cons_self
    have hy_in : y ∈ x :: xs := (hmem y).mpr List.mem_cons_self
    have hxy : x = y := by
      rcases List.mem_cons.mp hx_in with rfl | hx_ys
      · rfl
      · rcases List.mem_cons.mp hy_in with rfl | hy_xs
        · rfl
        · have h1 : y < x := hp₂.1 x hx_ys
          have h2 : x < y := hp₁.1 y hy_xs
          omega
    subst hxy
    congr 1
    refine eq_of_pairwise_lt_iff_mem hp₁.2 hp₂.2 (fun z => ?_)
    constructor
    · intro hz
      have hne : z ≠ x := (hp₁.1 z hz).ne'
      rcases List.mem_cons.mp ((hmem z).mp (List.mem_cons_of_mem x hz)) with rfl | hzy
      · exact absurd rfl hne
      · exact hzy
    · intro hz
      have hne : z ≠ x := (hp₂.1 z hz).ne'
      rcases List.mem_cons.mp ((hmem z).mpr (List.mem_cons_of_mem x hz)) with rfl | hzx
      · exact absurd rfl hne
      · exact hzx

/-- A block `[a, b]` of two or more neighbouring composites: both endpoints `a` and `b` are composite and `a < b`. -/
def IsCompositeBlock (a b : ℕ) : Prop :=
  IsComposite a ∧ IsComposite b ∧ a < b

instance instDecidableIsCompositeBlock (a b : ℕ) : Decidable (IsCompositeBlock a b) :=
  inferInstanceAs (Decidable (IsComposite a ∧ IsComposite b ∧ a < b))

theorem IsCompositeBlock.mem_left {a b : ℕ} (h : IsCompositeBlock a b) :
    a ∈ compositesFinset a b := by
  rw [mem_compositesFinset]
  exact ⟨le_rfl, h.2.2.le, h.1⟩

theorem IsCompositeBlock.mem_right {a b : ℕ} (h : IsCompositeBlock a b) :
    b ∈ compositesFinset a b := by
  rw [mem_compositesFinset]
  exact ⟨h.2.2.le, le_rfl, h.2.1⟩

/-- Every `IsCompositeBlock a b` contains at least two composites. -/
theorem IsCompositeBlock.card_ge_two {a b : ℕ} (h : IsCompositeBlock a b) :
    2 ≤ (compositesFinset a b).card :=
  Finset.one_lt_card.mpr ⟨a, h.mem_left, b, h.mem_right, h.2.2.ne⟩

theorem IsCompositeBlock.length_ge_two {a b : ℕ} (h : IsCompositeBlock a b) :
    2 ≤ (compositesIn a b).length := by
  rw [compositesIn_length]
  exact h.card_ge_two

theorem IsCompositeBlock.prod_gt_one {a b : ℕ} (h : IsCompositeBlock a b) :
    1 < compositeProd a b := by
  unfold compositeProd
  have ha : a ∈ (Finset.Icc a b).filter IsComposite := h.mem_left
  rw [← Finset.mul_prod_erase _ _ ha]
  have ha4 : 4 ≤ a := h.1.four_le
  have hrest : 0 < ∏ x ∈ ((Finset.Icc a b).filter IsComposite).erase a, x := by
    apply Finset.prod_pos
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2.pos
  nlinarith

/-- Canonical trimming: any interval `[u, v]` containing at least `2` composites trims uniquely
to its minimum and maximum composites `[a, b]`, forming an `IsCompositeBlock a b` with identical
`compositesFinset`, `compositesIn`, and `compositeProd`. -/
theorem interval_trim_to_compositeBlock {u v : ℕ}
    (hcard : 2 ≤ (compositesFinset u v).card) :
    ∃ a b : ℕ, u ≤ a ∧ b ≤ v ∧ IsCompositeBlock a b ∧
      compositesFinset u v = compositesFinset a b ∧
      compositesIn u v = compositesIn a b ∧
      compositeProd u v = compositeProd a b := by
  have hne : (compositesFinset u v).Nonempty := Finset.card_pos.mp (by omega)
  let a := (compositesFinset u v).min' hne
  let b := (compositesFinset u v).max' hne
  have ha_mem : a ∈ compositesFinset u v := Finset.min'_mem _ hne
  have hb_mem : b ∈ compositesFinset u v := Finset.max'_mem _ hne
  rw [mem_compositesFinset] at ha_mem hb_mem
  have hab_le : a ≤ b := Finset.min'_le _ b (Finset.max'_mem _ hne)
  have hab_lt : a < b := by
    rcases eq_or_lt_of_le hab_le with heq | hlt
    · exfalso
      have hsub : compositesFinset u v ⊆ {a} := by
        intro x hx
        have h1 : a ≤ x := Finset.min'_le _ x hx
        have h2 : x ≤ b := Finset.le_max' _ x hx
        rw [Finset.mem_singleton]
        omega
      have hc := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hc
      omega
    · exact hlt
  have hfin_eq : compositesFinset u v = compositesFinset a b := by
    ext x
    constructor
    · intro hx
      have h1 : a ≤ x := Finset.min'_le _ x hx
      have h2 : x ≤ b := Finset.le_max' _ x hx
      rw [mem_compositesFinset] at hx ⊢
      exact ⟨h1, h2, hx.2.2⟩
    · intro hx
      rw [mem_compositesFinset] at hx ⊢
      exact ⟨le_trans ha_mem.1 hx.1, le_trans hx.2.1 hb_mem.2.1, hx.2.2⟩
  have hlist_eq : compositesIn u v = compositesIn a b := by
    refine eq_of_pairwise_lt_iff_mem (compositesIn_pairwise_lt u v)
      (compositesIn_pairwise_lt a b) (fun x => ?_)
    rw [← List.mem_toFinset, ← List.mem_toFinset, compositesIn_toFinset,
      compositesIn_toFinset, hfin_eq]
  refine ⟨a, b, ha_mem.1, hb_mem.2.1, ⟨ha_mem.2.2, hb_mem.2.2, hab_lt⟩, hfin_eq, hlist_eq, ?_⟩
  rw [← compositesIn_prod, ← compositesIn_prod, hlist_eq]

/-! ## 3. Perfect Powers and Prime-or-4 Exponent Reduction -/

/-- `N` is a perfect `l`-th power if `m ^ l = N` for some `m : ℕ`. -/
def IsPerfectPower (l N : ℕ) : Prop :=
  ∃ m : ℕ, m ^ l = N

theorem isPerfectPower_iff_eq_pow (l N : ℕ) :
    IsPerfectPower l N ↔ ∃ m : ℕ, N = m ^ l := by
  unfold IsPerfectPower
  exact ⟨fun ⟨m, hm⟩ => ⟨m, hm.symm⟩, fun ⟨m, hm⟩ => ⟨m, hm.symm⟩⟩

/-- If `d ∣ l`, every perfect `l`-th power is also a perfect `d`-th power. -/
theorem IsPerfectPower.of_dvd {d l N : ℕ} (hd : d ∣ l) (h : IsPerfectPower l N) :
    IsPerfectPower d N := by
  rcases hd with ⟨k, rfl⟩
  rcases h with ⟨m, rfl⟩
  exact ⟨m ^ k, by rw [← pow_mul, mul_comm]⟩

/-- For `N ≠ 0`, `IsPerfectPower l N` implies `l` divides `N.factorization p` for every `p`. -/
theorem dvd_factorization_of_isPerfectPower {l N : ℕ} (p : ℕ)
    (_hN : N ≠ 0) (h : IsPerfectPower l N) :
    l ∣ N.factorization p := by
  rcases h with ⟨m, rfl⟩
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right l _

/-- Elementary prime-power obstruction: if a prime `p` divides `N` while `p ^ l` does not divide
`N`, then `N` cannot be a perfect `l`-th power. -/
theorem not_isPerfectPower_of_prime_pow_not_dvd {l N p : ℕ}
    (hp : Nat.Prime p) (hpN : p ∣ N) (hnot : ¬ p ^ l ∣ N) :
    ¬ IsPerfectPower l N := by
  rintro ⟨m, rfl⟩
  have hpm : p ∣ m := hp.dvd_of_dvd_pow hpN
  exact hnot (pow_dvd_pow_of_dvd hpm l)

/-- Every integer `l ≥ 3` is divisible either by `4` or by an odd prime `q ≥ 3`. -/
theorem exists_four_or_odd_prime_dvd {l : ℕ} (hl : 3 ≤ l) :
    4 ∣ l ∨ ∃ q, Nat.Prime q ∧ 3 ≤ q ∧ q ∣ l := by
  by_cases hodd : ∃ q, Nat.Prime q ∧ 3 ≤ q ∧ q ∣ l
  · exact Or.inr hodd
  · left
    have hmin_two : ∀ n : ℕ, 2 ≤ n → n ∣ l → n.minFac = 2 := by
      intro n hn2 hndvd
      have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hdvd_l : n.minFac ∣ l := dvd_trans (Nat.minFac_dvd n) hndvd
      have hge2 : 2 ≤ n.minFac := hp.two_le
      by_contra hne2
      exact hodd ⟨n.minFac, hp, by omega, hdvd_l⟩
    have h2l : 2 ∣ l := by
      have hm := hmin_two l (by omega) (dvd_refl l)
      rw [← hm]
      exact Nat.minFac_dvd l
    rcases h2l with ⟨k, rfl⟩
    have hk2 : 2 ≤ k := by omega
    have h2k : 2 ∣ k := by
      have hm := hmin_two k hk2 (dvd_mul_left k 2)
      rw [← hm]
      exact Nat.minFac_dvd k
    rcases h2k with ⟨u, rfl⟩
    exact ⟨u, by ring⟩

/-- Every integer `l ≥ 3` is divisible by `3`, `4`, or a prime `q ≥ 5` (companion paper, Section 2). -/
theorem exists_three_or_four_or_prime_ge_five_dvd {l : ℕ} (hl : 3 ≤ l) :
    3 ∣ l ∨ 4 ∣ l ∨ ∃ q, Nat.Prime q ∧ 5 ≤ q ∧ q ∣ l := by
  rcases exists_four_or_odd_prime_dvd hl with h4 | ⟨q, hq, hq3, hqd⟩
  · exact Or.inr (Or.inl h4)
  · by_cases hq_eq : q = 3
    · subst hq_eq
      exact Or.inl hqd
    · have hqne4 : q ≠ 4 := by
        intro h4
        subst h4
        exact (by decide : ¬ Nat.Prime 4) hq
      exact Or.inr (Or.inr ⟨q, hq, by omega, hqd⟩)

/-- Exponent reduction for perfect powers (`l ≥ 3`): any `l`-th power `N` (`l ≥ 3`) is a cube
(`3 ∣ l`), a fourth power (`4 ∣ l`), or a `q`-th power for some prime `q ≥ 5` dividing `l`. -/
theorem power_exponent_reduction {l N : ℕ} (hl : 3 ≤ l) (h : IsPerfectPower l N) :
    (3 ∣ l ∧ IsPerfectPower 3 N) ∨
    (4 ∣ l ∧ IsPerfectPower 4 N) ∨
    (∃ q, Nat.Prime q ∧ 5 ≤ q ∧ q ∣ l ∧ IsPerfectPower q N) := by
  rcases exists_three_or_four_or_prime_ge_five_dvd hl with h3 | h4 | ⟨q, hq, hq5, hqd⟩
  · exact Or.inl ⟨h3, h.of_dvd h3⟩
  · exact Or.inr (Or.inl ⟨h4, h.of_dvd h4⟩)
  · exact Or.inr (Or.inr ⟨q, hq, hq5, hqd, h.of_dvd hqd⟩)

/-! ## 4. Unconditional `[4, 9]` Cube Witness and `[14, 21]` Square Witness -/

theorem compositesIn_4_9 : compositesIn 4 9 = [4, 6, 8, 9] := by decide

theorem compositeProd_4_9 : compositeProd 4 9 = 1728 := by
  rw [← compositesIn_prod, compositesIn_4_9]
  decide

/-- `1728 = 2^6 * 3^3` is NOT a perfect `l`-th power for ANY `l ≥ 4`. -/
theorem not_isPerfectPower_1728_ge_4 {l : ℕ} (hl : 4 ≤ l) :
    ¬ IsPerfectPower l 1728 := by
  apply not_isPerfectPower_of_prime_pow_not_dvd (p := 3) Nat.prime_three (by decide)
  intro hdvd
  have h81 : 3 ^ 4 ∣ 3 ^ l := Nat.pow_dvd_pow 3 hl
  have h81_1728 : (81 : ℕ) ∣ 1728 := dvd_trans h81 hdvd
  exact (by decide : ¬ ((81 : ℕ) ∣ 1728)) h81_1728

/-- Explicit existential form: for every `l ≥ 4`, there is no `m : ℕ` with `1728 = m ^ l`. -/
theorem not_exists_pow_eq_1728_ge_4 (l : ℕ) (hl : 4 ≤ l) :
    ¬ ∃ m : ℕ, 1728 = m ^ l := by
  rw [← isPerfectPower_iff_eq_pow]
  exact not_isPerfectPower_1728_ge_4 hl

/-- Because `v_3(1728) = 3`, any `l ≥ 3` with `IsPerfectPower l 1728` must equal `3`. -/
theorem eq_three_of_isPerfectPower_1728 {l : ℕ} (hl : 3 ≤ l) (h : IsPerfectPower l 1728) :
    l = 3 := by
  by_contra hne
  exact not_isPerfectPower_1728_ge_4 (by omega) h

/-- Unconditional `[4, 9]` cube witness: `[4, 9]` is a composite block with product `12 ^ 3 = 1728`,
and `compositeProd 4 9` is not an `l`-th power for any `l ≥ 4`. -/
theorem witness_4_9_cube :
    IsCompositeBlock 4 9 ∧
    compositeProd 4 9 = 12 ^ 3 ∧
    ∀ l ≥ 4, ¬ IsPerfectPower l (compositeProd 4 9) := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [compositeProd_4_9]; decide
  · intro l hl
    rw [compositeProd_4_9]
    exact not_isPerfectPower_1728_ge_4 hl

theorem compositesIn_14_21 : compositesIn 14 21 = [14, 15, 16, 18, 20, 21] := by decide

theorem compositeProd_14_21 : compositeProd 14 21 = 25401600 := by
  rw [← compositesIn_prod, compositesIn_14_21]
  decide

/-- `25401600 = 5040 ^ 2 = 2^8 * 3^4 * 5^2 * 7^2` is NOT a perfect `l`-th power for ANY `l ≥ 3`. -/
theorem not_isPerfectPower_14_21_ge_3 {l : ℕ} (hl : 3 ≤ l) :
    ¬ IsPerfectPower l (compositeProd 14 21) := by
  rw [compositeProd_14_21]
  have hp5 : Nat.Prime 5 := by decide
  apply not_isPerfectPower_of_prime_pow_not_dvd hp5 (by decide)
  intro hdvd
  have h125 : 5 ^ 3 ∣ 5 ^ l := Nat.pow_dvd_pow 5 hl
  have h125_prod : (125 : ℕ) ∣ 25401600 := dvd_trans h125 hdvd
  exact (by decide : ¬ ((125 : ℕ) ∣ 25401600)) h125_prod

/-- Unconditional `[14, 21]` square witness (the open `l = 2` square companion): `[14, 21]` is a
composite block with product `5040 ^ 2`, and is not an `l`-th power for any `l ≥ 3`. -/
theorem witness_14_21_square :
    IsCompositeBlock 14 21 ∧
    compositeProd 14 21 = 5040 ^ 2 ∧
    ∀ l ≥ 3, ¬ IsPerfectPower l (compositeProd 14 21) := by
  refine ⟨by decide, ?_, fun l hl => not_isPerfectPower_14_21_ge_3 hl⟩
  rw [compositeProd_14_21]; decide

/-- Exact endpoint characterization for `[u, v]` having composite list `[4, 6, 8, 9]`. -/
theorem compositesIn_eq_4_6_8_9_iff {u v : ℕ} (huv : u ≤ v) :
    compositesIn u v = [4, 6, 8, 9] ↔ u ≤ 4 ∧ v = 9 := by
  constructor
  · intro heq
    have h4 : 4 ∈ compositesIn u v := by rw [heq]; simp
    have h9 : 9 ∈ compositesIn u v := by rw [heq]; simp
    have h10 : 10 ∉ compositesIn u v := by rw [heq]; simp
    rw [mem_compositesIn] at h4 h9 h10
    refine ⟨h4.1, ?_⟩
    have hv9 : 9 ≤ v := h9.2.1
    by_contra hne9
    have hv10 : 10 ≤ v := by omega
    exact h10 ⟨by omega, hv10, by decide⟩
  · rintro ⟨hu4, rfl⟩
    interval_cases u <;> decide

/-- Exact endpoint characterization for `2 ≤ u ≤ v` having composite list `[4, 6, 8, 9]`. -/
theorem compositesIn_eq_4_6_8_9_iff_two_le {u v : ℕ} (hu2 : 2 ≤ u) (huv : u ≤ v) :
    compositesIn u v = [4, 6, 8, 9] ↔ (u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 9 := by
  rw [compositesIn_eq_4_6_8_9_iff huv]
  omega

/-! ## 5. Balanced Binary-Tree Range Combinators (Structural Fuel `≤ 12` for Pure-Kernel `decide`) -/

/-- Stack-depth-1 zero test `n = 0` (`O(1)` heartbeats). -/
def fastZero : ℕ → Bool
  | 0 => true
  | _ + 1 => false

/-- Stack-depth-1 comparison `a ≤ b` via kernel GMP primitive `Nat.sub` (`O(1)` heartbeats!). -/
def fastLe (a b : ℕ) : Bool := fastZero (a - b)

/-- Stack-depth-1 strict comparison `a < b` via kernel GMP primitive `Nat.sub` (`O(1)` heartbeats!). -/
def fastLt (a b : ℕ) : Bool := !fastZero (b - a)

/-- Stack-depth-1 equality test `a = b` via kernel GMP primitives `Nat.sub` and `Nat.add` (`O(1)` heartbeats!). -/
def fastEq (a b : ℕ) : Bool := fastZero ((a - b) + (b - a))

@[simp] theorem fastZero_iff {n : ℕ} : fastZero n = true ↔ n = 0 := by
  cases n <;> simp [fastZero]

@[simp] theorem fastZero_eq_false_iff {n : ℕ} : fastZero n = false ↔ n ≠ 0 := by
  cases n <;> simp [fastZero]

@[simp] theorem fastLe_iff {a b : ℕ} : fastLe a b = true ↔ a ≤ b := by
  simp only [fastLe, fastZero_iff]
  omega

@[simp] theorem fastLt_iff {a b : ℕ} : fastLt a b = true ↔ a < b := by
  unfold fastLt
  cases h : b - a <;> simp [fastZero] <;> omega

@[simp] theorem fastEq_iff {a b : ℕ} : fastEq a b = true ↔ a = b := by
  simp only [fastEq, fastZero_iff]
  omega

@[simp] theorem fastEq_eq_false_iff {a b : ℕ} : fastEq a b = false ↔ a ≠ b := by
  simp only [fastEq, fastZero_eq_false_iff]
  omega

/-- Structural-fuel binary-tree universal quantifier over `[lo, lo + len)`.
Uses primitive `Nat` recursion on `fuel` (no `WellFounded.fix`) so Lean's kernel reduces `decide`
directly at stack depth `≤ fuel`. -/
def allRangeFuel : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, len, f =>
    if fastZero len then true
    else if fastEq len 1 then f lo
    else false
  | fuel + 1, lo, len, f =>
    if fastZero len then true
    else if fastEq len 1 then f lo
    else
      let half := len / 2
      allRangeFuel fuel lo half f && allRangeFuel fuel (lo + half) (len - half) f

/-- Soundness of `allRangeFuel`: whenever it evaluates to `true`, `f (lo + i) = true` holds for
every `i < len` (regardless of `fuel`). -/
theorem allRangeFuel_sound (f : ℕ → Bool) :
    ∀ fuel lo len : ℕ, allRangeFuel fuel lo len f = true → ∀ i < len, f (lo + i) = true
  | 0, lo, len, h, i, hi => by
    unfold allRangeFuel at h
    by_cases h0 : fastZero len
    · simp only [fastZero_iff] at h0; omega
    · rw [Bool.eq_false_iff.mpr h0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : fastEq len 1
      · simp only [fastEq_iff] at h1
        have hi0 : i = 0 := by omega
        subst hi0
        simpa [h1] using h
      · rw [Bool.eq_false_iff.mpr h1] at h
        simp at h
  | fuel + 1, lo, len, h, i, hi => by
    unfold allRangeFuel at h
    by_cases h0 : fastZero len
    · simp only [fastZero_iff] at h0; omega
    · rw [Bool.eq_false_iff.mpr h0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : fastEq len 1
      · simp only [fastEq_iff] at h1
        have hi0 : i = 0 := by omega
        subst hi0
        simpa [h1] using h
      · rw [Bool.eq_false_iff.mpr h1] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        let half := len / 2
        by_cases hih : i < half
        · exact allRangeFuel_sound f fuel lo half h.1 i hih
        · have hj : i - half < len - half := by omega
          have hr := allRangeFuel_sound f fuel (lo + half) (len - half) h.2 (i - half) hj
          have heq : lo + half + (i - half) = lo + i := by omega
          rwa [heq] at hr

/-- Structural-fuel binary-tree sum over `[lo, lo + len)`. -/
def sumRangeFuel : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, lo, len, f => if fastEq len 1 then f lo else 0
  | fuel + 1, lo, len, f =>
    if fastZero len then 0
    else if fastEq len 1 then f lo
    else
      let half := len / 2
      sumRangeFuel fuel lo half f + sumRangeFuel fuel (lo + half) (len - half) f

theorem sumRangeFuel_eq_sum_range (f : ℕ → ℕ) :
    ∀ fuel lo len : ℕ, len ≤ 2 ^ fuel →
      sumRangeFuel fuel lo len f = ∑ i ∈ Finset.range len, f (lo + i)
  | 0, lo, len, hle => by
    unfold sumRangeFuel
    have : len = 0 ∨ len = 1 := by simp at hle; omega
    rcases this with rfl | rfl <;> simp
  | fuel + 1, lo, len, hle => by
    unfold sumRangeFuel
    by_cases h0 : fastZero len
    · simp only [fastZero_iff] at h0; subst h0; simp
    · rw [Bool.eq_false_iff.mpr h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : fastEq len 1
      · simp only [fastEq_iff] at h1; subst h1; simp
      · rw [Bool.eq_false_iff.mpr h1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := pow_succ' 2 fuel
        let half := len / 2
        have hh1 : half ≤ 2 ^ fuel := by omega
        have hh2 : len - half ≤ 2 ^ fuel := by omega
        rw [sumRangeFuel_eq_sum_range f fuel lo half hh1,
            sumRangeFuel_eq_sum_range f fuel (lo + half) (len - half) hh2]
        have hsplit : len = half + (len - half) := by omega
        conv_rhs => rw [hsplit, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have heq : lo + half + x = lo + (half + x) := by omega
        rw [heq]

/-- Fast prime test for `n ≤ 2200` (`47 ^ 2 = 2209 > 2200`, used across both `b ≤ 500` and
the `k ≤ 2184` finite-box span sweeps). -/
def isPrimeFast2200 (n : ℕ) : Bool :=
  fastLe 2 n &&
    !((fastLt 2 n && fastZero (n % 2)) || (fastLt 3 n && fastZero (n % 3)) ||
      (fastLt 5 n && fastZero (n % 5)) || (fastLt 7 n && fastZero (n % 7)) ||
      (fastLt 11 n && fastZero (n % 11)) || (fastLt 13 n && fastZero (n % 13)) ||
      (fastLt 17 n && fastZero (n % 17)) || (fastLt 19 n && fastZero (n % 19)) ||
      (fastLt 23 n && fastZero (n % 23)) || (fastLt 29 n && fastZero (n % 29)) ||
      (fastLt 31 n && fastZero (n % 31)) || (fastLt 37 n && fastZero (n % 37)) ||
      (fastLt 41 n && fastZero (n % 41)) || (fastLt 43 n && fastZero (n % 43)))

/-- Algebraic soundness of `isPrimeFast2200` for all `n ≤ 2200` (zero kernel sieve!). -/
theorem isPrimeFast2200_iff {n : ℕ} (hn : n ≤ 2200) :
    isPrimeFast2200 n = true ↔ Nat.Prime n := by
  unfold isPrimeFast2200
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_imp,
    fastLe_iff, fastLt_iff, fastZero_eq_false_iff, ne_eq]
  constructor
  · rintro ⟨h2, hnd⟩
    by_contra hnp
    obtain ⟨p, hp_eq⟩ : ∃ p, n.minFac = p := ⟨n.minFac, rfl⟩
    have hq_prime : Nat.Prime p := hp_eq ▸ Nat.minFac_prime (by omega)
    have hqdvd : p ∣ n := hp_eq ▸ Nat.minFac_dvd n
    rcases hqdvd with ⟨k, hnk⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      interval_cases k
      · omega
      · rw [mul_one] at hnk; subst hnk; exact hnp hq_prime
    have hq_le_k : p ≤ k := by
      have hk_dvd : k.minFac ∣ n := by
        rw [hnk]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd k) p
      have hk_prime : Nat.Prime k.minFac := Nat.minFac_prime (by omega)
      rw [← hp_eq]
      exact le_trans (Nat.minFac_le_of_dvd hk_prime.two_le hk_dvd) (Nat.minFac_le (by omega))
    have hqsq : p * p ≤ 2200 := by nlinarith [hq_prime.two_le]
    have hq46 : p ≤ 46 := by nlinarith
    have hq2 : 2 ≤ p := hq_prime.two_le
    have hqlt : p < n := by nlinarith
    have hqmod : n % p = 0 := by rw [hnk]; exact Nat.mul_mod_right p k
    clear hp_eq hnk hq_le_k hqsq
    rcases hnd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h_2, h_3⟩, h_5⟩, h_7⟩, h_11⟩, h_13⟩, h_17⟩, h_19⟩,
      h_23⟩, h_29⟩, h_31⟩, h_37⟩, h_41⟩, h_43⟩
    interval_cases p
    · exact absurd hqmod (h_2 hqlt)
    · exact absurd hqmod (h_3 hqlt)
    · exact absurd hq_prime (by decide)
    · exact absurd hqmod (h_5 hqlt)
    · exact absurd hq_prime (by decide)
    · exact absurd hqmod (h_7 hqlt)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hqmod (h_11 hqlt)
    · exact absurd hq_prime (by decide)
    · exact absurd hqmod (h_13 hqlt)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hqmod (h_17 hqlt)
    · exact absurd hq_prime (by decide)
    · exact absurd hqmod (h_19 hqlt)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hqmod (h_23 hqlt)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hqmod (h_29 hqlt)
    · exact absurd hq_prime (by decide)
    · exact absurd hqmod (h_31 hqlt)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hqmod (h_37 hqlt)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hqmod (h_41 hqlt)
    · exact absurd hq_prime (by decide)
    · exact absurd hqmod (h_43 hqlt)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
    · exact absurd hq_prime (by decide)
  · intro hp
    have hndiv : ∀ d : ℕ, 2 ≤ d → d < n → ¬ n % d = 0 := by
      intro d hd2 hdn hmod
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
    exact ⟨hp.two_le, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hndiv 2 (by omega), hndiv 3 (by omega)⟩,
      hndiv 5 (by omega)⟩, hndiv 7 (by omega)⟩, hndiv 11 (by omega)⟩, hndiv 13 (by omega)⟩,
      hndiv 17 (by omega)⟩, hndiv 19 (by omega)⟩, hndiv 23 (by omega)⟩, hndiv 29 (by omega)⟩,
      hndiv 31 (by omega)⟩, hndiv 37 (by omega)⟩, hndiv 41 (by omega)⟩, hndiv 43 (by omega)⟩⟩

/-- Fast composite test for `n ≤ 500` (`4 ≤ n ∧ ¬ isPrimeFast2200 n`). -/
def isCompFast500 (n : ℕ) : Bool :=
  fastLe 4 n && !isPrimeFast2200 n

theorem isCompFast500_iff {n : ℕ} (hn : n ≤ 500) :
    isCompFast500 n = true ↔ IsComposite n := by
  unfold isCompFast500 IsComposite
  rw [Bool.and_eq_true, fastLe_iff, ← isPrimeFast2200_iff (by omega)]
  cases isPrimeFast2200 n <;> simp

theorem prod_factorization_apply {s : Finset ℕ} (hs : ∀ x ∈ s, x ≠ 0) (p : ℕ) :
    (∏ x ∈ s, x).factorization p = ∑ x ∈ s, x.factorization p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hxs ih =>
    have hx0 : x ≠ 0 := hs x (Finset.mem_cons_self x s)
    have hs0 : ∀ y ∈ s, y ≠ 0 := fun y hy => hs y (Finset.mem_cons_of_mem hy)
    have hprod0 : (∏ y ∈ s, y) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_cons, Finset.sum_cons, Nat.factorization_mul hx0 hprod0,
      Finsupp.add_apply, ih hs0]

theorem card_multiples_Icc {d a b : ℕ} (hd : 0 < d) (ha : 1 ≤ a) (hab : a ≤ b) :
    ((Finset.Icc a b).filter (d ∣ ·)).card = b / d - (a - 1) / d := by
  let lo := (a - 1) / d + 1
  let hi := b / d
  have hbij : (Finset.Icc lo hi).card = ((Finset.Icc a b).filter (d ∣ ·)).card := by
    refine Finset.card_bij (s := Finset.Icc lo hi) (t := (Finset.Icc a b).filter (d ∣ ·))
      (fun k _ => k * d) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      have h1 : a ≤ lo * d := by
        have hdiv := Nat.div_add_mod (a - 1) d
        have hmod : (a - 1) % d < d := Nat.mod_lt _ hd
        have hlo : lo * d = d * ((a - 1) / d) + d := by dsimp [lo]; ring
        omega
      have h2 : hi * d ≤ b := by
        dsimp [hi]
        rw [mul_comm]
        exact Nat.mul_div_le b d
      exact ⟨⟨le_trans h1 (Nat.mul_le_mul_right d hk.1),
              le_trans (Nat.mul_le_mul_right d hk.2) h2⟩, dvd_mul_left d k⟩
    · intro k₁ _ k₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right hd heq
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx.2 with ⟨k, rfl⟩
      rw [mul_comm]
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · dsimp [lo]
        have hk_gt : (a - 1) / d < k := by
          by_contra hle
          push Not at hle
          have hmul : d * k ≤ d * ((a - 1) / d) := Nat.mul_le_mul_left d hle
          have hdiv := Nat.div_add_mod (a - 1) d
          omega
        omega
      · dsimp [hi]
        exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hx.1.2)
  rw [← hbij]
  simp only [Nat.card_Icc, lo, hi]
  have hle : (a - 1) / d ≤ b / d := Nat.div_le_div_right (by omega)
  omega

/-- Short-circuiting `O(1)` Legendre prime-power sum `∑_{e = 1}^K (b / p^e - (a - 1) / p^e)`:
stops immediately when `pe > b`, never allocating big integers! -/
def legendreIccAux (p a1 b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | K + 1, pe =>
    if fastLt b pe then 0
    else (b / pe - a1 / pe) + legendreIccAux p a1 b K (pe * p)

/-- Exact `O(1)` valuation of `compositeProd a b` at prime `p` when `b < p ^ 9` (`b ≤ 500 < 512 = 2^9`). -/
def vpCompProd500 (p a b : ℕ) : ℕ :=
  legendreIccAux p (a - 1) b 8 p - (if fastLe a p && fastLe p b then 1 else 0)

private theorem legendreIccAux_eq_sum {p a1 b : ℕ} (hp2 : 2 ≤ p) (ha1 : a1 ≤ b) :
    ∀ K e0 : ℕ,
      legendreIccAux p a1 b K (p ^ e0) =
        ∑ i ∈ Finset.range K, (b / p ^ (e0 + i) - a1 / p ^ (e0 + i))
  | 0, _ => by simp [legendreIccAux]
  | K + 1, e0 => by
    unfold legendreIccAux
    by_cases hgt : fastLt b (p ^ e0)
    · rw [hgt]
      simp only [↓reduceIte]
      rw [fastLt_iff] at hgt
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hp_le : p ^ e0 ≤ p ^ (e0 + i) := Nat.pow_le_pow_right (by omega) (by omega)
      have hb0 : b / p ^ (e0 + i) = 0 :=
        Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_lt_of_le hgt hp_le))
      have ha0 : a1 / p ^ (e0 + i) = 0 :=
        Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_le_of_lt ha1 (lt_of_lt_of_le hgt hp_le)))
      rw [hb0, ha0]
      rfl
    · rw [Bool.eq_false_iff.mpr hgt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpe : p ^ e0 * p = p ^ (e0 + 1) := by rw [pow_succ]
      rw [hpe, legendreIccAux_eq_sum hp2 ha1 K (e0 + 1), Finset.sum_range_succ', add_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have : e0 + 1 + k = e0 + (k + 1) := by omega
      rw [this]

/-- Exact soundness of `vpCompProd500`: for every prime `p` and `4 ≤ a ≤ b ≤ 500`,
`vpCompProd500 p a b = (compositeProd a b).factorization p`. -/
theorem vpCompProd500_eq_factorization {p a b : ℕ}
    (hp : Nat.Prime p) (ha4 : 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 500) :
    vpCompProd500 p a b = (compositeProd a b).factorization p := by
  unfold vpCompProd500 compositeProd
  have hlhs : legendreIccAux p (a - 1) b 8 p =
      ∑ i ∈ Finset.range 8, (b / p ^ (1 + i) - (a - 1) / p ^ (1 + i)) := by
    have := legendreIccAux_eq_sum (p := p) (a1 := a - 1) (b := b) hp.two_le (by omega) 8 1
    simpa [pow_one] using this
  rw [hlhs]
  have hfac_n : ∀ n ∈ Finset.Icc a b,
      n.factorization p = ∑ i ∈ Finset.range 8, (if p ^ (1 + i) ∣ n then 1 else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hlt_pow9 : n < p ^ 9 := by
      have h29 : (512 : ℕ) = 2 ^ 9 := by decide
      have hp9 : 2 ^ 9 ≤ p ^ 9 := Nat.pow_le_pow_left hp.two_le 9
      omega
    have hfac_le8 : n.factorization p ≤ 8 := by
      by_contra hgt
      have h9 : 9 ≤ n.factorization p := by omega
      have hdvd9 : p ^ 9 ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr h9
      have := Nat.le_of_dvd (by omega) hdvd9
      omega
    have hrw : ∀ i ∈ Finset.range 8,
        (if p ^ (1 + i) ∣ n then (1 : ℕ) else 0) = if i < n.factorization p then 1 else 0 := by
      intro i _
      by_cases hi : 1 + i ≤ n.factorization p
      · have hdvd : p ^ (1 + i) ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr hi
        have hi' : i < n.factorization p := by omega
        simp [hdvd, hi']
      · have hndvd : ¬ p ^ (1 + i) ∣ n :=
          fun hd => hi ((hp.pow_dvd_iff_le_factorization hn0).mp hd)
        have hi' : ¬ i < n.factorization p := by omega
        simp [hndvd, hi']
    rw [Finset.sum_congr rfl hrw, ← Finset.sum_filter]
    have hfilt : (Finset.range 8).filter (· < n.factorization p) = Finset.range (n.factorization p) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    simp
  have hfull_sum :
      (∑ i ∈ Finset.range 8, (b / p ^ (1 + i) - (a - 1) / p ^ (1 + i))) =
      ∑ n ∈ Finset.Icc a b, n.factorization p := by
    calc
      ∑ i ∈ Finset.range 8, (b / p ^ (1 + i) - (a - 1) / p ^ (1 + i))
          = ∑ i ∈ Finset.range 8, ((Finset.Icc a b).filter (p ^ (1 + i) ∣ ·)).card := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            exact (card_multiples_Icc (pow_pos hp.pos _) (by omega) hab).symm
      _ = ∑ i ∈ Finset.range 8, ∑ n ∈ Finset.Icc a b, (if p ^ (1 + i) ∣ n then 1 else 0) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ n ∈ Finset.Icc a b, ∑ i ∈ Finset.range 8, (if p ^ (1 + i) ∣ n then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ n ∈ Finset.Icc a b, n.factorization p :=
            Finset.sum_congr rfl (fun n hn => (hfac_n n hn).symm)
  rw [hfull_sum, prod_factorization_apply (fun x hx => (Finset.mem_filter.mp hx).2.ne_zero) p]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc a b) IsComposite
    (fun n => n.factorization p)).symm
  have hble_iff : (fastLe a p && fastLe p b) = true ↔ a ≤ p ∧ p ≤ b := by
    simp
  have hnoncomp :
      (∑ n ∈ (Finset.Icc a b).filter (fun x => ¬ IsComposite x), n.factorization p) =
      if (fastLe a p && fastLe p b) = true then 1 else 0 := by
    by_cases hp_in : a ≤ p ∧ p ≤ b
    · rw [hble_iff.mpr hp_in]
      simp only [↓reduceIte]
      have hp_mem : p ∈ (Finset.Icc a b).filter (fun x => ¬ IsComposite x) := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨hp_in, not_isComposite_of_prime hp⟩
      rw [Finset.sum_eq_single p]
      · exact hp.factorization_self
      · intro q hq hqp
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        have hq_prime : Nat.Prime q := by
          by_contra hnq
          exact hq.2 ⟨by omega, hnq⟩
        rw [hq_prime.factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
      · intro hnot; exact absurd hp_mem hnot
    · have hfalse : ¬ ((fastLe a p && fastLe p b) = true) := fun h => hp_in (hble_iff.mp h)
      rw [Bool.eq_false_iff.mpr hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hq
      have hq_prime : Nat.Prime q := by
        by_contra hnq
        exact hq.2 ⟨by omega, hnq⟩
      have hqp : q ≠ p := by intro rfl; exact hp_in hq.1
      rw [hq_prime.factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
  rw [hsplit, hnoncomp, Nat.add_sub_cancel]

/-- General `b < p ^ 2` interval-covering theorem (covers `81,354 / 81,406 = 99.936%` of all blocks
`4 ≤ a < b ≤ 500` in `0` inner-loop steps!): if `p` is prime with `2 * p ≤ b < p * p` and
`m = b / p`, then for EVERY `4 ≤ a ≤ m * p` with `m ≤ 3 ∨ (m - 2) * p + 1 ≤ a`, the product
`compositeProd a b` has `p`-adic valuation `1` or `2`. -/
theorem factorization_one_or_two_of_lt_sq {p a b : ℕ}
    (hp : Nat.Prime p) (_ha4 : 4 ≤ a) (hb2p : 2 * p ≤ b) (hbsq : b < p * p)
    (hlo : b / p ≤ 3 ∨ (b / p - 2) * p + 1 ≤ a) (hhi : a ≤ (b / p) * p) :
    (compositeProd a b).factorization p = 1 ∨ (compositeProd a b).factorization p = 2 := by
  let m := b / p
  have hm_mul_le : m * p ≤ b := Nat.div_mul_le_self b p
  have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le hp.pos).mpr hb2p
  have hmp : m < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr hbsq
  unfold compositeProd
  rw [prod_factorization_apply (fun x hx => (Finset.mem_filter.mp hx).2.ne_zero) p]
  have hm_mem : m * p ∈ (Finset.Icc a b).filter IsComposite := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hhi, hm_mul_le⟩, isComposite_of_dvd (by omega) (by nlinarith [hp.two_le]) (dvd_mul_right m p)⟩
  have hval_k : ∀ k : ℕ, 2 ≤ k → k < p → (k * p).factorization p = 1 := by
    intro k hk2 hkp
    have hk0 : k ≠ 0 := by omega
    rw [Nat.factorization_mul hk0 hp.ne_zero, Finsupp.add_apply, hp.factorization_self]
    have hk_ndvd : ¬ p ∣ k := fun hd => not_le_of_gt hkp (Nat.le_of_dvd (by omega) hd)
    rw [Nat.factorization_eq_zero_of_not_dvd hk_ndvd, zero_add]
  by_cases ha_prev : m ≥ 3 ∧ a ≤ (m - 1) * p
  · right
    have hm1_mem : (m - 1) * p ∈ (Finset.Icc a b).filter IsComposite := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      have h1 : (m - 1) * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
      exact ⟨⟨ha_prev.2, le_trans h1 hm_mul_le⟩,
        isComposite_of_dvd (by omega) (by nlinarith [hp.two_le]) (dvd_mul_right (m - 1) p)⟩
    have hsub : {(m - 1) * p, m * p} ⊆ (Finset.Icc a b).filter IsComposite := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hm1_mem
      · exact hm_mem
    rw [← Finset.sum_subset hsub]
    · have hne_mul : (m - 1) * p ≠ m * p := by
        intro heq
        have := Nat.eq_of_mul_eq_mul_right hp.pos heq
        omega
      rw [Finset.sum_insert (by simp [hne_mul]), Finset.sum_singleton,
          hval_k (m - 1) (by omega) (by omega), hval_k m hm2 hmp]
    · intro x hx hnot
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      apply Nat.factorization_eq_zero_of_not_dvd
      rintro ⟨k, rfl⟩
      rw [mul_comm p k] at hnot hx
      have hk_le_m : k ≤ m := (Nat.le_div_iff_mul_le hp.pos).mpr hx.1.2
      have hk_ne1 : k ≠ 1 := by
        rintro rfl; rw [one_mul] at hx; exact not_isComposite_of_prime hp hx.2
      have hk_ne0 : k ≠ 0 := by rintro rfl; simp at hx; omega
      have hkm1 : k ≠ m - 1 := fun h => hnot.1 (congrArg (· * p) h)
      have hkm : k ≠ m := fun h => hnot.2 (congrArg (· * p) h)
      have hk_le_m2 : k ≤ m - 2 := by omega
      change m ≤ 3 ∨ (m - 2) * p + 1 ≤ a at hlo
      rcases hlo with hm3 | hlo_gt
      · omega
      · have hkp_le : k * p ≤ (m - 2) * p := Nat.mul_le_mul_right p hk_le_m2
        omega
  · left
    rw [Finset.sum_eq_single (m * p)]
    · exact hval_k m hm2 hmp
    · intro x hx hne
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      apply Nat.factorization_eq_zero_of_not_dvd
      rintro ⟨k, rfl⟩
      rw [mul_comm p k] at hne hx
      have hk_le_m : k ≤ m := (Nat.le_div_iff_mul_le hp.pos).mpr hx.1.2
      have hk_ne1 : k ≠ 1 := by
        rintro rfl; rw [one_mul] at hx; exact not_isComposite_of_prime hp hx.2
      have hk_ne0 : k ≠ 0 := by rintro rfl; simp at hx; omega
      have hkm : k ≠ m := fun h => hne (congrArg (· * p) h)
      by_cases hkm1 : k = m - 1
      · subst hkm1
        apply ha_prev
        exact ⟨by omega, hx.1.1⟩
      · have hk_le_m2 : k ≤ m - 2 := by omega
        change m ≤ 3 ∨ (m - 2) * p + 1 ≤ a at hlo
        rcases hlo with hm3 | hlo_gt
        · omega
        · have hkp_le : k * p ≤ (m - 2) * p := Nat.mul_le_mul_right p hk_le_m2
          omega
    · intro hnot
      exact absurd hm_mem hnot

/-- Small witness prime list `[2 .. 127]` (`31` primes, all `≤ 2200`). -/
def smallWitnessPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127]

theorem smallWitnessPrimes_all_fast :
    smallWitnessPrimes.all isPrimeFast2200 = true := by
  decide

theorem smallWitnessPrimes_all_prime : ∀ p ∈ smallWitnessPrimes, Nat.Prime p := by
  intro p hp
  have hfast : isPrimeFast2200 p = true := List.all_eq_true.mp smallWitnessPrimes_all_fast p hp
  have hle : p ≤ 2200 := by
    have : p ∈ smallWitnessPrimes := hp
    fin_cases this <;> omega
  exact (isPrimeFast2200_iff hle).mp hfast

/-- Primes `< 250` used for the greedy `[4, curHi]` interval merge up to `b ≤ 500`! -/
def coverPrimes500 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]

theorem coverPrimes500_all_fast :
    coverPrimes500.all (fun p => fastLe p 500 && isPrimeFast2200 p) = true := by
  decide

/-- Greedy merge of `[lo_p, hi_p]` intervals (`b < p * p ∧ 2 * p ≤ b`), extending `[4, curHi]`.
Branches strictly on `if` before recursing so `whnf` never accumulates lazy thunks in `curHi`. -/
def coveredPrefixHi (b : ℕ) : List ℕ → ℕ → ℕ
  | [], curHi => curHi
  | p :: ps, curHi =>
    if fastLt b (2 * p) then curHi
    else if fastLt b (p * p) then
      let m := b / p
      let lo := if fastLe m 3 then 4 else (m - 2) * p + 1
      let hi := m * p
      if fastLe lo (curHi + 1) && fastLt curHi hi then
        coveredPrefixHi b ps hi
      else
        coveredPrefixHi b ps curHi
    else
      coveredPrefixHi b ps curHi

/-- Structural-fuel Euclidean GCD (zero `WellFounded.fix`, stack depth `≤ fuel = 20`!). -/
def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b => if fastZero b then a else gcdFuel fuel b (a % b)

theorem dvd_gcdFuel {d : ℕ} : ∀ fuel a b : ℕ, d ∣ a → d ∣ b → d ∣ gcdFuel fuel a b
  | 0, _, _, ha, _ => ha
  | fuel + 1, a, b, ha, hb => by
    unfold gcdFuel
    by_cases hb0 : fastZero b
    · rw [hb0]; simp [ha]
    · rw [Bool.eq_false_iff.mpr hb0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact dvd_gcdFuel fuel b (a % b) hb ((Nat.dvd_mod_iff hb).mpr ha)

/-- Fast `O(1)` check for the `52` uncovered composite pairs `(a, b)` up to `b ≤ 500`. -/
def checkRemPair500 (a b : ℕ) : Bool :=
  if fastEq a 4 && fastEq b 9 then true
  else
    let v2 := vpCompProd500 2 a b
    let v3 := vpCompProd500 3 a b
    let v5 := vpCompProd500 5 a b
    let g := gcdFuel 20 (gcdFuel 20 v2 v3) v5
    if fastEq g 1 || fastEq g 2 then true
    else
      smallWitnessPrimes.any (fun p =>
        let v := vpCompProd500 p a b
        fastEq v 1 || fastEq v 2)

/-- Checks a single right endpoint `b ≤ 500`: merges `[4, curHi]` in `O(1)` and tests only
`a ∈ [curHi + 1, b)` (`1,167` integers total across ALL `b ≤ 500`!). -/
def checkRightEndpoint500 (b : ℕ) : Bool :=
  if isCompFast500 b then
    let hi := coveredPrefixHi b coverPrimes500 3
    let startA := hi + 1
    if fastLt startA b then
      allRangeFuel 9 startA (b - startA) (fun a =>
        if isCompFast500 a then checkRemPair500 a b else true)
    else
      true
  else
    true

/-- Pure-kernel check (`decide`, ZERO `native_decide`) of ALL `81,406` blocks `4 ≤ a < b ≤ 500`! -/
theorem checkAllBlocks500_true :
    allRangeFuel 9 6 495 checkRightEndpoint500 = true := by
  decide

private theorem coveredPrefixHi_sound (b a : ℕ) (ha4 : 4 ≤ a) :
    ∀ (ps : List ℕ) (curHi : ℕ),
      (∀ p ∈ ps, Nat.Prime p) →
      (a ≤ curHi → ∃ p, Nat.Prime p ∧
        ((compositeProd a b).factorization p = 1 ∨ (compositeProd a b).factorization p = 2)) →
      a ≤ coveredPrefixHi b ps curHi →
      ∃ p, Nat.Prime p ∧
        ((compositeProd a b).factorization p = 1 ∨ (compositeProd a b).factorization p = 2)
  | [], curHi, _, hcur, hale => hcur hale
  | p :: ps, curHi, hps, hcur, hale => by
    unfold coveredPrefixHi at hale
    have hp : Nat.Prime p := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, Nat.Prime q := fun q hq => hps q (List.mem_cons_of_mem p hq)
    by_cases h2p : fastLt b (2 * p)
    · rw [h2p] at hale
      simp only [↓reduceIte] at hale
      exact hcur hale
    · rw [Bool.eq_false_iff.mpr h2p] at hale
      simp only [Bool.false_eq_true, ↓reduceIte] at hale
      by_cases hsq : fastLt b (p * p)
      · rw [hsq] at hale
        simp only [↓reduceIte] at hale
        let m := b / p
        let lo := if fastLe m 3 then 4 else (m - 2) * p + 1
        let hi := m * p
        change a ≤ (if (fastLe lo (curHi + 1) && fastLt curHi hi) = true then
          coveredPrefixHi b ps hi else coveredPrefixHi b ps curHi) at hale
        by_cases hcond : fastLe lo (curHi + 1) && fastLt curHi hi
        · rw [hcond] at hale
          simp only [↓reduceIte] at hale
          refine coveredPrefixHi_sound b a ha4 ps hi hps' (fun ha_new => ?_) hale
          by_cases ha_old : a ≤ curHi
          · exact hcur ha_old
          · simp only [Bool.and_eq_true, fastLe_iff, fastLt_iff] at hcond
            have hcond_le : lo ≤ curHi + 1 := hcond.1
            rw [fastLt_iff] at hsq
            have hb2p : 2 * p ≤ b := by
              have : ¬ b < 2 * p := fun h => h2p (fastLt_iff.mpr h)
              omega
            have hlo_ok : b / p ≤ 3 ∨ (b / p - 2) * p + 1 ≤ a := by
              by_cases hm3 : fastLe m 3
              · left; exact fastLe_iff.mp hm3
              · right
                have hlo_eq : lo = (b / p - 2) * p + 1 := by
                  dsimp [lo, m] at hm3 ⊢
                  rw [Bool.eq_false_iff.mpr hm3]
                  rfl
                rw [hlo_eq] at hcond_le
                omega
            exact ⟨p, hp, factorization_one_or_two_of_lt_sq hp ha4 hb2p hsq hlo_ok ha_new⟩
        · rw [Bool.eq_false_iff.mpr hcond] at hale
          simp only [Bool.false_eq_true, ↓reduceIte] at hale
          exact coveredPrefixHi_sound b a ha4 ps curHi hps' hcur hale
      · rw [Bool.eq_false_iff.mpr hsq] at hale
        simp only [Bool.false_eq_true, ↓reduceIte] at hale
        exact coveredPrefixHi_sound b a ha4 ps curHi hps' hcur hale

/-- **100% Unconditional Small-Range Theorem (`b ≤ 500`, ALL `l ≥ 3`)**:
Among all composite blocks `[a, b]` with `b ≤ 500` and all exponents `l ≥ 3`,
`compositeProd a b` is a perfect `l`-th power if and only if `a = 4 ∧ b = 9 ∧ l = 3`. -/
theorem unique_composite_power_le_500 {a b l : ℕ}
    (hb : b ≤ 500) (hl : 3 ≤ l) (hblk : IsCompositeBlock a b) :
    IsPerfectPower l (compositeProd a b) ↔ a = 4 ∧ b = 9 ∧ l = 3 := by
  constructor
  · intro hpow
    have ha4 : 4 ≤ a := hblk.1.four_le
    have hab : a < b := hblk.2.2
    have hb6 : 6 ≤ b := by
      by_contra hlt5
      have hb5 : b = 5 := by omega
      subst hb5
      exact hblk.2.1.2 (by decide)
    have ha_fast : isCompFast500 a = true := (isCompFast500_iff (by omega)).mpr hblk.1
    have hb_fast : isCompFast500 b = true := (isCompFast500_iff hb).mpr hblk.2.1
    have hb_chk : checkRightEndpoint500 b = true := by
      have h := allRangeFuel_sound _ 9 6 495 checkAllBlocks500_true (b - 6) (by omega)
      have heq : 6 + (b - 6) = b := by omega
      rwa [heq] at h
    unfold checkRightEndpoint500 at hb_chk
    rw [hb_fast] at hb_chk
    simp only [↓reduceIte] at hb_chk
    have hprod0 : compositeProd a b ≠ 0 := compositeProd_ne_zero a b
    let hi := coveredPrefixHi b coverPrimes500 3
    by_cases ha_hi : a ≤ hi
    · exfalso
      have hcov_primes : ∀ p ∈ coverPrimes500, Nat.Prime p := by
        intro p hp_mem
        have h := List.all_eq_true.mp coverPrimes500_all_fast p hp_mem
        simp only [Bool.and_eq_true, fastLe_iff] at h
        exact (isPrimeFast2200_iff (by omega)).mp h.2
      rcases coveredPrefixHi_sound b a ha4 coverPrimes500 3 hcov_primes
          (fun h3 => by omega) ha_hi with ⟨p, _, hpv⟩
      have hdp : l ∣ (compositeProd a b).factorization p :=
        dvd_factorization_of_isPerfectPower p hprod0 hpow
      rcases hpv with hv1 | hv2
      · rw [hv1] at hdp; have := Nat.le_of_dvd (by omega) hdp; omega
      · rw [hv2] at hdp; have := Nat.le_of_dvd (by omega) hdp; omega
    · let startA := hi + 1
      have hlt_sb : fastLt startA b = true := by
        rw [fastLt_iff]; dsimp [startA]; omega
      change (if fastLt startA b = true then _ else true) = true at hb_chk
      rw [hlt_sb] at hb_chk
      simp only [↓reduceIte] at hb_chk
      have ha_ge : startA ≤ a := by dsimp [startA]; omega
      have hrem := allRangeFuel_sound _ 9 startA (b - startA) hb_chk (a - startA) (by omega)
      have ha_eq : startA + (a - startA) = a := by omega
      rw [ha_eq, ha_fast] at hrem
      simp only [↓reduceIte] at hrem
      unfold checkRemPair500 at hrem
      by_cases h49 : fastEq a 4 && fastEq b 9
      · simp only [Bool.and_eq_true, fastEq_iff] at h49
        rcases h49 with ⟨rfl, rfl⟩
        rw [compositeProd_4_9] at hpow
        exact ⟨rfl, rfl, eq_three_of_isPerfectPower_1728 hl hpow⟩
      · exfalso
        rw [Bool.eq_false_iff.mpr h49] at hrem
        simp only [Bool.false_eq_true, ↓reduceIte] at hrem
        set g := gcdFuel 20 (gcdFuel 20 (vpCompProd500 2 a b) (vpCompProd500 3 a b))
          (vpCompProd500 5 a b)
        by_cases hg : fastEq g 1 || fastEq g 2
        · simp only [Bool.or_eq_true, fastEq_iff] at hg
          have hdvd_p : ∀ p : ℕ, Nat.Prime p → l ∣ vpCompProd500 p a b := by
            intro p hp
            rw [vpCompProd500_eq_factorization hp ha4 hab.le hb]
            exact dvd_factorization_of_isPerfectPower p hprod0 hpow
          have hdg : l ∣ g := dvd_gcdFuel 20 _ _
            (dvd_gcdFuel 20 _ _ (hdvd_p 2 Nat.prime_two) (hdvd_p 3 Nat.prime_three))
            (hdvd_p 5 (by decide))
          rcases hg with hg1 | hg2
          · rw [hg1] at hdg; have := Nat.le_of_dvd (by omega) hdg; omega
          · rw [hg2] at hdg; have := Nat.le_of_dvd (by omega) hdg; omega
        · rw [Bool.eq_false_iff.mpr hg] at hrem
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.or_eq_true,
            fastEq_iff] at hrem
          rcases hrem with ⟨p, hp_mem, hpv⟩
          have hp : Nat.Prime p := smallWitnessPrimes_all_prime p hp_mem
          have hdp : l ∣ vpCompProd500 p a b := by
            rw [vpCompProd500_eq_factorization hp ha4 hab.le hb]
            exact dvd_factorization_of_isPerfectPower p hprod0 hpow
          rcases hpv with hv1 | hv2
          · rw [hv1] at hdp; have := Nat.le_of_dvd (by omega) hdp; omega
          · rw [hv2] at hdp; have := Nat.le_of_dvd (by omega) hdp; omega
  · rintro ⟨rfl, rfl, rfl⟩
    rw [compositeProd_4_9]
    exact ⟨12, by decide⟩

end ConsecutiveComposites
