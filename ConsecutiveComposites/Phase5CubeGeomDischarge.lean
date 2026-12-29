module

public import ConsecutiveComposites.Phase5CubeCountDischarge
public import ConsecutiveComposites.Phase5GeomCertA
public import ConsecutiveComposites.Phase5GeomCertB
public import ConsecutiveComposites.Phase5GeomCertC
public import ConsecutiveComposites.Phase5GeomCertD

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Phase-5 Pure-Kernel `geom_opt` Discharge (`Phase5CubeGeomDischarge.lean`)

100% pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only):
1. O(1) 4-bit-table `pc64` popcount over `Nat` bitmasks (`pc64_eq_card`).
2. Reverse symmetry (`i ↦ k - 1 - i`) of `CubeGeomVecFeasible k r`.
3. Pure-kernel branch-and-bound DFS `geomOptRun k` with ALL 4 exact pruning rules
   (Rule 1: `Unow + sufG`, Rule 2: `Qcap`, Rule 3: `geomF nu_lb`, Rule 4: exact `lb2` convexity
   via the identity `2 * x + (nu - x)^2 = (nu - 1 - x)^2 + 2 * nu - 1`) + reverse symmetry!
4. Complete pure-kernel discharge of `geom.c`:
   - `cubeGeom_infeasible_24_to_54` proves `∀ k, 24 ≤ k → k ≤ 54 → ¬ CubeGeomFeasible k` using
     `geomVerifyK_infeasible`. The certificate definitions in `Phase5GeomCertA` through
     `Phase5GeomCertD` contain 18,938 `GeomCert` constructor occurrences.
   - `geomOptRun_sound`: for `6 ≤ k ≤ 23`, every `CubeGeomVecFeasible` residue vector (or its
     reverse) lies in `geomOptRun k` (4,491 total nodes -> 102 symmetric / 204 raw survivors!).
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. O(1) Pure-Kernel 64-Bit Popcount (`pc64`) & Bitmask Helpers -/

def pc4 (n : ℕ) : ℕ :=
  match n with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 3 | 14 => 3 | _ => 4

def pc8 (n : ℕ) : ℕ := pc4 (n &&& 15) + pc4 (n >>> 4)
def pc16 (n : ℕ) : ℕ := pc8 (n &&& 255) + pc8 (n >>> 8)
def pc32 (n : ℕ) : ℕ := pc16 (n &&& 65535) + pc16 (n >>> 16)
def pc64 (n : ℕ) : ℕ := pc32 (n &&& 4294967295) + pc32 (n >>> 32)

private theorem pc4_spec : ∀ n < 16, pc4 n = ((Finset.range 4).filter (fun i => n.testBit i)).card := by
  decide

private theorem card_range_testBit_split (m n x : ℕ) :
    ((Finset.range (m + n)).filter (fun i => x.testBit i)).card =
    ((Finset.range m).filter (fun i => (x &&& (2 ^ m - 1)).testBit i)).card +
    ((Finset.range n).filter (fun i => (x >>> m).testBit i)).card := by
  let L := (Finset.range m).filter (fun i => x.testBit i)
  let R := ((Finset.range n).filter (fun j => (x >>> m).testBit j)).image (m + ·)
  have hpart : (Finset.range (m + n)).filter (fun i => x.testBit i) = L ∪ R := by
    ext i
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, hbit⟩
      by_cases hm : i < m
      · exact Or.inl ⟨hm, hbit⟩
      · right
        refine ⟨i - m, ⟨by omega, ?_⟩, by omega⟩
        rw [Nat.testBit_shiftRight, show m + (i - m) = i by omega]; exact hbit
    · rintro (⟨hm, hbit⟩ | ⟨j, ⟨hj, hbit⟩, rfl⟩)
      · exact ⟨by omega, hbit⟩
      · rw [Nat.testBit_shiftRight] at hbit; exact ⟨by omega, hbit⟩
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro i hL hR
    have hm := Finset.mem_range.mp (Finset.mem_filter.mp hL).1
    rcases Finset.mem_image.mp hR with ⟨j, _, rfl⟩
    omega
  have hL_eq : L = (Finset.range m).filter (fun i => (x &&& (2 ^ m - 1)).testBit i) := by
    ext i; simp only [L, Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨hi, hb⟩
    · refine ⟨hi, ?_⟩
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]; exact hb
    · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true] at hb
      exact ⟨hi, hb⟩
  rw [hpart, Finset.card_union_of_disjoint hdisj, hL_eq,
    Finset.card_image_of_injective _ (add_right_injective m)]

private theorem pc8_spec (n : ℕ) (hn : n < 2 ^ 8) :
    pc8 n = ((Finset.range 8).filter (fun i => n.testBit i)).card := by
  unfold pc8
  have hmask : (15 : ℕ) = 2 ^ 4 - 1 := by norm_num
  have h1 : n &&& 15 < 16 := by
    have : n &&& 15 = n % 16 := by rw [hmask]; exact Nat.and_two_pow_sub_one_eq_mod n 4
    omega
  have h2 : n >>> 4 < 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [pc4_spec _ h1, pc4_spec _ h2, hmask]
  exact (card_range_testBit_split 4 4 n).symm

private theorem pc16_spec (n : ℕ) (hn : n < 2 ^ 16) :
    pc16 n = ((Finset.range 16).filter (fun i => n.testBit i)).card := by
  unfold pc16
  have hmask : (255 : ℕ) = 2 ^ 8 - 1 := by norm_num
  have h1 : n &&& 255 < 2 ^ 8 := by
    have : n &&& 255 = n % 2 ^ 8 := by rw [hmask]; exact Nat.and_two_pow_sub_one_eq_mod n 8
    omega
  have h2 : n >>> 8 < 2 ^ 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [pc8_spec _ h1, pc8_spec _ h2, hmask]
  exact (card_range_testBit_split 8 8 n).symm

private theorem pc32_spec (n : ℕ) (hn : n < 2 ^ 32) :
    pc32 n = ((Finset.range 32).filter (fun i => n.testBit i)).card := by
  unfold pc32
  have hmask : (65535 : ℕ) = 2 ^ 16 - 1 := by norm_num
  have h1 : n &&& 65535 < 2 ^ 16 := by
    have : n &&& 65535 = n % 2 ^ 16 := by rw [hmask]; exact Nat.and_two_pow_sub_one_eq_mod n 16
    omega
  have h2 : n >>> 16 < 2 ^ 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [pc16_spec _ h1, pc16_spec _ h2, hmask]
  exact (card_range_testBit_split 16 16 n).symm

theorem pc64_eq_card {k x : ℕ} (hk : k ≤ 64) (hx : x < 2 ^ k) :
    pc64 x = ((Finset.range k).filter (fun i => x.testBit i)).card := by
  have hx64 : x < 2 ^ 64 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk)
  have h64 : pc64 x = ((Finset.range 64).filter (fun i => x.testBit i)).card := by
    unfold pc64
    have hmask : (4294967295 : ℕ) = 2 ^ 32 - 1 := by norm_num
    have h1 : x &&& 4294967295 < 2 ^ 32 := by
      have : x &&& 4294967295 = x % 2 ^ 32 := by
        rw [hmask]; exact Nat.and_two_pow_sub_one_eq_mod x 32
      omega
    have h2 : x >>> 32 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [pc32_spec _ h1, pc32_spec _ h2, hmask]
    exact (card_range_testBit_split 32 32 x).symm
  rw [h64]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hb⟩
    refine ⟨?_, hb⟩
    by_contra hge
    have hfalse : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hfalse] at hb; simp at hb
  · rintro ⟨hik, hb⟩; exact ⟨by omega, hb⟩

/-- Mask difference `a \ b` inside `[0, k)` using `full = 2 ^ k - 1`. -/
def maskDiff (full a b : ℕ) : ℕ := a &&& (full ^^^ b)

private theorem maskDiff_lt {k a b : ℕ} (ha : a < 2 ^ k) : maskDiff (2 ^ k - 1) a b < 2 ^ k := by
  unfold maskDiff
  exact lt_of_le_of_lt Nat.and_le_left ha

private theorem maskDiff_testBit {k a b i : ℕ} (hi : i < k) :
    (maskDiff (2 ^ k - 1) a b).testBit i = (a.testBit i && !b.testBit i) := by
  unfold maskDiff
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor]

private theorem lor_lt_two_pow {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a ||| b < 2 ^ k :=
  Nat.or_lt_two_pow ha hb

private theorem land_lt_two_pow {k a b : ℕ} (ha : a < 2 ^ k) :
    a &&& b < 2 ^ k :=
  lt_of_le_of_lt Nat.and_le_left ha

/-! ## 2. Reverse Symmetry (`i ↦ k - 1 - i`) of `CubeGeomVecFeasible` -/

/-- Reverse residue under `i ↦ k - 1 - i`. -/
def revRes (k p r : ℕ) : ℕ := (k - 1 + p - r % p) % p

theorem revRes_lt {k p r : ℕ} (hp : 0 < p) : revRes k p r < p :=
  Nat.mod_lt _ hp

theorem revRes_mod_iff {k p r i : ℕ} (hp : 0 < p) (hi : i < k) :
    (k - 1 - i) % p = revRes k p r % p ↔ i % p = r % p := by
  unfold revRes
  rw [Nat.mod_mod]
  have hrlt : r % p < p := Nat.mod_lt r hp
  have hilt : i % p < p := Nat.mod_lt i hp
  have h1 : (k - 1 - i) + i = k - 1 := by omega
  constructor
  · intro h
    have hsum : ((k - 1 - i) + r % p) % p = (k - 1 + p) % p := by
      rw [Nat.add_mod, h, ← Nat.add_mod, show k - 1 + p - r % p + r % p = k - 1 + p by omega]
    have hsum2 : ((k - 1 - i) + i % p) % p = (k - 1) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1]
    rw [Nat.add_mod_right] at hsum
    have hdiff : ((k - 1 - i) % p + r % p) % p = ((k - 1 - i) % p + i % p) % p := by
      rw [Nat.add_mod, Nat.mod_mod] at hsum hsum2
      rw [hsum, hsum2]
    -- Both r % p and i % p are < p and have same sum mod p with a!
    set a := (k - 1 - i) % p
    have halt : a < p := Nat.mod_lt _ hp
    by_cases hc1 : a + r % p < p <;> by_cases hc2 : a + i % p < p
    · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hdiff; omega
    · rw [Nat.mod_eq_of_lt hc1, show (a + i % p) % p = a + i % p - p by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hdiff; omega
    · rw [Nat.mod_eq_of_lt hc2, show (a + r % p) % p = a + r % p - p by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hdiff; omega
    · rw [show (a + r % p) % p = a + r % p - p by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
        show (a + i % p) % p = a + i % p - p by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hdiff; omega
  · intro h
    have heq : (k - 1 - i) + i % p + (p - r % p) = (k - 1 - i) + p := by omega
    have h2 : ((k - 1 - i) + i) % p = (k - 1) % p := by rw [h1]
    have h3 : ((k - 1 - i) + p) % p = (k - 1 + p - r % p) % p := by
      have hL : (k - 1 - i) + p = (k - 1 - i) + i % p + (p - r % p) := by omega
      rw [hL, Nat.add_mod, Nat.add_mod (k - 1 - i), Nat.mod_mod, ← Nat.add_mod (k - 1 - i) i, h1,
        ← Nat.add_mod, show k - 1 + (p - r % p) = k - 1 + p - r % p by omega]
    rwa [Nat.add_mod_right] at h3

theorem revRes_invol {k p r : ℕ} (hp : 0 < p) (hr : r < p) :
    revRes k p (revRes k p r) = r := by
  unfold revRes
  rw [Nat.mod_eq_of_lt hr, Nat.mod_mod]
  have hmod : ((k - 1 + p - r) % p + r) % p = (k - 1) % p := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k - 1 + p - r + r = k - 1 + p by omega,
      Nat.add_mod_right]
  set s := (k - 1 + p - r) % p
  have hslt : s < p := Nat.mod_lt _ hp
  have heq : (k - 1 + p - s) % p = ((k - 1) % p + (p - s)) % p := by
    rw [show k - 1 + p - s = (k - 1) + (p - s) by omega,
      Nat.add_mod (k - 1) (p - s), Nat.add_mod ((k - 1) % p) (p - s), Nat.mod_mod]
  rw [heq, ← hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s + r + (p - s) = r + p by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- Reverse symmetry of `CubeGeomVecFeasible k`. -/
theorem cubeGeomVec_rev {k : ℕ} (hk : 4 ≤ k) {r : primesBelowFinset k → ℕ}
    (hr : CubeGeomVecFeasible k r) :
    CubeGeomVecFeasible k (fun p => revRes k p.1 (r p)) := by
  classical
  rcases hr with ⟨e, he1, heU, heE, hS_all⟩
  let r' : primesBelowFinset k → ℕ := fun p => revRes k p.1 (r p)
  let cov := (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1)
  let cov' := (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r' p % p.1)
  have hcov_iff : ∀ i < k, (k - 1 - i ∈ cov' ↔ i ∈ cov) := by
    intro i hi
    simp only [cov, cov', r', Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, p, hp⟩
      exact ⟨hi, p, (revRes_mod_iff (mem_primesBelowFinset.mp p.2).2.pos hi).mp hp⟩
    · rintro ⟨_, p, hp⟩
      exact ⟨by omega, p, (revRes_mod_iff (mem_primesBelowFinset.mp p.2).2.pos hi).mpr hp⟩
  have hU_eq : ((Finset.Icc 1 (k - 2)).filter (fun i => i ∉ cov')).card =
      ((Finset.Icc 1 (k - 2)).filter (fun i => i ∉ cov)).card := by
    refine Finset.card_bij (fun i _ => k - 1 - i) ?_ (fun i1 h1 i2 h2 heq => ?_) ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hI, hnc⟩
      have hIb := Finset.mem_Icc.mp hI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hc => hnc ?_⟩
      have := (hcov_iff (k - 1 - i) (by omega)).mpr hc
      rwa [show k - 1 - (k - 1 - i) = i by omega] at this
    · have h1b := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
      have h2b := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1
      omega
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hI, hnc⟩
      have hIb := Finset.mem_Icc.mp hI
      refine ⟨k - 1 - j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hc => hnc ?_⟩, by omega⟩
      exact (hcov_iff j (by omega)).mp hc
  have hE_eq : (({0, k - 1} : Finset ℕ).filter (fun i => i ∉ cov')).card =
      (({0, k - 1} : Finset ℕ).filter (fun i => i ∉ cov)).card := by
    refine Finset.card_bij (fun i _ => k - 1 - i) ?_ (fun i1 h1 i2 h2 heq => ?_) ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hE, hnc⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      refine Finset.mem_filter.mpr ⟨by rcases hE with rfl | rfl <;> simp, fun hc => hnc ?_⟩
      have hilt : k - 1 - i < k := by rcases hE with rfl | rfl <;> omega
      have := (hcov_iff (k - 1 - i) hilt).mpr hc
      rwa [show k - 1 - (k - 1 - i) = i by rcases hE with rfl | rfl <;> omega] at this
    · have h1b := (Finset.mem_filter.mp h1).1; have h2b := (Finset.mem_filter.mp h2).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1b h2b
      rcases h1b with rfl | rfl <;> rcases h2b with rfl | rfl <;> omega
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hE, hnc⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      refine ⟨k - 1 - j, Finset.mem_filter.mpr ⟨by rcases hE with rfl | rfl <;> simp, fun hc => hnc ?_⟩,
        by rcases hE with rfl | rfl <;> omega⟩
      exact (hcov_iff j (by rcases hE with rfl | rfl <;> omega)).mp hc
  refine ⟨e, he1, by rw [hU_eq]; exact heU, by rw [hE_eq]; exact heE, fun S hS => ?_⟩
  have horig := hS_all S hS
  dsimp only at horig ⊢
  let O := primesBelowFinset k \ S
  have hNp_eq : ∀ p : primesBelowFinset k,
      ((Finset.range k).filter (fun i => i % p.1 = r' p % p.1)).card =
      ((Finset.range k).filter (fun i => i % p.1 = r p % p.1)).card := by
    intro p
    have hp_pos := (mem_primesBelowFinset.mp p.2).2.pos
    refine Finset.card_bij (fun i _ => k - 1 - i) ?_ (fun i1 h1 i2 h2 heq => ?_) ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hm⟩
      rw [Finset.mem_range] at hir
      have hki : k - 1 - i < k := by omega
      have hinv : k - 1 - (k - 1 - i) = i := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki, ?_⟩
      exact (revRes_mod_iff hp_pos hki).mp (by rwa [hinv])
    · have h1r := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have h2r := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
      omega
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjr, hm⟩
      rw [Finset.mem_range] at hjr
      exact ⟨k - 1 - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        (revRes_mod_iff hp_pos hjr).mpr hm⟩, by omega⟩
  have hH_eq : (∑ p ∈ O, ((if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r' ⟨p, hp⟩ % p)).card else 0) % 3 = 1
        then (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r' ⟨p, hp⟩ % p)).card else 0) - 1
        else (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r' ⟨p, hp⟩ % p)).card else 0) : ℕ) : ℤ)) =
      (∑ p ∈ O, ((if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
        then (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
        else (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl (fun p hpO => ?_)
    have hpm := (Finset.mem_sdiff.mp hpO).1
    simp only [dite_eq_left hpm, hNp_eq ⟨p, hpm⟩]
  have hnPlus_eq : (O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r' ⟨p, hp⟩ % p)).card else 0) % 3 = 1
        then (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r' ⟨p, hp⟩ % p)).card else 0) - 1
        else (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r' ⟨p, hp⟩ % p)).card else 0)))).card =
      (O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
        then (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
        else (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card := by
    apply congrArg Finset.card; ext p; simp only [Finset.mem_filter]
    refine and_congr_right (fun hpO => ?_)
    have hpm := (Finset.mem_sdiff.mp hpO).1
    simp only [dite_eq_left hpm, hNp_eq ⟨p, hpm⟩]
  have hnu_eq : ((Finset.range k).filter (fun i =>
        (∃ p : primesBelowFinset k, p.1 ∈ S ∧ i % p.1 = r' p % p.1) ∧
        (∀ p : primesBelowFinset k, p.1 ∈ O → i % p.1 ≠ r' p % p.1))).card =
      ((Finset.range k).filter (fun i =>
        (∃ p : primesBelowFinset k, p.1 ∈ S ∧ i % p.1 = r p % p.1) ∧
        (∀ p : primesBelowFinset k, p.1 ∈ O → i % p.1 ≠ r p % p.1))).card := by
    refine Finset.card_bij (fun i _ => k - 1 - i) ?_ (fun i1 h1 i2 h2 heq => ?_) ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, ⟨p, hpS, hmp⟩, hall⟩
      rw [Finset.mem_range] at hir
      have hki : k - 1 - i < k := by omega
      have hinv : k - 1 - (k - 1 - i) = i := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki,
        ⟨p, hpS, (revRes_mod_iff (mem_primesBelowFinset.mp p.2).2.pos hki).mp (by rwa [hinv])⟩,
        fun q hqO hmq => hall q hqO ?_⟩
      have := (revRes_mod_iff (mem_primesBelowFinset.mp q.2).2.pos hki).mpr hmq
      rwa [hinv] at this
    · have h1r := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have h2r := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
      omega
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjr, ⟨p, hpS, hmp⟩, hall⟩
      rw [Finset.mem_range] at hjr
      refine ⟨k - 1 - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨p, hpS, (revRes_mod_iff (mem_primesBelowFinset.mp p.2).2.pos hjr).mpr hmp⟩,
        fun q hqO hmq => hall q hqO ((revRes_mod_iff (mem_primesBelowFinset.mp q.2).2.pos hjr).mp hmq)⟩,
        by omega⟩
  have hrho1_eq : ((Finset.range k).filter (fun i =>
        (O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, i % p = r' ⟨p, hp⟩ % p)).card = 1)).card =
      ((Finset.range k).filter (fun i =>
        (O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, i % p = r ⟨p, hp⟩ % p)).card = 1)).card := by
    refine Finset.card_bij (fun i _ => k - 1 - i) ?_ (fun i1 h1 i2 h2 heq => ?_) ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hc1⟩
      rw [Finset.mem_range] at hir
      have hki : k - 1 - i < k := by omega
      have hinv : k - 1 - (k - 1 - i) = i := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki, ?_⟩
      trans (O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, i % p = r' ⟨p, hp⟩ % p)).card
      · apply congrArg Finset.card; ext p; simp only [Finset.mem_filter]
        refine and_congr_right (fun _ => exists_congr (fun hp => ?_))
        have hiff := revRes_mod_iff (k := k) (p := p) (r := r ⟨p, hp⟩) (i := k - 1 - i)
          (mem_primesBelowFinset.mp hp).2.pos hki
        rw [hinv] at hiff
        exact hiff.symm
      · exact hc1
    · have h1r := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have h2r := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
      omega
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjr, hc1⟩
      rw [Finset.mem_range] at hjr
      refine ⟨k - 1 - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      trans (O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, j % p = r ⟨p, hp⟩ % p)).card
      · apply congrArg Finset.card; ext p; simp only [Finset.mem_filter]
        refine and_congr_right (fun _ => exists_congr (fun hp => ?_))
        exact revRes_mod_iff (mem_primesBelowFinset.mp hp).2.pos hjr
      · exact hc1
  refine ⟨?_, ?_, ?_⟩
  · rw [hU_eq, hE_eq, hH_eq, hnPlus_eq, hnu_eq]; exact horig.1
  · rw [hE_eq, hnPlus_eq, hnu_eq, hrho1_eq]; exact horig.2.1
  · rw [hE_eq, hnu_eq]; exact horig.2.2

/-! ## 3. Pure-Kernel `geom_opt` Engine (`geomOptRun`) & Soundness -/

def primesLt (k : ℕ) : List ℕ :=
  (List.range k).filter isPrimeFast18500

theorem primesLt_nodup (k : ℕ) : (primesLt k).Nodup :=
  (List.nodup_range).filter _

theorem mem_primesLt_iff {k p : ℕ} (hk : k ≤ 18500) :
    p ∈ primesLt k ↔ p ∈ primesBelowFinset k := by
  simp only [primesLt, List.mem_filter, List.mem_range, mem_primesBelowFinset]
  constructor
  · rintro ⟨hlt, hchk⟩; exact ⟨hlt, (isPrimeFast18500_iff (by omega)).mp hchk⟩
  · rintro ⟨hlt, hpr⟩; exact ⟨hlt, (isPrimeFast18500_iff (by omega)).mpr hpr⟩

def clsMask (k p r : ℕ) : ℕ :=
  ((List.range k).filter (fun i => i % p == r)).foldl (fun acc i => acc ||| (1 <<< i)) 0

private theorem foldl_lor_lt {k : ℕ} :
    ∀ (xs : List ℕ) (acc : ℕ), acc < 2 ^ k → (∀ i ∈ xs, i < k) →
      xs.foldl (fun a i => a ||| (1 <<< i)) acc < 2 ^ k
  | [], acc, hacc, _ => hacc
  | x :: xs, acc, hacc, hall => by
    refine foldl_lor_lt xs _ (lor_lt_two_pow hacc ?_) (fun i hi => hall i (List.mem_cons_of_mem _ hi))
    have hx := hall x (List.mem_cons_self ..)
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) hx

private theorem foldl_lor_testBit :
    ∀ (xs : List ℕ) (acc i : ℕ),
      (xs.foldl (fun a j => a ||| (1 <<< j)) acc).testBit i = (acc.testBit i || xs.contains i)
  | [], acc, i => by simp
  | x :: xs, acc, i => by
    rw [List.foldl_cons, foldl_lor_testBit, Nat.testBit_or]
    have hbit : (1 <<< x).testBit i = (x == i) := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases h : x = i <;> simp [h]
    rw [hbit]
    cases ha : acc.testBit i <;> by_cases hxi : x = i
    · subst hxi; simp
    · simp [hxi, Ne.symm hxi]
    · subst hxi; simp
    · simp [hxi, Ne.symm hxi]

theorem clsMask_lt {k p r : ℕ} : clsMask k p r < 2 ^ k := by
  unfold clsMask
  refine foldl_lor_lt _ 0 (by positivity) (fun i hi => ?_)
  exact List.mem_range.mp (List.mem_filter.mp hi).1

theorem clsMask_testBit {k p r i : ℕ} :
    (clsMask k p r).testBit i = decide (i < k ∧ i % p = r) := by
  unfold clsMask
  rw [foldl_lor_testBit, Nat.zero_testBit, Bool.false_or, List.contains_eq_mem]
  simp only [List.mem_filter, List.mem_range, beq_iff_eq]

def nPrimeVal (k p m : ℕ) : ℕ :=
  let N := pc64 m
  if fastLe k (p * p) && (N % 3 == 1) then N - 1 else N

def gainVal (npv : ℕ) : ℕ :=
  npv + if fastLe 1 npv then 1 else 0

/-- Per-`m1` branch-and-bound accumulator slot (`m1 ∈ {0..min 5 np}`). -/
structure GeomSlot where
  m1 : ℕ
  Bm : ℕ
  twoPow3 : ℕ
  sufGInit : ℕ
  smask : ℕ
  ge1 : ℕ
  ge2 : ℕ
  G : ℕ
  nplus : ℕ
deriving DecidableEq

/-- Precomputed depth entry for one prime `p`. -/
structure PrimeEntry where
  p : ℕ
  sufGNext : ℕ
  sufNNext : ℕ
  sufPlusNext : ℕ
  choices : List (ℕ × ℕ × ℕ × ℕ) -- (r, mask, nprime, gain)
deriving DecidableEq

def buildEntries (k : ℕ) : List ℕ → List PrimeEntry × (ℕ × ℕ × ℕ)
  | [] => ([], (0, 0, 0))
  | p :: ps =>
    let (rest, (sg, sn, sp)) := buildEntries k ps
    let choices := (List.range p).map (fun r =>
      let m := clsMask k p r
      let npv := nPrimeVal k p m
      (r, m, npv, gainVal npv))
    let maxG := choices.foldl (fun acc c => max acc c.2.2.2) 0
    let maxN := choices.foldl (fun acc c => max acc (pc64 c.2.1)) 0
    let maxP := choices.foldl (fun acc c => max acc (if fastLe 1 c.2.2.1 then 1 else 0)) 0
    ({ p := p, sufGNext := sg, sufNNext := sn, sufPlusNext := sp, choices := choices } :: rest,
     (sg + maxG, sn + maxN, sp + maxP))

def slotStep (d c npv gv : ℕ) (sl : GeomSlot) : GeomSlot :=
  if fastLt d sl.m1 then
    { sl with smask := sl.smask ||| c }
  else
    { sl with
      ge2 := sl.ge2 ||| (sl.ge1 &&& c)
      ge1 := sl.ge1 ||| c
      G := sl.G + gv
      nplus := sl.nplus + if fastLe 1 npv then 1 else 0 }

def slotDead (k fullMask d Unow sufGNext sufNNext sufPlusNext : ℕ) (sl : GeomSlot) : Bool :=
  let sg := if fastLe (d + 1) sl.m1 then sl.sufGInit else sufGNext
  if fastLt (2 * Unow + sl.G + sg + sl.Bm + 1) (2 * k) then true
  else if fastLe sl.m1 (d + 1) then
    let q1 := pc64 (maskDiff fullMask sl.ge1 sl.ge2)
    let nu := pc64 (maskDiff fullMask sl.smask sl.ge1)
    let nuLb := nu - sufNNext
    if fastLt sl.twoPow3 (nuLb * (nuLb + 1)) then true
    else if fastLe 2 nuLb && fastLt (2 * Unow + sl.G + sg + sl.Bm + 2 * nuLb) (2 * k + nuLb * nuLb) then true
    else
      let cNu := if fastLt 1 nu then min sufNNext (nu - 1) else 0
      let nuAfter := nu - cNu
      fastLt (sl.nplus + sufPlusNext + sl.Bm + sufNNext) (q1 + 2 * cNu + nuAfter * nuAfter)
  else false

def leafSlotOk (k fullMask U Eu e : ℕ) (sl : GeomSlot) : Bool :=
  let nu := pc64 (maskDiff fullMask sl.smask sl.ge1)
  let q1 := pc64 (maskDiff fullMask sl.ge1 sl.ge2)
  let q0 := nu + Eu + e
  let ok1 :=
    if fastLe q0 1 then
      fastLe (2 * k + 2 * e) (2 * U + sl.G + sl.Bm + 1)
    else
      fastLe (2 * k + 2 * e + q0 * q0) (2 * U + sl.G + sl.Bm + 2 * q0)
  ok1 && fastLe (q1 + q0 * q0) (sl.nplus + sl.Bm) && fastLe (q0 * (q0 + 1)) sl.twoPow3

def leafOk (k fullMask innerMask endsMask anyMask : ℕ) (slots : List GeomSlot) : Bool :=
  let U := pc64 (maskDiff fullMask innerMask anyMask)
  let Eu := pc64 (maskDiff fullMask endsMask anyMask)
  let tryE (e : ℕ) : Bool :=
    fastLe e U && fastLe (e + Eu) 1 && slots.all (leafSlotOk k fullMask U Eu e)
  tryE 0 || tryE 1

def geomDfs (k fullMask innerMask endsMask : ℕ) :
    List PrimeEntry → ℕ → ℕ → List GeomSlot → Bool → List ℕ → List (List ℕ)
  | [], _, anyMask, slots, _, revAcc =>
    if leafOk k fullMask innerMask endsMask anyMask slots then [revAcc.reverse] else []
  | ent :: rest, d, anyMask, slots, symTied, revAcc =>
    ent.choices.flatMap (fun (r, c, npv, gv) =>
      let rv := revRes k ent.p r
      if symTied && fastLt rv r then []
      else
        let nextTied := symTied && (r == rv)
        let any' := anyMask ||| c
        let Unow := pc64 (maskDiff fullMask innerMask any')
        let slots' := slots.map (slotStep d c npv gv)
        if slots'.any (slotDead k fullMask d Unow ent.sufGNext ent.sufNNext ent.sufPlusNext) then []
        else geomDfs k fullMask innerMask endsMask rest (d + 1) any' slots' nextTied (r :: revAcc))

def initSlots (entries : List PrimeEntry) (totG : ℕ) : List GeomSlot :=
  let mmax := min 5 entries.length
  (List.range (mmax + 1)).map (fun m1 =>
    let p3 := 3 ^ m1
    let sgInit :=
      match m1 with
      | 0 => totG
      | m + 1 =>
        match entries[m]? with
        | some e => e.sufGNext
        | none => 0
    { m1 := m1, Bm := (3 * p3 - 1) / 2, twoPow3 := 2 * p3, sufGInit := sgInit,
      smask := 0, ge1 := 0, ge2 := 0, G := 0, nplus := 0 })

def geomOptRun (k : ℕ) : List (List ℕ) :=
  let fullMask := (1 <<< k) - 1
  let innerMask := if fastLe 2 k then ((1 <<< (k - 1)) - 1) - 1 else 0
  let endsMask := if fastLe 2 k then 1 ||| (1 <<< (k - 1)) else 0
  let (entries, (totG, _, _)) := buildEntries k (primesLt k)
  let slots0 := initSlots entries totG
  geomDfs k fullMask innerMask endsMask entries 0 0 slots0 true []

/-! ## 4. Soundness Proof of `geomOptRun` -/

/-- Exact 5-line convexity lemma for Rule 4 (`lb2`):
`2 * x + (nu - x)^2 = (nu - 1 - x)^2 + 2 * nu - 1`. -/
private theorem convexity_lb2 {nu remN x : ℕ} (hx_nu : x ≤ nu) (hx_rem : x ≤ remN) :
    let cNu := if 1 < nu then min remN (nu - 1) else 0
    2 * (cNu : ℤ) + ((nu - cNu : ℕ) : ℤ) ^ 2 ≤ 2 * (x : ℤ) + ((nu - x : ℕ) : ℤ) ^ 2 := by
  intro cNu
  have hsub_x : ((nu - x : ℕ) : ℤ) = (nu : ℤ) - (x : ℤ) := by omega
  rw [hsub_x]
  by_cases hnu1 : 1 < nu
  · have hc_eq : cNu = min remN (nu - 1) := by simp [cNu, hnu1]
    have hc_le_nu : cNu ≤ nu := by omega
    have hsub_c : ((nu - cNu : ℕ) : ℤ) = (nu : ℤ) - (cNu : ℤ) := by omega
    rw [hsub_c]
    by_cases hrem : remN ≤ nu - 1
    · have hc_r : cNu = remN := by rw [hc_eq, min_eq_left hrem]
      have hx_le_c : (x : ℤ) ≤ (cNu : ℤ) := by exact_mod_cast (by omega : x ≤ cNu)
      have hc_le_nm1 : (cNu : ℤ) ≤ (nu : ℤ) - 1 := by omega
      nlinarith
    · have hc_n : cNu = nu - 1 := by rw [hc_eq, min_eq_right (by omega)]
      have hc_z : (cNu : ℤ) = (nu : ℤ) - 1 := by omega
      rw [hc_z]
      nlinarith [sq_nonneg ((nu : ℤ) - 1 - (x : ℤ))]
  · have hc0 : cNu = 0 := by simp [cNu, hnu1]
    rw [hc0]; simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, zero_add]
    have hnu_le1 : nu ≤ 1 := by omega
    interval_cases nu
    · have hx0 : x = 0 := by omega
      subst hx0; norm_num
    · have : x = 0 ∨ x = 1 := by omega
      rcases this with rfl | rfl <;> norm_num

private theorem geomF_antitone {a b : ℕ} (h : a ≤ b) : geomF b ≤ geomF a := by
  unfold geomF
  split_ifs with h1 h2 h3
  · exact le_rfl
  · omega
  · have hb2 : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast (by omega : 2 ≤ b)
    nlinarith
  · have ha2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast (by omega : 2 ≤ a)
    have hab : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast h
    nlinarith

private theorem geomF_le_one (a : ℕ) : geomF a ≤ 1 := by
  have := geomF_antitone (Nat.zero_le a)
  simpa [geomF] using this

/-- Suffix bounds verified structurally against `buildEntries`. -/
private theorem buildEntries_spec (k : ℕ) :
    ∀ (ps : List ℕ),
      let (ents, (totG, totN, totP)) := buildEntries k ps
      ents.length = ps.length ∧
      (ents.map (·.p)) = ps ∧
      (∀ (d : ℕ) (hd1 : d < ents.length) (hd2 : d < ps.length),
        ents[d].choices = (List.range ps[d]).map (fun r =>
          let m := clsMask k ps[d] r
          let npv := nPrimeVal k ps[d] m
          (r, m, npv, gainVal npv))) ∧
      (∀ (rfn : ℕ → ℕ),
        (∀ p ∈ ps, rfn p < p) →
        (ps.map (fun p => gainVal (nPrimeVal k p (clsMask k p (rfn p))))).sum ≤ totG ∧
        (ps.map (fun p => pc64 (clsMask k p (rfn p)))).sum ≤ totN ∧
        (ps.map (fun p => if 1 ≤ nPrimeVal k p (clsMask k p (rfn p)) then 1 else 0)).sum ≤ totP) ∧
      (∀ (d : ℕ) (hd : d < ents.length),
        (ents[d].sufGNext, ents[d].sufNNext, ents[d].sufPlusNext) =
          (buildEntries k (ps.drop (d + 1))).2)
  | [] => by simp [buildEntries]
  | p :: ps => by
    have ih := buildEntries_spec k ps
    rcases hb : buildEntries k ps with ⟨rest, ⟨sg, sn, sp⟩⟩
    rw [hb] at ih
    dsimp only at ih
    have hbe_c : buildEntries k (p :: ps) =
        let choices := (List.range p).map (fun r =>
          let m := clsMask k p r; let npv := nPrimeVal k p m; (r, m, npv, gainVal npv))
        let maxG := choices.foldl (fun acc c => max acc c.2.2.2) 0
        let maxN := choices.foldl (fun acc c => max acc (pc64 c.2.1)) 0
        let maxP := choices.foldl (fun acc c => max acc (if fastLe 1 c.2.2.1 then 1 else 0)) 0
        ({ p := p, sufGNext := sg, sufNNext := sn, sufPlusNext := sp, choices := choices } :: rest,
          (sg + maxG, sn + maxN, sp + maxP)) := by
      unfold buildEntries; rw [hb]
    rw [hbe_c]
    dsimp only
    rcases ih with ⟨hlen, hmap, hch, hsum, hsuf⟩
    refine ⟨by simp [hlen], by simp [hmap], ?_, ?_, ?_⟩
    · intro d hd1 hd2
      cases d with
      | zero => rfl
      | succ d' => exact hch d' (by simp at hd1; omega) (by simp at hd2; omega)
    · intro rfn hrfn
      have hrp : rfn p < p := hrfn p (List.mem_cons_self ..)
      have hrps := hsum rfn (fun q hq => hrfn q (List.mem_cons_of_mem _ hq))
      let choices := (List.range p).map (fun r =>
        let m := clsMask k p r
        let npv := nPrimeVal k p m
        (r, m, npv, gainVal npv))
      have hmem : (rfn p, clsMask k p (rfn p), nPrimeVal k p (clsMask k p (rfn p)),
          gainVal (nPrimeVal k p (clsMask k p (rfn p)))) ∈ choices :=
        List.mem_map.mpr ⟨rfn p, List.mem_range.mpr hrp, rfl⟩
      have hfold_max : ∀ {α : Type} (f : α → ℕ) (xs : List α) (acc : ℕ) (a : α),
          a ∈ xs → f a ≤ xs.foldl (fun m x => max m (f x)) acc := by
        intro α f xs
        induction xs with
        | nil => intro _ _ h; exact absurd h List.not_mem_nil
        | cons x xs ihx =>
          intro acc a ha
          rw [List.foldl_cons]
          rcases List.mem_cons.mp ha with rfl | hm
          · have hmono : ∀ (ys : List α) (u : ℕ), u ≤ ys.foldl (fun m y => max m (f y)) u := by
              intro ys; induction ys with
              | nil => intro u; exact le_rfl
              | cons y ys ihy => intro u; rw [List.foldl_cons]; exact le_trans (le_max_left _ _) (ihy _)
            exact le_trans (le_max_right acc (f a)) (hmono xs _)
          · exact ihx _ a hm
      have h1 := hfold_max (fun c => c.2.2.2) choices 0 _ hmem
      have h2 := hfold_max (fun c => pc64 c.2.1) choices 0 _ hmem
      have h3 := hfold_max (fun c => if fastLe 1 c.2.2.1 then 1 else 0) choices 0 _ hmem
      have h3' : (if 1 ≤ nPrimeVal k p (clsMask k p (rfn p)) then 1 else 0) =
          (if fastLe 1 (nPrimeVal k p (clsMask k p (rfn p))) then 1 else 0) := by
        by_cases h : 1 ≤ nPrimeVal k p (clsMask k p (rfn p))
        · simp [h, fastLe_iff.mpr h]
        · have hf : fastLe 1 (nPrimeVal k p (clsMask k p (rfn p))) = false := by
            cases hb' : fastLe 1 (nPrimeVal k p (clsMask k p (rfn p)))
            · rfl
            · exact absurd (fastLe_iff.mp hb') h
          simp [h, hf]
      dsimp only [choices] at h1 h2 h3
      rcases hrps with ⟨hr1, hr2, hr3⟩
      simp only [List.map_cons, List.sum_cons]
      refine ⟨by omega, by omega, by rw [h3']; omega⟩
    · intro d hd
      cases d with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.zero_add, List.drop_succ_cons, List.drop_zero]
        change (sg, sn, sp) = (buildEntries k ps).2
        rw [hb]
      | succ d' =>
        simp only [List.getElem_cons_succ, List.drop_succ_cons]
        change (rest[d']'(by simp at hd; omega) |>.sufGNext,
          rest[d']'(by simp at hd; omega) |>.sufNNext,
          rest[d']'(by simp at hd; omega) |>.sufPlusNext) = (buildEntries k (ps.drop (d' + 1))).2
        exact hsuf d' (by simp at hd; omega)

/-- Lexicographic comparison `rs ≤ rev(rs)` for symmetry breaking. -/
private def lexLe : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
    if x == y then lexLe xs ys else fastLt x y
  | _, _ => false

private theorem lexLe_total :
    ∀ (xs ys : List ℕ), xs.length = ys.length → lexLe xs ys = true ∨ lexLe ys xs = true
  | [], [], _ => Or.inl rfl
  | x :: xs, y :: ys, hlen => by
    unfold lexLe
    by_cases hxy : x = y
    · subst hxy; simp only [beq_self_eq_true, ↓reduceIte]
      exact lexLe_total xs ys (by simp at hlen; exact hlen)
    · have hbf1 : (x == y) = false := beq_false_of_ne hxy
      have hbf2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
      rw [hbf1, hbf2]; simp only [Bool.false_eq_true, ↓reduceIte, fastLt_iff]
      omega

set_option maxHeartbeats 1600000 in
/-- Master soundness of `geomDfs` for any valid `CubeGeomVecFeasible k r` with `lexLe rs revRs`. -/
private theorem geomDfs_mem_of_feasible {k : ℕ} (hk4 : 4 ≤ k) (hk54 : k ≤ 54)
    {r : primesBelowFinset k → ℕ} (hr : CubeGeomVecFeasible k r)
    (hlex : lexLe ((primesLt k).map (fun p => if hp : p ∈ primesBelowFinset k then r ⟨p, hp⟩ % p else 0))
      ((primesLt k).map (fun p => if hp : p ∈ primesBelowFinset k then revRes k p (r ⟨p, hp⟩ % p) else 0)) = true) :
    (primesLt k).map (fun p => if hp : p ∈ primesBelowFinset k then r ⟨p, hp⟩ % p else 0) ∈ geomOptRun k := by
  classical
  let ps := primesLt k
  let rfn : ℕ → ℕ := fun p => if hp : p ∈ primesBelowFinset k then r ⟨p, hp⟩ % p else 0
  have hrfn_lt : ∀ p ∈ ps, rfn p < p := by
    intro p hp
    have hpm := (mem_primesLt_iff (by omega)).mp hp
    dsimp only [rfn]; rw [dite_eq_left hpm]
    exact Nat.mod_lt _ (mem_primesBelowFinset.mp hpm).2.pos
  have hps_nodup : ps.Nodup := primesLt_nodup k
  have hps_mem : ∀ p, p ∈ ps ↔ p ∈ primesBelowFinset k := fun p => mem_primesLt_iff (by omega)
  let fullMask := (1 <<< k) - 1
  have hfull_eq : fullMask = 2 ^ k - 1 := by simp [fullMask, Nat.shiftLeft_eq]
  let innerMask := if fastLe 2 k then ((1 <<< (k - 1)) - 1) - 1 else 0
  let endsMask := if fastLe 2 k then 1 ||| (1 <<< (k - 1)) else 0
  have hinner_lt : innerMask < 2 ^ k := by
    dsimp [innerMask]; rw [ite_eq_left (fastLe_iff.mpr (by omega)), Nat.shiftLeft_eq, one_mul]
    have hlt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.sub_le _ _) hlt)
  have hends_lt : endsMask < 2 ^ k := by
    dsimp [endsMask]; rw [ite_eq_left (fastLe_iff.mpr (by omega))]
    refine lor_lt_two_pow (Nat.one_lt_two_pow (by omega : k ≠ 0)) ?_
    rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hinner_bit : ∀ i < k, innerMask.testBit i = decide (1 ≤ i ∧ i ≤ k - 2) := by
    intro i hi
    dsimp [innerMask]; rw [ite_eq_left (fastLe_iff.mpr (by omega)), Nat.shiftLeft_eq, one_mul]
    have hsub : 2 ^ (k - 1) - 1 - 1 = (2 ^ (k - 1) - 1) ^^^ 1 := by
      have hpos : 2 ≤ 2 ^ (k - 1) := by
        have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
      have hodd : (2 ^ (k - 1) - 1) % 2 = 1 := by
        have hev : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
        omega
      have h1 : (2 ^ (k - 1) - 1) ^^^ 1 = (2 ^ (k - 1) - 1) - 1 := by
        apply Nat.eq_of_testBit_eq; intro j
        cases j with
        | zero =>
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hodd]
          have : (2 ^ (k - 1) - 1 - 1) % 2 = 0 := by omega
          simp [this]
        | succ j' =>
          rw [Nat.testBit_xor, show (1 : ℕ).testBit (j' + 1) = false by
            exact Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (j' + 1) := Nat.le_self_pow (by omega) 2; omega),
            Bool.xor_false]
          rw [Nat.testBit_succ, Nat.testBit_succ]
          have : (2 ^ (k - 1) - 1 - 1) / 2 = (2 ^ (k - 1) - 1) / 2 := by omega
          rw [this]
      exact h1.symm
    rw [hsub, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    cases i with
    | zero => simp [show 0 < k - 1 by omega]
    | succ i' =>
      have h1bit : (1 : ℕ).testBit (i' + 1) = false :=
        Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (i' + 1) := Nat.le_self_pow (by omega) 2; omega)
      rw [h1bit, Bool.xor_false]
      by_cases hlt : i' + 1 < k - 1
      · simp [hlt, show i' + 1 ≤ k - 2 by omega]
      · simp [hlt, show ¬ (i' + 1 ≤ k - 2) by omega]
  have hends_bit : ∀ i < k, endsMask.testBit i = decide (i = 0 ∨ i = k - 1) := by
    intro i hi
    dsimp [endsMask]; rw [ite_eq_left (fastLe_iff.mpr (by omega)), Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow]
    cases i with
    | zero => simp
    | succ i' =>
      have h1bit : (1 : ℕ).testBit (i' + 1) = false :=
        Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (i' + 1) := Nat.le_self_pow (by omega) 2; omega)
      rw [h1bit, Bool.false_or]
      by_cases h : k - 1 = i' + 1
      · simp [h]
      · simp [h, Ne.symm h]
  -- Unpack buildEntries
  rcases hbe : buildEntries k ps with ⟨entries, ⟨totG, totN, totP⟩⟩
  have hspec := buildEntries_spec k ps
  rw [hbe] at hspec; dsimp only at hspec
  rcases hspec with ⟨hlen_e, hmap_e, hch_e, hsum_e, hsuf_e⟩
  -- Unpack CubeGeomVecFeasible k r
  rcases hr with ⟨e_wit, he1, heU, heE, hS_all⟩
  -- Slot validity invariant at depth d (0 ≤ d ≤ ps.length):
  let slotMatches (d : ℕ) (sl : GeomSlot) : Prop :=
    sl.m1 ≤ ps.length ∧
    sl.Bm = (3 ^ (sl.m1 + 1) - 1) / 2 ∧
    sl.twoPow3 = 2 * 3 ^ sl.m1 ∧
    sl.sufGInit = (buildEntries k (ps.drop sl.m1)).2.1 ∧
    sl.smask < 2 ^ k ∧ sl.ge1 < 2 ^ k ∧ sl.ge2 < 2 ^ k ∧
    (∀ i < k, sl.smask.testBit i = decide (∃ p ∈ ps.take (min d sl.m1), i % p = rfn p)) ∧
    (∀ i < k, sl.ge1.testBit i = decide (∃ p ∈ (ps.take d).drop sl.m1, i % p = rfn p)) ∧
    (∀ i < k, sl.ge2.testBit i = decide (2 ≤ ((ps.take d).drop sl.m1).countP (fun p => i % p == rfn p))) ∧
    sl.G = (((ps.take d).drop sl.m1).map (fun p => gainVal (nPrimeVal k p (clsMask k p (rfn p))))).sum ∧
    sl.nplus = (((ps.take d).drop sl.m1).map (fun p => if 1 ≤ nPrimeVal k p (clsMask k p (rfn p)) then 1 else 0)).sum
  -- Helper: connect Np / N'p / gain / S / O with list versions!
  have hNp_eq_pc : ∀ p (hp : p ∈ primesBelowFinset k),
      ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card = pc64 (clsMask k p (rfn p)) := by
    intro p hp
    rw [pc64_eq_card (by omega) clsMask_lt]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range, clsMask_testBit, decide_eq_true_eq]
    dsimp only [rfn]; rw [dite_eq_left hp]; tauto
  have hN'p_eq : ∀ p (hp : p ∈ primesBelowFinset k),
      (if k ≤ p * p ∧ ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card % 3 = 1
        then ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card - 1
        else ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card) =
      nPrimeVal k p (clsMask k p (rfn p)) := by
    intro p hp
    rw [hNp_eq_pc p hp]; unfold nPrimeVal; dsimp only
    by_cases h1 : k ≤ p * p ∧ pc64 (clsMask k p (rfn p)) % 3 = 1
    · simp [h1, fastLe_iff.mpr h1.1]
    · have hf : (fastLe k (p * p) && (pc64 (clsMask k p (rfn p)) % 3 == 1)) = false := by
        cases hb : fastLe k (p * p) && (pc64 (clsMask k p (rfn p)) % 3 == 1)
        · rfl
        · simp only [Bool.and_eq_true, fastLe_iff, beq_iff_eq] at hb; exact absurd hb h1
      rw [hf]; simp [h1]
  -- Prove that for any slot matching depth d, slotDead is FALSE!
  have hslot_not_dead : ∀ (d : ℕ) (hd : d < ps.length) (anyMask : ℕ) (sl : GeomSlot),
      anyMask < 2 ^ k →
      (∀ i < k, anyMask.testBit i = decide (∃ p ∈ ps.take (d + 1), i % p = rfn p)) →
      slotMatches (d + 1) sl →
      slotDead k fullMask d (pc64 (maskDiff fullMask innerMask anyMask))
        (buildEntries k (ps.drop (d + 1))).2.1
        (buildEntries k (ps.drop (d + 1))).2.2.1
        (buildEntries k (ps.drop (d + 1))).2.2.2 sl = false := by
    intro d hd anyMask sl hany_lt hany_bit hsl
    rcases hsl with ⟨hm1_le, hBm, h2p3, hsgInit, hsm_lt, hg1_lt, hg2_lt, hsm_bit, hg1_bit, hg2_bit, hG_eq, hnp_eq⟩
    let S : Finset ℕ := (ps.take sl.m1).toFinset
    have hS_sub : S ⊆ primesBelowFinset k := fun p hp =>
      (hps_mem p).mp (List.mem_of_mem_take (List.mem_toFinset.mp hp))
    have hS_card : S.card = sl.m1 := by
      rw [List.toFinset_card_of_nodup hps_nodup.take, List.length_take, min_eq_left hm1_le]
    let O := primesBelowFinset k \ S
    have hO_eq_drop : O = (ps.drop sl.m1).toFinset := by
      ext p; simp only [O, S, Finset.mem_sdiff, List.mem_toFinset, ← hps_mem p]
      constructor
      · rintro ⟨hp, hnt⟩
        have := List.take_append_drop sl.m1 ps
        have hp' : p ∈ ps.take sl.m1 ++ ps.drop sl.m1 := by rwa [this]
        rcases List.mem_append.mp hp' with h1 | h2
        · exact absurd h1 hnt
        · exact h2
      · intro hpd
        refine ⟨List.mem_of_mem_drop hpd, fun hpt => ?_⟩
        have hnd := hps_nodup
        rw [← List.take_append_drop sl.m1 ps, List.nodup_append] at hnd
        exact hnd.2.2 p hpt p hpd rfl
    have hO_nodup : (ps.drop sl.m1).Nodup := hps_nodup.drop
    have horig := hS_all S hS_sub
    dsimp only at horig
    rw [hS_card] at horig
    -- Relate U_final ≤ Unow
    let Unow := pc64 (maskDiff fullMask innerMask anyMask)
    have hU_le : ((Finset.Icc 1 (k - 2)).filter (fun i =>
        i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card ≤ Unow := by
      dsimp only [Unow]; rw [hfull_eq, pc64_eq_card (by omega) (maskDiff_lt hinner_lt)]
      refine Finset.card_le_card (fun i hi => ?_)
      rcases Finset.mem_filter.mp hi with ⟨hI, hnc⟩
      have hIb := Finset.mem_Icc.mp hI
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [maskDiff_testBit (by omega), hinner_bit i (by omega), hany_bit i (by omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨hIb, fun ⟨p, hp_take, hmp⟩ => hnc ?_⟩
      have hp_mem := (hps_mem p).mp (List.mem_of_mem_take hp_take)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨p, hp_mem⟩, ?_⟩
      dsimp only [rfn] at hmp; rw [dite_eq_left hp_mem] at hmp; exact hmp
    -- Relate H + nPlus ≤ sl.G + sg
    let sg := if fastLe (d + 1) sl.m1 then sl.sufGInit else (buildEntries k (ps.drop (d + 1))).2.1
    have hH_nPlus_eq :
        (∑ p ∈ O, (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
          then (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
          else (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0))) +
        (O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
          then (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
          else (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card =
        ((ps.drop sl.m1).map (fun p => gainVal (nPrimeVal k p (clsMask k p (rfn p))))).sum := by
      have h1 : ∀ p ∈ O,
          (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
            then (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
            else (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)) =
          nPrimeVal k p (clsMask k p (rfn p)) := by
        intro p hpO
        have hpm := (Finset.mem_sdiff.mp hpO).1
        simp only [dite_eq_left hpm]
        exact hN'p_eq p hpm
      have hsum1 : ∑ p ∈ O, (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
          then (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
          else (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)) =
          ∑ p ∈ O, nPrimeVal k p (clsMask k p (rfn p)) :=
        Finset.sum_congr rfl h1
      have hcard1 : (O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
          then (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
          else (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card =
          ∑ p ∈ O, if fastLe 1 (nPrimeVal k p (clsMask k p (rfn p))) then 1 else 0 := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl (fun p hpO => ?_)
        rw [h1 p hpO]
        by_cases h : 1 ≤ nPrimeVal k p (clsMask k p (rfn p))
        · simp [h, fastLe_iff.mpr h]
        · have hf : fastLe 1 (nPrimeVal k p (clsMask k p (rfn p))) = false := by
            cases hb : fastLe 1 (nPrimeVal k p (clsMask k p (rfn p)))
            · rfl
            · exact absurd (fastLe_iff.mp hb) h
          simp [h, hf]
      rw [hsum1, hcard1, ← Finset.sum_add_distrib, hO_eq_drop, List.sum_toFinset _ hO_nodup]
      rfl
    have hsplit_drop : ∀ (a b : ℕ), a ≤ b → ps.drop a = (ps.take b).drop a ++ ps.drop b := by
      intro a b hab
      conv_lhs => rw [← List.take_append_drop b ps]
      rw [List.drop_append]
      by_cases hb : b ≤ ps.length
      · rw [List.length_take, min_eq_left hb, Nat.sub_eq_zero_of_le hab, List.drop_zero]
      · rw [List.drop_eq_nil_of_le (by omega : ps.length ≤ b), List.drop_nil]
    have hHnP_le : ((ps.drop sl.m1).map (fun p => gainVal (nPrimeVal k p (clsMask k p (rfn p))))).sum ≤ sl.G + sg := by
      dsimp only [sg]
      by_cases hdm : d + 1 ≤ sl.m1
      · rw [ite_eq_left (fastLe_iff.mpr hdm), hsgInit]
        have hs := (buildEntries_spec k (ps.drop sl.m1)).2.2.2.1 rfn (fun p hp => hrfn_lt p (List.mem_of_mem_drop hp))
        exact le_trans hs.1 (Nat.le_add_left _ _)
      · have hf : fastLe (d + 1) sl.m1 = false := by
          cases hb : fastLe (d + 1) sl.m1
          · rfl
          · exact absurd (fastLe_iff.mp hb) hdm
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hsplit_drop sl.m1 (d + 1) (by omega), List.map_append, List.sum_append, ← hG_eq]
        have hs := (buildEntries_spec k (ps.drop (d + 1))).2.2.2.1 rfn (fun p hp => hrfn_lt p (List.mem_of_mem_drop hp))
        exact Nat.add_le_add_left hs.1 _
    -- Also nPlus_final ≤ sl.nplus + sufPlusNext when sl.m1 ≤ d + 1
    have hnPlus_eq_list : (O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
          then (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
          else (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card =
        ((ps.drop sl.m1).map (fun p => if 1 ≤ nPrimeVal k p (clsMask k p (rfn p)) then 1 else 0)).sum := by
      rw [Finset.card_filter, hO_eq_drop, List.sum_toFinset _ hO_nodup]
      congr 1; refine List.map_congr_left (fun p hp => ?_)
      have hpm := (hps_mem p).mp (List.mem_of_mem_drop hp)
      simp only [dite_eq_left hpm, hN'p_eq p hpm]
    -- Unfold slotDead and refute each branch!
    unfold slotDead; dsimp only
    -- Check Rule 1: 2 * k ≤ 2 * Unow + sl.G + sg + sl.Bm + 1
    have hrule1 : 2 * k ≤ 2 * Unow + sl.G + sg + sl.Bm + 1 := by
      have h1 := horig.1
      have hgf := geomF_le_one (((Finset.range k).filter (fun i =>
        (∃ p : primesBelowFinset k, p.1 ∈ S ∧ i % p.1 = r p % p.1) ∧
        (∀ p : primesBelowFinset k, p.1 ∈ O → i % p.1 ≠ r p % p.1))).card +
        (({0, k - 1} : Finset ℕ).filter (fun i =>
          i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card + e_wit)
      have hHnP_z : (∑ p ∈ O, ((if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
          then (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
          else (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) : ℕ) : ℤ)) +
          ((O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
          then (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
          else (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card : ℤ) ≤
          (sl.G : ℤ) + (sg : ℤ) := by
        rw [← Nat.cast_sum, ← Nat.cast_add, hH_nPlus_eq]; exact_mod_cast hHnP_le
      have hUz : (((Finset.Icc 1 (k - 2)).filter (fun i =>
          i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card : ℤ) ≤
          (Unow : ℤ) := by exact_mod_cast hU_le
      have hBm_z : (((3 ^ (sl.m1 + 1) - 1) / 2 : ℕ) : ℤ) = (sl.Bm : ℤ) := by exact_mod_cast hBm.symm
      rw [hBm_z] at h1
      have htot_z : 2 * (k : ℤ) ≤ 2 * (Unow : ℤ) + (sl.G : ℤ) + (sg : ℤ) + (sl.Bm : ℤ) + 1 := by linarith
      exact_mod_cast htot_z
    have hf1 : fastLt (2 * Unow + sl.G + sg + sl.Bm + 1) (2 * k) = false := by
      cases hb : fastLt (2 * Unow + sl.G + sg + sl.Bm + 1) (2 * k)
      · rfl
      · have := fastLt_iff.mp hb; omega
    change (if fastLt (2 * Unow + sl.G + sg + sl.Bm + 1) (2 * k) = true then true else _) = false
    rw [hf1]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hmd : sl.m1 ≤ d + 1
    · rw [ite_eq_left (fastLe_iff.mpr hmd)]
      -- Remaining primes remPs := ps.drop (d + 1), total hits hrem ≤ sufNNext
      let remPs := ps.drop (d + 1)
      let sufNNext := (buildEntries k remPs).2.2.1
      let sufPlusNext := (buildEntries k remPs).2.2.2
      have hrem_spec := (buildEntries_spec k remPs).2.2.2.1 rfn (fun p hp => hrfn_lt p (List.mem_of_mem_drop hp))
      let remHits (i : ℕ) : ℕ := remPs.countP (fun p => i % p == rfn p)
      have hsum_remHits : ∑ i ∈ Finset.range k, remHits i ≤ sufNNext := by
        have haux : ∀ qs : List ℕ, ∑ i ∈ Finset.range k, qs.countP (fun p => i % p == rfn p) =
            (qs.map (fun p => pc64 (clsMask k p (rfn p)))).sum := by
          intro qs
          induction qs with
          | nil => simp
          | cons q qs ihq =>
            simp only [List.map_cons, List.sum_cons, List.countP_cons]
            have hsplit : ∑ i ∈ Finset.range k, (qs.countP (fun p => i % p == rfn p) + if (i % q == rfn q) = true then 1 else 0) =
                (∑ i ∈ Finset.range k, qs.countP (fun p => i % p == rfn p)) +
                ∑ i ∈ Finset.range k, if (i % q == rfn q) = true then 1 else 0 := Finset.sum_add_distrib
            rw [hsplit, ihq, add_comm]
            congr 1
            rw [pc64_eq_card (by omega) clsMask_lt, ← Finset.card_filter]
            apply congrArg Finset.card; ext i; simp [clsMask_testBit]
        rw [show (∑ i ∈ Finset.range k, remHits i) = _ from haux remPs]
        exact hrem_spec.2.1
      -- Identify nu_now, q1_now, and the exact sets!
      let nuNowSet := (Finset.range k).filter (fun i =>
        (∃ p ∈ ps.take sl.m1, i % p = rfn p) ∧ ∀ p ∈ (ps.take (d + 1)).drop sl.m1, i % p ≠ rfn p)
      let q1NowSet := (Finset.range k).filter (fun i =>
        ((ps.take (d + 1)).drop sl.m1).countP (fun p => i % p == rfn p) = 1)
      have hnu_now_eq : pc64 (maskDiff fullMask sl.smask sl.ge1) = nuNowSet.card := by
        rw [hfull_eq, pc64_eq_card (by omega) (maskDiff_lt hsm_lt)]
        congr 1; ext i; simp only [nuNowSet, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hik, hb⟩
          rw [maskDiff_testBit hik, hsm_bit i hik, hg1_bit i hik, min_eq_right hmd] at hb
          refine ⟨hik, ?_⟩
          simpa [Bool.and_eq_true] using hb
        · rintro ⟨hik, h1, h2⟩
          refine ⟨hik, ?_⟩
          rw [maskDiff_testBit hik, hsm_bit i hik, hg1_bit i hik, min_eq_right hmd]
          simpa [Bool.and_eq_true] using And.intro h1 h2
      have hq1_now_eq : pc64 (maskDiff fullMask sl.ge1 sl.ge2) = q1NowSet.card := by
        rw [hfull_eq, pc64_eq_card (by omega) (maskDiff_lt hg1_lt)]
        congr 1; ext i; simp only [q1NowSet, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hik, hb⟩
          rw [maskDiff_testBit hik, hg1_bit i hik, hg2_bit i hik] at hb
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hb
          rcases hb with ⟨⟨p, hp, hmp⟩, hlt2⟩
          have hpos : 0 < ((ps.take (d + 1)).drop sl.m1).countP (fun p => i % p == rfn p) :=
            List.countP_pos_iff.mpr ⟨p, hp, beq_iff_eq.mpr hmp⟩
          exact ⟨hik, by omega⟩
        · rintro ⟨hik, hc1⟩
          refine ⟨hik, ?_⟩
          rw [maskDiff_testBit hik, hg1_bit i hik, hg2_bit i hik]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
          obtain ⟨p, hp, hmp⟩ := List.countP_pos_iff.mp (by omega : 0 < ((ps.take (d + 1)).drop sl.m1).countP (fun p => i % p == rfn p))
          exact ⟨⟨p, hp, beq_iff_eq.mp hmp⟩, by omega⟩
      -- Partition hits into X (nuNow hit ≥ 1), X2 (nuNow hit ≥ 2), Y (q1Now hit ≥ 1)!
      let X := nuNowSet.filter (fun i => 1 ≤ remHits i)
      let X2 := nuNowSet.filter (fun i => 2 ≤ remHits i)
      let Y := q1NowSet.filter (fun i => 1 ≤ remHits i)
      have hdisj_nu_q1 : Disjoint nuNowSet q1NowSet := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [nuNowSet, Finset.mem_filter] at h1
        have hnone := h1.2.2
        have hpos : 0 < ((ps.take (d + 1)).drop sl.m1).countP (fun p => i % p == rfn p) := by
          simp only [q1NowSet, Finset.mem_filter] at h2; omega
        obtain ⟨p, hp, hmp⟩ := List.countP_pos_iff.mp hpos
        exact hnone p hp (beq_iff_eq.mp hmp)
      have hXYZ_le_rem : X.card + X2.card + Y.card ≤ sufNNext := by
        have hsub : nuNowSet ∪ q1NowSet ⊆ Finset.range k :=
          Finset.union_subset
            (fun x hx => by simp only [nuNowSet, Finset.mem_filter] at hx; exact hx.1)
            (fun x hx => by simp only [q1NowSet, Finset.mem_filter] at hx; exact hx.1)
        have hsum_le : ∑ i ∈ nuNowSet ∪ q1NowSet, remHits i ≤ ∑ i ∈ Finset.range k, remHits i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_union hdisj_nu_q1] at hsum_le
        have hnu_ge : X.card + X2.card ≤ ∑ i ∈ nuNowSet, remHits i := by
          have h1 : X.card = ∑ i ∈ nuNowSet, if 1 ≤ remHits i then 1 else 0 := by
            rw [Finset.card_filter]
          have h2 : X2.card = ∑ i ∈ nuNowSet, if 2 ≤ remHits i then 1 else 0 := by
            rw [Finset.card_filter]
          rw [h1, h2, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun i _ => ?_); split_ifs <;> omega
        have hq1_ge : Y.card ≤ ∑ i ∈ q1NowSet, remHits i := by
          rw [Finset.card_filter]
          refine Finset.sum_le_sum (fun i _ => ?_); split_ifs <;> omega
        omega
      -- Relate nu_final = nuNowSet.card - X.card and rho1_final ≥ (q1NowSet.card - Y.card) + (X.card - X2.card)!
      let nuFinSet := (Finset.range k).filter (fun i =>
        (∃ p : primesBelowFinset k, p.1 ∈ S ∧ i % p.1 = r p % p.1) ∧
        (∀ p : primesBelowFinset k, p.1 ∈ O → i % p.1 ≠ r p % p.1))
      let rho1FinSet := (Finset.range k).filter (fun i =>
        (O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, i % p = r ⟨p, hp⟩ % p)).card = 1)
      have hnu_fin_eq : nuFinSet = nuNowSet \ X := by
        ext i; simp only [nuFinSet, nuNowSet, X, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hik, ⟨p, hpS, hmp⟩, hallO⟩
          have hp_take : p.1 ∈ ps.take sl.m1 := List.mem_toFinset.mp hpS
          have hmp' : i % p.1 = rfn p.1 := by simp only [rfn, p.2, ↓reduceDIte]; exact hmp
          refine ⟨⟨hik, ⟨p.1, hp_take, hmp'⟩, fun q hq hmq => ?_⟩, fun ⟨_, h1⟩ => ?_⟩
          · have hqd : q ∈ ps.drop sl.m1 := by
              have hsp := hsplit_drop sl.m1 (d + 1) hmd
              rw [hsp]; exact List.mem_append_left _ hq
            have hqO : q ∈ O := by rw [hO_eq_drop, List.mem_toFinset]; exact hqd
            have hqm := (hps_mem q).mp (List.mem_of_mem_drop hqd)
            dsimp [rfn] at hmq; rw [dite_eq_left hqm] at hmq
            exact hallO ⟨q, hqm⟩ hqO hmq
          · obtain ⟨q, hq, hmq⟩ := List.countP_pos_iff.mp (by omega : 0 < remHits i)
            have hqd : q ∈ ps.drop sl.m1 := by
              rw [hsplit_drop sl.m1 (d + 1) hmd]; exact List.mem_append_right _ hq
            have hqO : q ∈ O := by rw [hO_eq_drop, List.mem_toFinset]; exact hqd
            have hqm := (hps_mem q).mp (List.mem_of_mem_drop hqd)
            have hmq' := beq_iff_eq.mp hmq
            dsimp [rfn] at hmq'; rw [dite_eq_left hqm] at hmq'
            exact hallO ⟨q, hqm⟩ hqO hmq'
        · rintro ⟨⟨hik, ⟨p, hp_take, hmp⟩, hall1⟩, hnotX⟩
          have hp_mem := (hps_mem p).mp (List.mem_of_mem_take hp_take)
          have hmp' : i % p = r ⟨p, hp_mem⟩ % p := by dsimp [rfn] at hmp; rwa [dite_eq_left hp_mem] at hmp
          refine ⟨hik, ⟨⟨p, hp_mem⟩, List.mem_toFinset.mpr hp_take, hmp'⟩, fun q hqO hmq => ?_⟩
          have hqd : q.1 ∈ ps.drop sl.m1 := List.mem_toFinset.mp (hO_eq_drop ▸ hqO)
          rw [hsplit_drop sl.m1 (d + 1) hmd, List.mem_append] at hqd
          have hmq' : i % q.1 = rfn q.1 := by simp only [rfn, q.2, ↓reduceDIte]; exact hmq
          rcases hqd with hq1 | hq2
          · exact hall1 q.1 hq1 hmq'
          · exact hnotX ⟨⟨hik, ⟨p, hp_take, hmp⟩, hall1⟩,
              List.countP_pos_iff.mpr ⟨q.1, hq2, beq_iff_eq.mpr hmq'⟩⟩
      have hnu_fin_card : nuFinSet.card = nuNowSet.card - X.card := by
        rw [hnu_fin_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
      have hrho1_sub : (q1NowSet \ Y) ∪ (X \ X2) ⊆ rho1FinSet := by
        intro i hi
        have hO_cnt : ∀ j < k,
            (O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, j % p = r ⟨p, hp⟩ % p)).card =
            ((ps.take (d + 1)).drop sl.m1).countP (fun p => j % p == rfn p) + remHits j := by
          intro j _
          have heq1 : (O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, j % p = r ⟨p, hp⟩ % p)).card =
              (ps.drop sl.m1).countP (fun p => j % p == rfn p) := by
            rw [hO_eq_drop]
            have h1 : ((ps.drop sl.m1).toFinset.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, j % p = r ⟨p, hp⟩ % p)) =
                ((ps.drop sl.m1).filter (fun p => j % p == rfn p)).toFinset := by
              ext p; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, beq_iff_eq]
              constructor
              · rintro ⟨hpd, hp, hmp⟩
                refine ⟨hpd, ?_⟩; dsimp [rfn]; rw [dite_eq_left hp]; exact hmp
              · rintro ⟨hpd, hmp⟩
                have hp := (hps_mem p).mp (List.mem_of_mem_drop hpd)
                dsimp [rfn] at hmp; rw [dite_eq_left hp] at hmp
                exact ⟨hpd, hp, hmp⟩
            rw [h1, List.toFinset_card_of_nodup (hO_nodup.filter _), List.countP_eq_length_filter]
          rw [heq1, hsplit_drop sl.m1 (d + 1) hmd, List.countP_append]
        rcases Finset.mem_union.mp hi with h1 | h2
        · rcases Finset.mem_sdiff.mp h1 with ⟨hq1, hnotY⟩
          have hik := Finset.mem_range.mp (Finset.mem_filter.mp hq1).1
          have hc1 := (Finset.mem_filter.mp hq1).2
          have hr0 : remHits i = 0 := by
            by_contra hne; exact hnotY (Finset.mem_filter.mpr ⟨hq1, by omega⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik, by rw [hO_cnt i hik, hc1, hr0]⟩
        · rcases Finset.mem_sdiff.mp h2 with ⟨hX, hnotX2⟩
          have hnu := (Finset.mem_filter.mp hX).1
          have hnu' := hnu
          simp only [nuNowSet, Finset.mem_filter, Finset.mem_range] at hnu'
          have hik := hnu'.1
          have hr1 := (Finset.mem_filter.mp hX).2
          have hr_lt2 : remHits i < 2 := by
            by_contra hge; exact hnotX2 (Finset.mem_filter.mpr ⟨hnu, by omega⟩)
          have hprev0 : ((ps.take (d + 1)).drop sl.m1).countP (fun p => i % p == rfn p) = 0 := by
            rw [List.countP_eq_zero]
            intro p hp hmp
            exact hnu'.2.2 p hp (beq_iff_eq.mp hmp)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik, by rw [hO_cnt i hik, hprev0]; omega⟩
      have hX2_sub : X2 ⊆ X := by
        intro i hi
        simp only [X, X2, Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, by omega⟩
      have hrho1_ge : (q1NowSet.card - Y.card) + (X.card - X2.card) ≤ rho1FinSet.card := by
        have hc := Finset.card_le_card hrho1_sub
        have hdisj2 : Disjoint (q1NowSet \ Y) (X \ X2) :=
          Disjoint.mono Finset.sdiff_subset (Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _)) hdisj_nu_q1.symm
        rw [Finset.card_union_of_disjoint hdisj2,
          Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _),
          Finset.card_sdiff, Finset.inter_eq_left.mpr hX2_sub] at hc
        exact hc
      -- Now refute Rules 2, 3, and 4!
      have hX_le_nu : X.card ≤ nuNowSet.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hX2_le_X : X2.card ≤ X.card := Finset.card_le_card hX2_sub
      have hY_le_q1 : Y.card ≤ q1NowSet.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hnuLb_le : nuNowSet.card - sufNNext ≤ nuFinSet.card := by omega
      have hrho0_ge : nuNowSet.card - sufNNext ≤ nuFinSet.card +
          (({0, k - 1} : Finset ℕ).filter (fun i =>
            i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card + e_wit := by
        omega
      -- Rule 2: nuLb * (nuLb + 1) ≤ sl.twoPow3
      have hrule2 : (nuNowSet.card - sufNNext) * (nuNowSet.card - sufNNext + 1) ≤ sl.twoPow3 := by
        rw [h2p3]
        exact le_trans (Nat.mul_le_mul hrho0_ge (Nat.add_le_add_right hrho0_ge 1)) horig.2.2
      have hf2 : fastLt sl.twoPow3 ((pc64 (maskDiff fullMask sl.smask sl.ge1) - sufNNext) *
          (pc64 (maskDiff fullMask sl.smask sl.ge1) - sufNNext + 1)) = false := by
        rw [hnu_now_eq]
        cases hb : fastLt sl.twoPow3 ((nuNowSet.card - sufNNext) * (nuNowSet.card - sufNNext + 1))
        · rfl
        · have := fastLt_iff.mp hb; omega
      change (if fastLt sl.twoPow3 ((pc64 (maskDiff fullMask sl.smask sl.ge1) - sufNNext) *
          (pc64 (maskDiff fullMask sl.smask sl.ge1) - sufNNext + 1)) = true then true else _) = false
      rw [hf2]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Rule 3: if 2 ≤ nuLb, 2*k + nuLb^2 ≤ 2*Unow + sl.G + sg + sl.Bm + 2*nuLb
      have hf3 : (fastLe 2 (pc64 (maskDiff fullMask sl.smask sl.ge1) - sufNNext) &&
          fastLt (2 * Unow + sl.G + sg + sl.Bm + 2 * (pc64 (maskDiff fullMask sl.smask sl.ge1) - sufNNext))
            (2 * k + (pc64 (maskDiff fullMask sl.smask sl.ge1) - sufNNext) *
              (pc64 (maskDiff fullMask sl.smask sl.ge1) - sufNNext))) = false := by
        rw [hnu_now_eq]
        cases hb : fastLe 2 (nuNowSet.card - sufNNext) &&
            fastLt (2 * Unow + sl.G + sg + sl.Bm + 2 * (nuNowSet.card - sufNNext))
              (2 * k + (nuNowSet.card - sufNNext) * (nuNowSet.card - sufNNext))
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, fastLe_iff, fastLt_iff] at hb
          have h1 := horig.1
          have hgf := geomF_antitone hrho0_ge
          have hgf_eq : geomF (nuNowSet.card - sufNNext) =
              2 * ((nuNowSet.card - sufNNext : ℕ) : ℤ) - ((nuNowSet.card - sufNNext : ℕ) : ℤ) ^ 2 := by
            unfold geomF; rw [ite_eq_right (by omega)]
          have hHnP_z : (∑ p ∈ O, ((if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
              then (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
              else (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) : ℕ) : ℤ)) +
              ((O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
              then (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
              else (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card : ℤ) ≤
              (sl.G : ℤ) + (sg : ℤ) := by
            rw [← Nat.cast_sum, ← Nat.cast_add, hH_nPlus_eq]; exact_mod_cast hHnP_le
          have hUz : (((Finset.Icc 1 (k - 2)).filter (fun i =>
              i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card : ℤ) ≤
              (Unow : ℤ) := by exact_mod_cast hU_le
          have hBm_z : (((3 ^ (sl.m1 + 1) - 1) / 2 : ℕ) : ℤ) = (sl.Bm : ℤ) := by exact_mod_cast hBm.symm
          rw [hBm_z] at h1
          have hbad : ((2 * Unow + sl.G + sg + sl.Bm + 2 * (nuNowSet.card - sufNNext) : ℕ) : ℤ) <
              ((2 * k + (nuNowSet.card - sufNNext) * (nuNowSet.card - sufNNext) : ℕ) : ℤ) := by exact_mod_cast hb.2
          push_cast at hbad
          nlinarith only [h1, hgf, hgf_eq, hHnP_z, hUz, hbad]
      rw [hf3]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Rule 4: convexity lb2!
      rw [hnu_now_eq, hq1_now_eq]
      have hnPlus_le : ((ps.drop sl.m1).map (fun p => if 1 ≤ nPrimeVal k p (clsMask k p (rfn p)) then 1 else 0)).sum ≤
          sl.nplus + sufPlusNext := by
        rw [hsplit_drop sl.m1 (d + 1) hmd, List.map_append, List.sum_append, ← hnp_eq]
        exact Nat.add_le_add_left hrem_spec.2.2 _
      have hconv := convexity_lb2 (nu := nuNowSet.card) (remN := sufNNext) (x := X.card) hX_le_nu (by omega)
      have h1_z : (rho1FinSet.card : ℤ) + (nuFinSet.card : ℤ) ^ 2 ≤ (sl.nplus : ℤ) + (sufPlusNext : ℤ) + (sl.Bm : ℤ) := by
        have h2 := horig.2.1
        have hBm_z : (((3 ^ (sl.m1 + 1) - 1) / 2 : ℕ) : ℤ) = (sl.Bm : ℤ) := by exact_mod_cast hBm.symm
        have hnp_z : ((O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
            then (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
            else (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card : ℤ) ≤
            (sl.nplus : ℤ) + (sufPlusNext : ℤ) := by
          rw [hnPlus_eq_list]; exact_mod_cast hnPlus_le
        have hnu_le_rho0 : (nuFinSet.card : ℤ) ≤ ((nuFinSet.card +
            (({0, k - 1} : Finset ℕ).filter (fun i =>
              i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card + e_wit : ℕ) : ℤ) := by
          exact_mod_cast (by omega : nuFinSet.card ≤ _)
        have hsq : (nuFinSet.card : ℤ) ^ 2 ≤ ((nuFinSet.card +
            (({0, k - 1} : Finset ℕ).filter (fun i =>
              i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card + e_wit : ℕ) : ℤ) ^ 2 := by
          nlinarith only [hnu_le_rho0, Nat.cast_nonneg (α := ℤ) nuFinSet.card]
        rw [hBm_z] at h2
        linarith only [h2, hnp_z, hsq]
      have hrho1_z : (q1NowSet.card : ℤ) + 2 * (X.card : ℤ) - (sufNNext : ℤ) ≤ (rho1FinSet.card : ℤ) := by
        have h1 : (q1NowSet.card - Y.card) + (X.card - X2.card) ≤ rho1FinSet.card := hrho1_ge
        omega
      have hcNu_eq : (if fastLt 1 nuNowSet.card = true then min sufNNext (nuNowSet.card - 1) else 0) =
          (if 1 < nuNowSet.card then min sufNNext (nuNowSet.card - 1) else 0) := by
        by_cases h : 1 < nuNowSet.card
        · simp [h, fastLt_iff.mpr h]
        · have hf : fastLt 1 nuNowSet.card = false := by
            cases hb : fastLt 1 nuNowSet.card
            · rfl
            · exact absurd (fastLt_iff.mp hb) h
          simp [h, hf]
      rw [hcNu_eq]
      cases hb : fastLt (sl.nplus + sufPlusNext + sl.Bm + sufNNext)
          (q1NowSet.card + 2 * (if 1 < nuNowSet.card then min sufNNext (nuNowSet.card - 1) else 0) +
            (nuNowSet.card - (if 1 < nuNowSet.card then min sufNNext (nuNowSet.card - 1) else 0)) *
              (nuNowSet.card - (if 1 < nuNowSet.card then min sufNNext (nuNowSet.card - 1) else 0)))
      · rfl
      · exfalso
        set cNu := if 1 < nuNowSet.card then min sufNNext (nuNowSet.card - 1) else 0
        have hlt_z : ((sl.nplus + sufPlusNext + sl.Bm + sufNNext : ℕ) : ℤ) <
            ((q1NowSet.card + 2 * cNu + (nuNowSet.card - cNu) * (nuNowSet.card - cNu) : ℕ) : ℤ) := by
          exact_mod_cast fastLt_iff.mp hb
        rw [hnu_fin_card] at h1_z
        dsimp only at hconv
        change 2 * (cNu : ℤ) + ((nuNowSet.card - cNu : ℕ) : ℤ) ^ 2 ≤ 2 * (X.card : ℤ) + ((nuNowSet.card - X.card : ℕ) : ℤ) ^ 2 at hconv
        push_cast at hlt_z
        nlinarith only [h1_z, hrho1_z, hconv, hlt_z]
    · have hf : fastLe sl.m1 (d + 1) = false := by
        cases hb : fastLe sl.m1 (d + 1)
        · rfl
        · exact absurd (fastLe_iff.mp hb) hmd
      rw [hf]; rfl
  -- Prove leafOk = true when d = ps.length!
  have hleaf_ok : ∀ (anyMask : ℕ) (slots : List GeomSlot),
      anyMask < 2 ^ k →
      (∀ i < k, anyMask.testBit i = decide (∃ p ∈ ps, i % p = rfn p)) →
      (∀ sl ∈ slots, slotMatches ps.length sl) →
      leafOk k fullMask innerMask endsMask anyMask slots = true := by
    intro anyMask slots hany_lt hany_bit hslots
    unfold leafOk
    have hcov_eq : ∀ i < k, anyMask.testBit i =
        decide (i ∈ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1)) := by
      intro i hik
      rw [hany_bit i hik, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨p, hp, hmp⟩
        have hpm := (hps_mem p).mp hp
        dsimp [rfn] at hmp; rw [dite_eq_left hpm] at hmp
        exact ⟨hik, ⟨p, hpm⟩, hmp⟩
      · rintro ⟨_, p, hmp⟩
        refine ⟨p.1, (hps_mem p.1).mpr p.2, ?_⟩
        simp only [rfn, p.2, ↓reduceDIte]; exact hmp
    have hU_eq : pc64 (maskDiff fullMask innerMask anyMask) =
        ((Finset.Icc 1 (k - 2)).filter (fun i =>
          i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card := by
      rw [hfull_eq, pc64_eq_card (by omega) (maskDiff_lt hinner_lt)]
      apply congrArg Finset.card; ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨hik, hb⟩
        rw [maskDiff_testBit hik, hinner_bit i hik, hcov_eq i hik] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          Finset.mem_filter, Finset.mem_range] at hb
        exact hb
      · rintro ⟨hI, hnc⟩
        have hik : i < k := by omega
        refine ⟨hik, ?_⟩
        rw [maskDiff_testBit hik, hinner_bit i hik, hcov_eq i hik]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          Finset.mem_filter, Finset.mem_range]
        exact ⟨hI, hnc⟩
    have hEu_eq : pc64 (maskDiff fullMask endsMask anyMask) =
        (({0, k - 1} : Finset ℕ).filter (fun i =>
          i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card := by
      rw [hfull_eq, pc64_eq_card (by omega) (maskDiff_lt hends_lt)]
      apply congrArg Finset.card; ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hik, hb⟩
        rw [maskDiff_testBit hik, hends_bit i hik, hcov_eq i hik] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          Finset.mem_filter, Finset.mem_range] at hb
        exact hb
      · rintro ⟨hE, hnc⟩
        have hik : i < k := by rcases hE with rfl | rfl <;> omega
        refine ⟨hik, ?_⟩
        rw [maskDiff_testBit hik, hends_bit i hik, hcov_eq i hik]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          Finset.mem_filter, Finset.mem_range]
        exact ⟨hE, hnc⟩
    have htry_ewit : (fastLe e_wit (pc64 (maskDiff fullMask innerMask anyMask)) &&
        fastLe (e_wit + pc64 (maskDiff fullMask endsMask anyMask)) 1 &&
        slots.all (leafSlotOk k fullMask (pc64 (maskDiff fullMask innerMask anyMask))
          (pc64 (maskDiff fullMask endsMask anyMask)) e_wit)) = true := by
      simp only [Bool.and_eq_true, fastLe_iff, List.all_eq_true]
      refine ⟨⟨by rw [hU_eq]; exact heU, by rw [hEu_eq]; exact heE⟩, fun sl hsl_mem => ?_⟩
      rcases hslots sl hsl_mem with ⟨hm1_le, hBm, h2p3, _, hsm_lt, hg1_lt, hg2_lt, hsm_bit, hg1_bit, hg2_bit, hG_eq, hnp_eq⟩
      let S : Finset ℕ := (ps.take sl.m1).toFinset
      have hS_sub : S ⊆ primesBelowFinset k := fun p hp =>
        (hps_mem p).mp (List.mem_of_mem_take (List.mem_toFinset.mp hp))
      have hS_card : S.card = sl.m1 := by
        rw [List.toFinset_card_of_nodup hps_nodup.take, List.length_take, min_eq_left hm1_le]
      let O := primesBelowFinset k \ S
      have hO_eq_drop : O = (ps.drop sl.m1).toFinset := by
        ext p; simp only [O, S, Finset.mem_sdiff, List.mem_toFinset, ← hps_mem p]
        constructor
        · rintro ⟨hp, hnt⟩
          have hp' : p ∈ ps.take sl.m1 ++ ps.drop sl.m1 := by rwa [List.take_append_drop]
          rcases List.mem_append.mp hp' with h1 | h2
          · exact absurd h1 hnt
          · exact h2
        · intro hpd
          refine ⟨List.mem_of_mem_drop hpd, fun hpt => ?_⟩
          have hnd := hps_nodup; rw [← List.take_append_drop sl.m1 ps, List.nodup_append] at hnd
          exact hnd.2.2 p hpt p hpd rfl
      have hO_nodup : (ps.drop sl.m1).Nodup := hps_nodup.drop
      have horig := hS_all S hS_sub; dsimp only at horig; rw [hS_card] at horig
      have htake_all : ps.take ps.length = ps := List.take_length
      have hnu_eq : pc64 (maskDiff fullMask sl.smask sl.ge1) =
          ((Finset.range k).filter (fun i =>
            (∃ p : primesBelowFinset k, p.1 ∈ S ∧ i % p.1 = r p % p.1) ∧
            (∀ p : primesBelowFinset k, p.1 ∈ O → i % p.1 ≠ r p % p.1))).card := by
        rw [hfull_eq, pc64_eq_card (by omega) (maskDiff_lt hsm_lt)]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hik, hb⟩
          rw [maskDiff_testBit hik, hsm_bit i hik, hg1_bit i hik, min_eq_right hm1_le, htake_all] at hb
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and] at hb
          rcases hb with ⟨⟨p, hp, hmp⟩, hall⟩
          have hpm := (hps_mem p).mp (List.mem_of_mem_take hp)
          dsimp [rfn] at hmp; rw [dite_eq_left hpm] at hmp
          refine ⟨hik, ⟨⟨p, hpm⟩, List.mem_toFinset.mpr hp, hmp⟩, fun q hqO hmq => ?_⟩
          have hqd := List.mem_toFinset.mp (hO_eq_drop ▸ hqO)
          exact hall q.1 hqd (by simp only [rfn, q.2, ↓reduceDIte]; exact hmq)
        · rintro ⟨hik, ⟨p, hpS, hmp⟩, hall⟩
          refine ⟨hik, ?_⟩
          rw [maskDiff_testBit hik, hsm_bit i hik, hg1_bit i hik, min_eq_right hm1_le, htake_all]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
          refine ⟨⟨p.1, List.mem_toFinset.mp hpS, by simp only [rfn, p.2, ↓reduceDIte]; exact hmp⟩, fun q hqd hmq => ?_⟩
          have hqm := (hps_mem q).mp (List.mem_of_mem_drop hqd)
          dsimp [rfn] at hmq; rw [dite_eq_left hqm] at hmq
          exact hall ⟨q, hqm⟩ (hO_eq_drop.symm ▸ List.mem_toFinset.mpr hqd) hmq
      have hq1_eq : pc64 (maskDiff fullMask sl.ge1 sl.ge2) =
          ((Finset.range k).filter (fun i =>
            (O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, i % p = r ⟨p, hp⟩ % p)).card = 1)).card := by
        rw [hfull_eq, pc64_eq_card (by omega) (maskDiff_lt hg1_lt)]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
        have hcnt : (O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, i % p = r ⟨p, hp⟩ % p)).card =
            (ps.drop sl.m1).countP (fun p => i % p == rfn p) := by
          rw [hO_eq_drop]
          have h1 : (ps.drop sl.m1).toFinset.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, i % p = r ⟨p, hp⟩ % p) =
              ((ps.drop sl.m1).filter (fun p => i % p == rfn p)).toFinset := by
            ext p; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, beq_iff_eq]
            constructor
            · rintro ⟨hpd, hp, hmp⟩; exact ⟨hpd, by dsimp [rfn]; rw [dite_eq_left hp]; exact hmp⟩
            · rintro ⟨hpd, hmp⟩
              have hp := (hps_mem p).mp (List.mem_of_mem_drop hpd)
              dsimp [rfn] at hmp; rw [dite_eq_left hp] at hmp; exact ⟨hpd, hp, hmp⟩
          rw [h1, List.toFinset_card_of_nodup (hO_nodup.filter _), List.countP_eq_length_filter]
        constructor
        · rintro ⟨hik, hb⟩
          rw [maskDiff_testBit hik, hg1_bit i hik, hg2_bit i hik, htake_all] at hb
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hb
          rcases hb with ⟨⟨p, hp, hmp⟩, hlt2⟩
          have hpos : 0 < (ps.drop sl.m1).countP (fun p => i % p == rfn p) :=
            List.countP_pos_iff.mpr ⟨p, hp, beq_iff_eq.mpr hmp⟩
          exact ⟨hik, by omega⟩
        · rintro ⟨hik, hc1⟩
          refine ⟨hik, ?_⟩
          rw [maskDiff_testBit hik, hg1_bit i hik, hg2_bit i hik, htake_all]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
          obtain ⟨p, hp, hmp⟩ := List.countP_pos_iff.mp (by omega : 0 < (ps.drop sl.m1).countP (fun p => i % p == rfn p))
          exact ⟨⟨p, hp, beq_iff_eq.mp hmp⟩, by omega⟩
      have hG_final : (∑ p ∈ O, ((if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
            then (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
            else (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) : ℕ) : ℤ)) +
          ((O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
            then (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
            else (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card : ℤ) = (sl.G : ℤ) := by
        rw [hG_eq, htake_all, ← Nat.cast_sum, ← Nat.cast_add]; congr 1
        have h1 : ∀ p ∈ O,
            (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
              then (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
              else (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)) =
            nPrimeVal k p (clsMask k p (rfn p)) := fun p hpO => by
          have hpm := (Finset.mem_sdiff.mp hpO).1; simp only [dite_eq_left hpm]; exact hN'p_eq p hpm
        rw [Finset.sum_congr rfl h1, Finset.card_filter]
        have h2 : ∑ p ∈ O, (if 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
              then (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
              else (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)) then 1 else 0) =
            ∑ p ∈ O, if fastLe 1 (nPrimeVal k p (clsMask k p (rfn p))) then 1 else 0 := by
          refine Finset.sum_congr rfl (fun p hpO => ?_)
          rw [h1 p hpO]
          by_cases h : 1 ≤ nPrimeVal k p (clsMask k p (rfn p))
          · simp [h, fastLe_iff.mpr h]
          · have hf : fastLe 1 (nPrimeVal k p (clsMask k p (rfn p))) = false := by
              cases hb : fastLe 1 (nPrimeVal k p (clsMask k p (rfn p)))
              · rfl
              · exact absurd (fastLe_iff.mp hb) h
            simp [h, hf]
        rw [h2, ← Finset.sum_add_distrib, hO_eq_drop, List.sum_toFinset _ hO_nodup]; rfl
      have hnp_final : (O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
            then (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
            else (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card = sl.nplus := by
        rw [hnp_eq, htake_all, Finset.card_filter, hO_eq_drop, List.sum_toFinset _ hO_nodup]
        congr 1; refine List.map_congr_left (fun p hp => ?_)
        have hpm := (hps_mem p).mp (List.mem_of_mem_drop hp)
        simp only [dite_eq_left hpm, hN'p_eq p hpm]
      set U := pc64 (maskDiff fullMask innerMask anyMask)
      set Eu := pc64 (maskDiff fullMask endsMask anyMask)
      set nu := pc64 (maskDiff fullMask sl.smask sl.ge1)
      set q1 := pc64 (maskDiff fullMask sl.ge1 sl.ge2)
      unfold leafSlotOk; dsimp only
      simp only [Bool.and_eq_true, fastLe_iff]
      have hBm_z : (((3 ^ (sl.m1 + 1) - 1) / 2 : ℕ) : ℤ) = (sl.Bm : ℤ) := by exact_mod_cast hBm.symm
      rw [← hU_eq, ← hEu_eq, ← hnu_eq, ← hq1_eq, hBm_z] at horig
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have h1 := horig.1
        set q0 := nu + Eu + e_wit
        by_cases hq0 : q0 ≤ 1
        · rw [ite_eq_left hq0, fastLe_iff]
          have hgf : geomF q0 = 1 := by unfold geomF; simp [hq0]
          rw [hgf] at h1
          have hz : ((2 * k + 2 * e_wit : ℕ) : ℤ) ≤ ((2 * U + sl.G + sl.Bm + 1 : ℕ) : ℤ) := by
            push_cast; linarith only [h1, hG_final]
          exact_mod_cast hz
        · rw [ite_eq_right hq0, fastLe_iff]
          have hgf : geomF q0 = 2 * (q0 : ℤ) - (q0 : ℤ) ^ 2 := by unfold geomF; rw [ite_eq_right hq0]
          rw [hgf] at h1
          have hz : ((2 * k + 2 * e_wit + q0 * q0 : ℕ) : ℤ) ≤ ((2 * U + sl.G + sl.Bm + 2 * q0 : ℕ) : ℤ) := by
            push_cast; nlinarith only [h1, hG_final]
          exact_mod_cast hz
      · have h2 := horig.2.1; rw [hnp_final] at h2
        have h2_nat : q1 + (nu + Eu + e_wit) ^ 2 ≤ sl.nplus + sl.Bm := by exact_mod_cast h2
        rw [sq] at h2_nat; exact h2_nat
      · rw [h2p3]; exact horig.2.2
    rw [Bool.or_eq_true]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he1 with h0 | h1
    · left; simpa [h0] using htry_ewit
    · right; simpa [h1] using htry_ewit
  -- Now prove DFS induction along remaining entries!
  have hstep_slot : ∀ (d : ℕ) (hd : d < ps.length) (sl : GeomSlot),
      slotMatches d sl →
      slotMatches (d + 1) (slotStep d (clsMask k ps[d] (rfn ps[d]))
        (nPrimeVal k ps[d] (clsMask k ps[d] (rfn ps[d])))
        (gainVal (nPrimeVal k ps[d] (clsMask k ps[d] (rfn ps[d])))) sl) := by
    intro d hd sl hsl
    rcases hsl with ⟨hm1_le, hBm, h2p3, hsgInit, hsm_lt, hg1_lt, hg2_lt, hsm_bit, hg1_bit, hg2_bit, hG_eq, hnp_eq⟩
    let p := ps[d]
    have htake_succ : ps.take (d + 1) = ps.take d ++ [p] := List.take_succ_eq_append_getElem hd
    unfold slotStep
    by_cases hdm : d < sl.m1
    · rw [ite_eq_left (fastLt_iff.mpr hdm)]
      refine ⟨hm1_le, hBm, h2p3, hsgInit, lor_lt_two_pow hsm_lt clsMask_lt, hg1_lt, hg2_lt, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hik; dsimp only
        rw [Nat.testBit_or, hsm_bit i hik, clsMask_testBit,
          min_eq_left (by omega : d ≤ sl.m1), min_eq_left (by omega : d + 1 ≤ sl.m1), htake_succ]
        simp only [List.mem_append, List.mem_singleton]
        by_cases h1 : ∃ q ∈ ps.take d, i % q = rfn q <;> by_cases h2 : i % p = rfn p <;>
          simp [h1, h2, hik, p]
      · intro i hik; dsimp only
        rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)] at hg1_bit
        rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
        exact hg1_bit i hik
      · intro i hik; dsimp only
        rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)] at hg2_bit
        rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
        exact hg2_bit i hik
      · dsimp only
        rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)] at hG_eq
        rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
        exact hG_eq
      · dsimp only
        rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)] at hnp_eq
        rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
        exact hnp_eq
    · have hf : fastLt d sl.m1 = false := by
        cases hb : fastLt d sl.m1
        · rfl
        · exact absurd (fastLt_iff.mp hb) hdm
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hdrop_succ : (ps.take (d + 1)).drop sl.m1 = (ps.take d).drop sl.m1 ++ [p] := by
        rw [htake_succ, List.drop_append_of_le_length (by rw [List.length_take]; omega)]
      refine ⟨hm1_le, hBm, h2p3, hsgInit, hsm_lt,
        lor_lt_two_pow hg1_lt clsMask_lt,
        lor_lt_two_pow hg2_lt (land_lt_two_pow hg1_lt), ?_, ?_, ?_, ?_, ?_⟩
      · intro i hik; dsimp only
        rw [min_eq_right (by omega : sl.m1 ≤ d + 1)]
        simpa [min_eq_right (by omega : sl.m1 ≤ d)] using hsm_bit i hik
      · intro i hik; dsimp only
        rw [Nat.testBit_or, hg1_bit i hik, clsMask_testBit, hdrop_succ]
        simp only [List.mem_append, List.mem_singleton]
        by_cases h1 : ∃ q ∈ (ps.take d).drop sl.m1, i % q = rfn q <;> by_cases h2 : i % p = rfn p <;>
          simp [h1, h2, hik, p]
      · intro i hik; dsimp only
        rw [Nat.testBit_or, Nat.testBit_and, hg2_bit i hik, hg1_bit i hik,
          hdrop_succ, List.countP_append, List.countP_singleton]
        by_cases h2 : i % p = rfn p
        · have hb2 : (i % p == rfn p) = true := beq_iff_eq.mpr h2
          have hcm : (clsMask k ps[d] (rfn ps[d])).testBit i = true := by
            rw [clsMask_testBit]; exact decide_eq_true ⟨hik, h2⟩
          rw [hb2, hcm, Bool.and_true]
          have hpos_iff : (∃ q ∈ (ps.take d).drop sl.m1, i % q = rfn q) ↔
              1 ≤ ((ps.take d).drop sl.m1).countP (fun q => i % q == rfn q) := by
            rw [Nat.one_le_iff_ne_zero, ne_eq, List.countP_eq_zero]
            simp [beq_iff_eq]
          by_cases hc : 1 ≤ ((ps.take d).drop sl.m1).countP (fun q => i % q == rfn q)
          · have : ∃ q ∈ (ps.take d).drop sl.m1, i % q = rfn q := hpos_iff.mpr hc
            simp [this, show 2 ≤ ((ps.take d).drop sl.m1).countP (fun q => i % q == rfn q) + 1 by omega]
          · have h0 : ((ps.take d).drop sl.m1).countP (fun q => i % q == rfn q) = 0 := by omega
            have hnot : ¬ ∃ q ∈ (ps.take d).drop sl.m1, i % q = rfn q := fun h => hc (hpos_iff.mp h)
            simp [h0, hnot]
        · have hb2 : (i % p == rfn p) = false := beq_false_of_ne h2
          have hcm : (clsMask k ps[d] (rfn ps[d])).testBit i = false := by
            rw [clsMask_testBit]; exact decide_eq_false (fun h => h2 h.2)
          rw [hb2, hcm, Bool.and_false, Bool.or_false]; simp
      · dsimp only
        rw [hdrop_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hG_eq]
      · dsimp only
        rw [hdrop_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hnp_eq]
        congr 1
        by_cases h : 1 ≤ nPrimeVal k p (clsMask k p (rfn p))
        · simp [h, fastLe_iff.mpr h, p]
        · have hf' : fastLe 1 (nPrimeVal k p (clsMask k p (rfn p))) = false := by
            cases hb : fastLe 1 (nPrimeVal k p (clsMask k p (rfn p)))
            · rfl
            · exact absurd (fastLe_iff.mp hb) h
          simp [h, hf', p]
  -- Main induction on remaining entries `entries.drop d`:
  have hmain : ∀ (rem : List PrimeEntry) (d anyMask : ℕ) (slots : List GeomSlot) (symTied : Bool) (revAcc : List ℕ),
      rem = entries.drop d → d ≤ ps.length →
      anyMask < 2 ^ k →
      (∀ i < k, anyMask.testBit i = decide (∃ p ∈ ps.take d, i % p = rfn p)) →
      (∀ sl ∈ slots, slotMatches d sl) →
      revAcc.reverse = (ps.take d).map rfn →
      (symTied = true → lexLe ((ps.drop d).map rfn) ((ps.drop d).map (fun p => revRes k p (rfn p))) = true) →
      ps.map rfn ∈ geomDfs k fullMask innerMask endsMask rem d anyMask slots symTied revAcc := by
    intro rem
    induction rem with
    | nil =>
      intro d anyMask slots symTied revAcc hrem hd hany_lt hany_bit hslots hacc _
      have hd_eq : d = ps.length := by
        have hlen0 : (entries.drop d).length = 0 := by rw [← hrem]; rfl
        rw [List.length_drop, hlen_e] at hlen0; omega
      subst hd_eq
      rw [List.take_length] at hany_bit hacc
      unfold geomDfs
      rw [ite_eq_left (hleaf_ok anyMask slots hany_lt hany_bit hslots)]
      simp [hacc]
    | cons ent rest ih =>
      intro d anyMask slots symTied revAcc hrem hd hany_lt hany_bit hslots hacc hsym
      have hd_lt : d < ps.length := by
        by_contra hge
        have : entries.drop d = [] := List.drop_eq_nil_of_le (by omega)
        rw [this] at hrem; cases hrem
      have hent_eq : ent = entries[d]'(by omega) := by
        have hdrop := List.drop_eq_getElem_cons (show d < entries.length by omega)
        rw [hdrop] at hrem; exact (List.cons.inj hrem).1
      have hrest_eq : rest = entries.drop (d + 1) := by
        have hdrop := List.drop_eq_getElem_cons (show d < entries.length by omega)
        rw [hdrop] at hrem; exact (List.cons.inj hrem).2
      have hp_eq : ent.p = ps[d] := by
        rw [hent_eq]
        have := congr_arg (fun l => l[d]?) hmap_e
        simp [List.getElem?_eq_getElem (show d < entries.length by omega),
          List.getElem?_eq_getElem hd_lt] at this
        exact this
      have hch_eq : ent.choices = (List.range ps[d]).map (fun r0 =>
          let m := clsMask k ps[d] r0; let npv := nPrimeVal k ps[d] m; (r0, m, npv, gainVal npv)) := by
        rw [hent_eq]; exact hch_e d (by omega) hd_lt
      have hsuf_eq : (ent.sufGNext, ent.sufNNext, ent.sufPlusNext) =
          (buildEntries k (ps.drop (d + 1))).2 := by
        rw [hent_eq]; exact hsuf_e d (by omega)
      unfold geomDfs
      rw [List.mem_flatMap]
      let p := ps[d]
      let r0 := rfn p
      let c := clsMask k p r0
      let npv := nPrimeVal k p c
      let gv := gainVal npv
      have hr0_lt : r0 < p := hrfn_lt p (List.getElem_mem hd_lt)
      refine ⟨(r0, c, npv, gv), ?_, ?_⟩
      · rw [hch_eq]; exact List.mem_map.mpr ⟨r0, List.mem_range.mpr hr0_lt, rfl⟩
      · dsimp only
        rw [hp_eq]
        have hnot_sym_skip : (symTied && fastLt (revRes k p r0) r0) = false := by
          cases hst : symTied
          · rfl
          · have hl := hsym hst
            have hdrop_p : ps.drop d = p :: ps.drop (d + 1) := List.drop_eq_getElem_cons hd_lt
            rw [hdrop_p] at hl
            simp only [List.map_cons, lexLe] at hl
            by_cases heq : r0 = revRes k p r0
            · rw [← heq]; simp [fastLt]
            · have hf : (r0 == revRes k p r0) = false := beq_false_of_ne heq
              rw [hf] at hl; simp only [Bool.false_eq_true, ↓reduceIte, fastLt_iff] at hl
              have hf2 : fastLt (revRes k p r0) r0 = false := by
                cases hb : fastLt (revRes k p r0) r0
                · rfl
                · have := fastLt_iff.mp hb; dsimp only [r0] at *; omega
              simp [hf2]
        rw [hnot_sym_skip]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hany'_lt : anyMask ||| c < 2 ^ k := lor_lt_two_pow hany_lt clsMask_lt
        have hany'_bit : ∀ i < k, (anyMask ||| c).testBit i =
            decide (∃ q ∈ ps.take (d + 1), i % q = rfn q) := by
          intro i hik
          rw [Nat.testBit_or, hany_bit i hik, clsMask_testBit]
          have hiff : (∃ q ∈ ps.take (d + 1), i % q = rfn q) ↔
              ((∃ q ∈ ps.take d, i % q = rfn q) ∨ i % p = r0) := by
            rw [List.take_succ_eq_append_getElem hd_lt]
            simp only [List.mem_append, List.mem_singleton, p, r0]
            constructor
            · rintro ⟨q, hL | rfl, hq⟩; exact Or.inl ⟨q, hL, hq⟩; exact Or.inr hq
            · rintro (⟨q, hL, hq⟩ | hq); exact ⟨q, Or.inl hL, hq⟩; exact ⟨ps[d], Or.inr rfl, hq⟩
          rw [Bool.eq_iff_iff]
          simp only [Bool.or_eq_true, decide_eq_true_eq, hiff, hik, true_and]
        have hslots' : ∀ sl ∈ slots.map (slotStep d c npv gv), slotMatches (d + 1) sl := by
          intro sl hsl
          rcases List.mem_map.mp hsl with ⟨sl0, hsl0, rfl⟩
          exact hstep_slot d hd_lt sl0 (hslots sl0 hsl0)
        have hnot_dead : (slots.map (slotStep d c npv gv)).any
            (slotDead k fullMask d (pc64 (maskDiff fullMask innerMask (anyMask ||| c)))
              ent.sufGNext ent.sufNNext ent.sufPlusNext) = false := by
          rw [List.any_eq_false]
          intro sl hsl
          have h1 := hslot_not_dead d hd_lt (anyMask ||| c) sl hany'_lt
            (fun i hik => by convert hany'_bit i hik) (hslots' sl hsl)
          rcases Prod.mk.inj hsuf_eq with ⟨hs1, hs2⟩
          rcases Prod.mk.inj hs2 with ⟨hs2a, hs2b⟩
          rw [hs1, hs2a, hs2b]; exact fun h => by rw [h1] at h; cases h
        rw [hnot_dead]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine ih (d + 1) (anyMask ||| c) (slots.map (slotStep d c npv gv))
          (symTied && (r0 == revRes k p r0)) (r0 :: revAcc) hrest_eq (by omega)
          hany'_lt (fun i hik => by convert hany'_bit i hik) hslots' ?_ ?_
        · rw [List.reverse_cons, hacc, List.take_succ_eq_append_getElem hd_lt, List.map_append, List.map_singleton]
        · intro hnt
          simp only [Bool.and_eq_true, beq_iff_eq] at hnt
          have hl := hsym hnt.1
          have hdrop_p : ps.drop d = p :: ps.drop (d + 1) := List.drop_eq_getElem_cons hd_lt
          rw [hdrop_p] at hl
          simp only [List.map_cons, lexLe] at hl
          rw [beq_iff_eq.mpr hnt.2] at hl
          simpa using hl
  -- Verify initial state at d = 0!
  unfold geomOptRun
  rw [hbe]; dsimp only
  have hlex_rfn : lexLe (ps.map rfn) (ps.map (fun p => revRes k p (rfn p))) = true := by
    have hm2 : ps.map (fun p => revRes k p (rfn p)) =
        (primesLt k).map (fun p => if hp : p ∈ primesBelowFinset k then revRes k p (r ⟨p, hp⟩ % p) else 0) :=
      List.map_congr_left (fun p hp => by
        have hpm := (hps_mem p).mp hp; simp only [rfn, dite_eq_left hpm])
    rw [hm2]; exact hlex
  have hsgInit_all : ∀ m1 ≤ ps.length,
      (match m1 with
      | 0 => totG
      | m + 1 => match entries[m]? with | some e => e.sufGNext | none => 0) =
      (buildEntries k (ps.drop m1)).2.1 := by
    intro m1 hm1_le
    cases m1 with
    | zero => simp [hbe]
    | succ m =>
      have hm_lt : m < entries.length := by omega
      simp only [List.getElem?_eq_getElem hm_lt]
      have hs := hsuf_e m hm_lt
      exact (Prod.mk.inj hs).1
  refine hmain entries 0 0 (initSlots entries totG) true [] (by simp) (Nat.zero_le _)
    (by positivity) (fun i _ => by simp) ?_ (by simp) (fun _ => by simpa using hlex_rfn)
  intro sl hsl
  unfold initSlots at hsl
  rcases List.mem_map.mp hsl with ⟨m1, hm1_r, rfl⟩
  dsimp only
  have hm1_le : m1 ≤ ps.length := by
    have := List.mem_range.mp hm1_r; omega
  refine ⟨hm1_le, by dsimp only; rw [pow_succ, mul_comm], rfl, by dsimp only; exact hsgInit_all m1 hm1_le,
    by positivity, by positivity, by positivity,
    fun i _ => by simp, fun i _ => by simp, fun i _ => by simp, by simp, by simp⟩

/-- **Master `geomOptRun` Soundness (`geomOptRun_sound`)**:
For EVERY `4 ≤ k ≤ 54` and EVERY residue vector `r` satisfying `CubeGeomVecFeasible k r`,
EITHER `r_list ∈ geomOptRun k` OR `rev_list ∈ geomOptRun k`! -/
theorem geomOptRun_sound {k : ℕ} (hk4 : 4 ≤ k) (hk54 : k ≤ 54)
    {r : primesBelowFinset k → ℕ} (hr : CubeGeomVecFeasible k r) :
    let rList := (primesLt k).map (fun p => if hp : p ∈ primesBelowFinset k then r ⟨p, hp⟩ % p else 0)
    let revList := (primesLt k).map (fun p => if hp : p ∈ primesBelowFinset k then revRes k p (r ⟨p, hp⟩ % p) else 0)
    rList ∈ geomOptRun k ∨ revList ∈ geomOptRun k := by
  intro rList revList
  rcases lexLe_total rList revList (by simp [rList, revList]) with h1 | h2
  · exact Or.inl (geomDfs_mem_of_feasible hk4 hk54 hr h1)
  · right
    let r' : primesBelowFinset k → ℕ := fun p => revRes k p.1 (r p)
    have hr' := cubeGeomVec_rev hk4 hr
    have hrev_eq : (primesLt k).map (fun p => if hp : p ∈ primesBelowFinset k then r' ⟨p, hp⟩ % p else 0) = revList := by
      refine List.map_congr_left (fun p hp => ?_)
      have hpm := (mem_primesLt_iff (by omega)).mp hp
      simp only [dite_eq_left hpm, r']
      have hp_pos := (mem_primesBelowFinset.mp hpm).2.pos
      have h1 : revRes k p (r ⟨p, hpm⟩) = revRes k p (r ⟨p, hpm⟩ % p) := by unfold revRes; rw [Nat.mod_mod]
      rw [h1, Nat.mod_eq_of_lt (revRes_lt hp_pos)]
    have hrev_rev_eq : (primesLt k).map (fun p => if hp : p ∈ primesBelowFinset k then revRes k p (r' ⟨p, hp⟩ % p) else 0) = rList := by
      refine List.map_congr_left (fun p hp => ?_)
      have hpm := (mem_primesLt_iff (by omega)).mp hp
      simp only [dite_eq_left hpm, r']
      have hp_pos := (mem_primesBelowFinset.mp hpm).2.pos
      have h1 : revRes k p (r ⟨p, hpm⟩) = revRes k p (r ⟨p, hpm⟩ % p) := by unfold revRes; rw [Nat.mod_mod]
      rw [h1, Nat.mod_eq_of_lt (revRes_lt hp_pos), revRes_invol hp_pos (Nat.mod_lt _ hp_pos)]
    have hmem := geomDfs_mem_of_feasible hk4 hk54 hr' (by rw [hrev_eq, hrev_rev_eq]; exact h2)
    rwa [hrev_eq] at hmem

/-! ## 5. Soundness of `GeomCert` Verifier & Pure-Kernel Discharge of `24 ≤ k ≤ 54` -/

private theorem nat_blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt]

private theorem nat_ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by
  simp

private theorem geomInsMrv_perm (k x : ℕ) : ∀ ys : List ℕ, (geomInsMrv k x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold geomInsMrv; dsimp only
    split_ifs <;> first | exact List.Perm.refl _ | exact ((geomInsMrv_perm k x ys).cons y).trans (List.Perm.swap x y ys)

private theorem geomSortMrv_perm (k : ℕ) : ∀ xs : List ℕ, (geomSortMrv k xs).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => (geomInsMrv_perm k x (geomSortMrv k xs)).trans ((geomSortMrv_perm k xs).cons x)

theorem geomIsPrimeSmall_iff (n : ℕ) : geomIsPrimeSmall n = true ↔ Nat.Prime n := by
  unfold geomIsPrimeSmall
  simp only [Bool.and_eq_true, nat_ble_iff, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    nat_blt_iff, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hn2, hall⟩
    rw [Nat.prime_def_lt']
    refine ⟨hn2, fun m hm2 hmlt hdvd => ?_⟩
    by_cases hsq : m * m ≤ n
    · rcases hall m hmlt with (h1 | h2) | h3
      · omega
      · omega
      · exact h3 (Nat.mod_eq_zero_of_dvd hdvd)
    · have hq_lt : n / m < m := by
        have : n < m * m := by omega
        exact Nat.div_lt_of_lt_mul (by omega)
      have hq_ge2 : 2 ≤ n / m := by
        have h1 : 1 < n / m := by
          by_contra hle
          have hq1 : n / m ≤ 1 := by omega
          have hm_eq := Nat.mul_div_cancel' hdvd
          nlinarith
        omega
      have hq_dvd : n / m ∣ n := Nat.div_dvd_of_dvd hdvd
      have hq_sq : (n / m) * (n / m) ≤ n := by
        have hm_eq := Nat.mul_div_cancel' hdvd
        nlinarith
      rcases hall (n / m) (by omega) with (h1 | h2) | h3
      · omega
      · omega
      · exact h3 (Nat.mod_eq_zero_of_dvd hq_dvd)
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl (Or.inl hd2)
    by_cases hsq : n < d * d
    · exact Or.inl (Or.inr hsq)
    · right; intro hmod
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private theorem geomMrvPrimes_perm (k : ℕ) :
    (geomMrvPrimes k).Perm ((List.range k).filter geomIsPrimeSmall) := by
  unfold geomMrvPrimes
  have h1 := (geomSortMrv_perm k (((List.range k).filter geomIsPrimeSmall).drop 5)).append_left
    (((List.range k).filter geomIsPrimeSmall).take 5)
  rwa [List.take_append_drop] at h1

theorem geomMrvPrimes_nodup (k : ℕ) : (geomMrvPrimes k).Nodup :=
  (geomMrvPrimes_perm k).nodup_iff.mpr ((List.nodup_range (n := k)).filter _)

theorem mem_geomMrvPrimes_iff {k p : ℕ} :
    p ∈ geomMrvPrimes k ↔ p ∈ primesBelowFinset k := by
  rw [(geomMrvPrimes_perm k).mem_iff, List.mem_filter, List.mem_range, geomIsPrimeSmall_iff,
    mem_primesBelowFinset]

theorem geomNVal_eq_card {k p r : ℕ} (hp : 0 < p) (hr : r < p) :
    ((Finset.range k).filter (fun i => i % p = r)).card = geomNVal k p r := by
  unfold geomNVal
  by_cases hrk : r < k
  · rw [ite_eq_left (nat_blt_iff.mpr hrk), ← Finset.card_range ((k - 1 - r) / p + 1)]
    symm
    refine Finset.card_bij (fun j _ => r + j * p) ?_ (fun j1 _ j2 _ h => ?_) ?_
    · intro j hj
      have hjlt : j < (k - 1 - r) / p + 1 := Finset.mem_range.mp hj
      have hjle : j ≤ (k - 1 - r) / p := by omega
      have hmul : j * p ≤ k - 1 - r := by
        have := Nat.mul_le_mul_right p hjle
        have hdm := Nat.div_mul_le_self (k - 1 - r) p
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · have : j1 * p = j2 * p := by omega
      exact mul_right_cancel₀ hp.ne' this
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hik, hmod⟩
      rw [Finset.mem_range] at hik
      have hdiv : r + (i / p) * p = i := by
        have := Nat.div_add_mod i p; rw [hmod] at this; linarith
      have hle : (i / p) * p ≤ k - 1 - r := by omega
      have hq : i / p ≤ (k - 1 - r) / p := (Nat.le_div_iff_mul_le hp).mpr hle
      exact ⟨i / p, Finset.mem_range.mpr (by omega), hdiv⟩
  · have hf : Nat.blt r k = false := by
      cases h : Nat.blt r k
      · rfl
      · exact absurd (nat_blt_iff.mp h) hrk
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hmod
    have hik := Finset.mem_range.mp hi
    have hle : i % p ≤ i := Nat.mod_le i p
    omega

private theorem geomNpVal_eq {k p : ℕ} {r : primesBelowFinset k → ℕ} (hp : p ∈ primesBelowFinset k) :
    geomNpVal k p (r ⟨p, hp⟩ % p) =
      if k ≤ p * p ∧ ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card % 3 = 1
      then ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card - 1
      else ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card := by
  have hp_pos := (mem_primesBelowFinset.mp hp).2.pos
  have hN := geomNVal_eq_card (k := k) hp_pos (Nat.mod_lt (r ⟨p, hp⟩) hp_pos)
  rw [hN]; unfold geomNpVal; dsimp only
  by_cases hc : k ≤ p * p ∧ geomNVal k p (r ⟨p, hp⟩ % p) % 3 = 1
  · have hb : (Nat.ble k (p * p) && (geomNVal k p (r ⟨p, hp⟩ % p) % 3 == 1)) = true := by
      simp [nat_ble_iff, hc.1, hc.2]
    rw [ite_eq_left hb, ite_eq_left hc]
  · have hb : (Nat.ble k (p * p) && (geomNVal k p (r ⟨p, hp⟩ % p) % 3 == 1)) = false := by
      cases h : (Nat.ble k (p * p) && (geomNVal k p (r ⟨p, hp⟩ % p) % 3 == 1))
      · rfl
      · simp only [Bool.and_eq_true, nat_ble_iff, beq_iff_eq] at h; exact absurd h hc
    rw [hb, ite_eq_right hc]; rfl

private theorem geomGainVal_eq {k p r0 : ℕ} :
    geomGainVal k p r0 = geomNpVal k p r0 + if 1 ≤ geomNpVal k p r0 then 1 else 0 := by
  unfold geomGainVal
  cases h : geomNpVal k p r0 <;> simp

private theorem geomMaxGain_mono (k p : ℕ) :
    ∀ n acc, acc ≤ geomMaxGain k p n acc
  | 0, acc => le_rfl
  | n + 1, acc => by
    unfold geomMaxGain; dsimp only
    split_ifs with h
    · exact le_trans (le_of_lt (nat_blt_iff.mp h)) (geomMaxGain_mono k p n _)
    · exact geomMaxGain_mono k p n acc

private theorem geomMaxGain_ge (k p : ℕ) :
    ∀ n acc r0, r0 < n → geomGainVal k p r0 ≤ geomMaxGain k p n acc
  | 0, _, _, h => by omega
  | n + 1, acc, r0, h => by
    unfold geomMaxGain; dsimp only
    by_cases heq : r0 = n
    · subst heq
      split_ifs with hlt
      · exact geomMaxGain_mono k p r0 _
      · have hle : geomGainVal k p r0 ≤ acc := by
          by_contra hgt; exact hlt (nat_blt_iff.mpr (by omega))
        exact le_trans hle (geomMaxGain_mono k p r0 acc)
    · exact geomMaxGain_ge k p n _ r0 (by omega)

private theorem geomHasPlus_of_ge (k p : ℕ) :
    ∀ n r0, r0 < n → 1 ≤ geomNpVal k p r0 → geomHasPlus k p n = true
  | 0, _, h, _ => by omega
  | n + 1, r0, h, hge => by
    unfold geomHasPlus
    by_cases heq : r0 = n
    · subst heq; rw [ite_eq_left (nat_ble_iff.mpr hge)]
    · split_ifs
      · rfl
      · exact geomHasPlus_of_ge k p n r0 (by omega) hge

theorem geomBuildPEntries_spec (k : ℕ) :
    ∀ (ps : List ℕ),
      let res := geomBuildPEntries k ps
      res.1.length = ps.length ∧
      (res.1.map (·.p)) = ps ∧
      (∀ (rfn : ℕ → ℕ), (∀ p ∈ ps, 0 < p ∧ rfn p < p) →
        (ps.map (fun p => geomGainVal k p (rfn p))).sum ≤ res.2.1 ∧
        (ps.map (fun p => geomNVal k p (rfn p))).sum ≤ res.2.2.1 ∧
        (ps.map (fun p => if 1 ≤ geomNpVal k p (rfn p) then 1 else 0)).sum ≤ res.2.2.2) ∧
      (∀ (d : ℕ) (hd : d < res.1.length),
        (res.1[d].sufG, res.1[d].sufN, res.1[d].sufPlus) =
          (geomBuildPEntries k (ps.drop (d + 1))).2)
  | [] => by simp [geomBuildPEntries]
  | p :: ps => by
    have ih := geomBuildPEntries_spec k ps
    rcases hb : geomBuildPEntries k ps with ⟨rest, sg, sn, sp⟩
    rw [hb] at ih; dsimp only at ih
    have hbe_c : geomBuildPEntries k (p :: ps) =
        ({ p := p, sufG := sg, sufN := sn, sufPlus := sp } :: rest,
          sg + geomMaxGain k p p 0, sn + ((k - 1) / p + 1),
          sp + if geomHasPlus k p p then 1 else 0) := by
      unfold geomBuildPEntries; rw [hb]
    rw [hbe_c]; dsimp only
    rcases ih with ⟨hlen, hmap, hsum, hsuf⟩
    refine ⟨by simp [hlen], by simp [hmap], ?_, ?_⟩
    · intro rfn hrfn
      have ⟨hp0, hrp⟩ := hrfn p (List.mem_cons_self ..)
      have hrps := hsum rfn (fun q hq => hrfn q (List.mem_cons_of_mem _ hq))
      have hg := geomMaxGain_ge k p p 0 (rfn p) hrp
      have hn : geomNVal k p (rfn p) ≤ (k - 1) / p + 1 := by
        unfold geomNVal
        split_ifs
        · exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
        · exact Nat.zero_le _
      have hpl : (if 1 ≤ geomNpVal k p (rfn p) then 1 else 0) ≤
          (if geomHasPlus k p p = true then 1 else 0) := by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (geomHasPlus_of_ge k p p (rfn p) hrp h1) h2
        · omega
        · exact le_rfl
      simp only [List.map_cons, List.sum_cons]
      exact ⟨by omega, by omega, by omega⟩
    · intro d hd
      cases d with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.zero_add, List.drop_succ_cons, List.drop_zero]
        change (sg, sn, sp) = (geomBuildPEntries k ps).2
        rw [hb]
      | succ d' =>
        simp only [List.getElem_cons_succ, List.drop_succ_cons]
        change (rest[d']'(by simp at hd; omega) |>.sufG,
          rest[d']'(by simp at hd; omega) |>.sufN,
          rest[d']'(by simp at hd; omega) |>.sufPlus) = (geomBuildPEntries k (ps.drop (d' + 1))).2
        exact hsuf d' (by simp at hd; omega)

private theorem geomCheckKids_mem (k p : ℕ) (symTied : Bool) (fn : ℕ → Bool → GeomCert → Bool) :
    ∀ (steps r0 : ℕ) (kids : List GeomCert) (r : ℕ),
      geomCheckKids k p symTied fn steps r0 kids = true →
      r0 ≤ r → r < r0 + steps →
      (symTied = true → r ≤ geomRevRes k p r) →
      ∃ c, fn r (symTied && (r == geomRevRes k p r)) c = true
  | 0, _, _, _, _, h1, h2, _ => by omega
  | steps + 1, r0, kids, r, hchk, h1, h2, hsym => by
    unfold geomCheckKids at hchk; dsimp only at hchk
    by_cases hskip : (symTied && Nat.blt (geomRevRes k p r0) r0) = true
    · rw [ite_eq_left hskip] at hchk
      have hne : r ≠ r0 := by
        rintro rfl
        simp only [Bool.and_eq_true, nat_blt_iff] at hskip
        have := hsym hskip.1; omega
      exact geomCheckKids_mem k p symTied fn steps (r0 + 1) kids r hchk (by omega) (by omega) hsym
    · have hf : (symTied && Nat.blt (geomRevRes k p r0) r0) = false := Bool.eq_false_iff.mpr hskip
      rw [hf] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      cases kids with
      | nil => simp at hchk
      | cons c cs =>
        dsimp only at hchk
        cases hfn : fn r0 (symTied && (r0 == geomRevRes k p r0)) c with
        | false => rw [hfn] at hchk; simp at hchk
        | true =>
          rw [hfn] at hchk; simp only [↓reduceIte] at hchk
          by_cases heq : r = r0
          · subst heq; exact ⟨c, hfn⟩
          · exact geomCheckKids_mem k p symTied fn steps (r0 + 1) cs r hchk (by omega) (by omega) hsym

private theorem geomAnyHitAll_iff (i : ℕ) :
    ∀ (ass : List GeomAss), geomAnyHitAll i ass = true ↔ ∃ a ∈ ass, i % a.p = a.r
  | [] => by simp [geomAnyHitAll]
  | a :: rest => by
    unfold geomAnyHitAll
    by_cases h : i % a.p = a.r
    · simp [h]
    · simp [h, geomAnyHitAll_iff i rest]

private theorem geomAnyHitLt_iff (m1 i : ℕ) :
    ∀ (ass : List GeomAss), geomAnyHitLt m1 i ass = true ↔ ∃ a ∈ ass, a.idx < m1 ∧ i % a.p = a.r
  | [] => by simp [geomAnyHitLt]
  | a :: rest => by
    unfold geomAnyHitLt
    by_cases h : a.idx < m1 ∧ i % a.p = a.r
    · have hb : (Nat.blt a.idx m1 && (i % a.p == a.r)) = true := by
        simp [nat_blt_iff, h.1, h.2]
      rw [ite_eq_left hb]; exact ⟨fun _ => ⟨a, List.mem_cons_self .., h⟩, fun _ => rfl⟩
    · have hb : (Nat.blt a.idx m1 && (i % a.p == a.r)) = false := by
        cases h' : (Nat.blt a.idx m1 && (i % a.p == a.r))
        · rfl
        · simp only [Bool.and_eq_true, nat_blt_iff, beq_iff_eq] at h'; exact absurd h' h
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, geomAnyHitLt_iff m1 i rest, List.mem_cons]
      constructor
      · rintro ⟨x, hx, hlt, hm⟩; exact ⟨x, Or.inr hx, hlt, hm⟩
      · rintro ⟨x, rfl | hx, hlt, hm⟩
        · exact absurd ⟨hlt, hm⟩ h
        · exact ⟨x, hx, hlt, hm⟩

private theorem geomAnyHitGe_iff (m1 i : ℕ) :
    ∀ (ass : List GeomAss), geomAnyHitGe m1 i ass = true ↔ ∃ a ∈ ass, m1 ≤ a.idx ∧ i % a.p = a.r
  | [] => by simp [geomAnyHitGe]
  | a :: rest => by
    unfold geomAnyHitGe
    by_cases h : m1 ≤ a.idx ∧ i % a.p = a.r
    · have hb : (Nat.ble m1 a.idx && (i % a.p == a.r)) = true := by
        simp [nat_ble_iff, h.1, h.2]
      rw [ite_eq_left hb]; exact ⟨fun _ => ⟨a, List.mem_cons_self .., h⟩, fun _ => rfl⟩
    · have hb : (Nat.ble m1 a.idx && (i % a.p == a.r)) = false := by
        cases h' : (Nat.ble m1 a.idx && (i % a.p == a.r))
        · rfl
        · simp only [Bool.and_eq_true, nat_ble_iff, beq_iff_eq] at h'; exact absurd h' h
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, geomAnyHitGe_iff m1 i rest, List.mem_cons]
      constructor
      · rintro ⟨x, hx, hle, hm⟩; exact ⟨x, Or.inr hx, hle, hm⟩
      · rintro ⟨x, rfl | hx, hle, hm⟩
        · exact absurd ⟨hle, hm⟩ h
        · exact ⟨x, hx, hle, hm⟩

private theorem geomCountUnow_eq (ass : List GeomAss) :
    ∀ n acc, geomCountUnow ass n acc =
      acc + ((Finset.Icc 1 n).filter (fun i => ¬ ∃ a ∈ ass, i % a.p = a.r)).card
  | 0, acc => by simp [geomCountUnow]
  | n + 1, acc => by
    unfold geomCountUnow
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.filter_insert]
    by_cases h : ∃ a ∈ ass, (n + 1) % a.p = a.r
    · rw [ite_eq_left ((geomAnyHitAll_iff (n + 1) ass).mpr h), ite_eq_right (not_not.mpr h),
        geomCountUnow_eq ass n acc]
    · have hf : geomAnyHitAll (n + 1) ass = false := by
        cases hb : geomAnyHitAll (n + 1) ass
        · rfl
        · exact absurd ((geomAnyHitAll_iff (n + 1) ass).mp hb) h
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_left h, Finset.card_insert_of_notMem (fun hm => hnm (Finset.mem_filter.mp hm).1),
        geomCountUnow_eq ass n (acc + 1)]
      omega

private theorem geomCountNu_eq (m1 : ℕ) (ass : List GeomAss) :
    ∀ n acc, geomCountNu m1 ass n acc =
      acc + ((Finset.range n).filter (fun i =>
        (∃ a ∈ ass, a.idx < m1 ∧ i % a.p = a.r) ∧
        (∀ a ∈ ass, m1 ≤ a.idx → i % a.p ≠ a.r))).card
  | 0, acc => by simp [geomCountNu]
  | n + 1, acc => by
    unfold geomCountNu
    rw [Finset.range_add_one, Finset.filter_insert]
    have hpred : ((geomAnyHitLt m1 n ass && !geomAnyHitGe m1 n ass) = true) ↔
        ((∃ a ∈ ass, a.idx < m1 ∧ n % a.p = a.r) ∧ (∀ a ∈ ass, m1 ≤ a.idx → n % a.p ≠ a.r)) := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', geomAnyHitLt_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun a ha hle hm => ?_⟩
        have ht := (geomAnyHitGe_iff m1 n ass).mpr ⟨a, ha, hle, hm⟩
        rw [h2] at ht; cases ht
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        cases hb : geomAnyHitGe m1 n ass
        · rfl
        · rcases (geomAnyHitGe_iff m1 n ass).mp hb with ⟨a, ha, hle, hm⟩
          exact absurd hm (h2 a ha hle)
    by_cases h : (∃ a ∈ ass, a.idx < m1 ∧ n % a.p = a.r) ∧ (∀ a ∈ ass, m1 ≤ a.idx → n % a.p ≠ a.r)
    · rw [ite_eq_left (hpred.mpr h), ite_eq_left h,
        Finset.card_insert_of_notMem (by simp), geomCountNu_eq m1 ass n (acc + 1)]
      omega
    · have hf : (geomAnyHitLt m1 n ass && !geomAnyHitGe m1 n ass) = false := by
        cases hb : geomAnyHitLt m1 n ass && !geomAnyHitGe m1 n ass
        · rfl
        · exact absurd (hpred.mp hb) h
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right h, geomCountNu_eq m1 ass n acc]

private theorem geomSumG_eq (k m1 : ℕ) :
    ∀ (ass : List GeomAss) (acc : ℕ),
      geomSumG k m1 ass acc =
        acc + (ass.map (fun a => if m1 ≤ a.idx then geomGainVal k a.p a.r else 0)).sum
  | [], acc => by simp [geomSumG]
  | a :: rest, acc => by
    unfold geomSumG
    by_cases h : m1 ≤ a.idx
    · rw [ite_eq_left (nat_ble_iff.mpr h), geomSumG_eq k m1 rest (acc + geomGainVal k a.p a.r)]
      simp [h]; omega
    · have hf : Nat.ble m1 a.idx = false := by
        cases hb : Nat.ble m1 a.idx
        · rfl
        · exact absurd (nat_ble_iff.mp hb) h
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [geomSumG_eq k m1 rest acc]; simp [h]

private theorem geomSumNplus_eq (k m1 : ℕ) :
    ∀ (ass : List GeomAss) (acc : ℕ),
      geomSumNplus k m1 ass acc =
        acc + (ass.map (fun a => if m1 ≤ a.idx ∧ 1 ≤ geomNpVal k a.p a.r then 1 else 0)).sum
  | [], acc => by simp [geomSumNplus]
  | a :: rest, acc => by
    unfold geomSumNplus
    by_cases h : m1 ≤ a.idx ∧ 1 ≤ geomNpVal k a.p a.r
    · have hb : (Nat.ble m1 a.idx && Nat.ble 1 (geomNpVal k a.p a.r)) = true := by
        simp [nat_ble_iff, h.1, h.2]
      rw [ite_eq_left hb, geomSumNplus_eq k m1 rest (acc + 1)]
      simp [h]; omega
    · have hb : (Nat.ble m1 a.idx && Nat.ble 1 (geomNpVal k a.p a.r)) = false := by
        cases hb' : (Nat.ble m1 a.idx && Nat.ble 1 (geomNpVal k a.p a.r))
        · rfl
        · simp only [Bool.and_eq_true, nat_ble_iff] at hb'; exact absurd hb' h
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [geomSumNplus_eq k m1 rest acc]; simp [h]

/-- State invariant at depth `d` of `geomMrvPrimes k` for assigned/wildcard prime residues. -/
def GeomAssValid (k : ℕ) (r : primesBelowFinset k → ℕ) (d : ℕ) (ass : List GeomAss) (wildN : ℕ) : Prop :=
  let ps := geomMrvPrimes k
  let rfn : ℕ → ℕ := fun p => if hp : p ∈ primesBelowFinset k then r ⟨p, hp⟩ % p else 0
  (ass.map (·.idx)).Nodup ∧
  (∀ a ∈ ass, ∃ (h : a.idx < ps.length), a.idx < d ∧ a.p = ps[a.idx] ∧ a.r = rfn ps[a.idx]) ∧
  (∀ j < d, j ∉ ass.map (·.idx) →
    5 ≤ j ∧
    ∀ (hj : j < ps.length),
      geomNpVal k ps[j] (rfn ps[j]) = 0 ∧
      geomNVal k ps[j] (rfn ps[j]) ≤ 1) ∧
  wildN = ((Finset.range d).filter (fun j => j ∉ ass.map (·.idx))).card

set_option maxHeartbeats 1600000 in
/-- Universal soundness of `geomCheckLeaf` across ALL `6 ≤ k ≤ 54` (whenever `m1 ≤ (geomMrvPrimes k).length`):
if `CubeGeomVecFeasible k r` and `GeomAssValid k r d ass wildN`, then `geomCheckLeaf` cannot return `true`. -/
theorem geomCheckLeaf_infeasible {k : ℕ} (hk6 : 6 ≤ k) (hk54 : k ≤ 54)
    {r : primesBelowFinset k → ℕ} (hr : CubeGeomVecFeasible k r)
    {d sufGd sufNd sufPd : ℕ} {ass : List GeomAss} {wildN m1 rule : ℕ}
    (hm1_le_len : m1 ≤ (geomMrvPrimes k).length)
    (hd : d ≤ (geomMrvPrimes k).length)
    (hsuf_d : (sufGd, sufNd, sufPd) = (geomBuildPEntries k ((geomMrvPrimes k).drop d)).2)
    (hval : GeomAssValid k r d ass wildN)
    (hleaf : geomCheckLeaf k (geomBuildPEntries k (geomMrvPrimes k)).1
      (geomBuildPEntries k (geomMrvPrimes k)).2.1 d sufGd sufNd sufPd ass wildN m1 rule = true) :
    False := by
  classical
  let ps := geomMrvPrimes k
  have hps_nd : ps.Nodup := geomMrvPrimes_nodup k
  have hps_mem : ∀ p, p ∈ ps ↔ p ∈ primesBelowFinset k := fun _ => mem_geomMrvPrimes_iff
  let rfn : ℕ → ℕ := fun p => if hp : p ∈ primesBelowFinset k then r ⟨p, hp⟩ % p else 0
  have hrfn_prop : ∀ p ∈ ps, 0 < p ∧ rfn p < p := by
    intro p hp; have hpm := (hps_mem p).mp hp
    have hp0 := (mem_primesBelowFinset.mp hpm).2.pos
    exact ⟨hp0, by dsimp [rfn]; rw [dite_eq_left hpm]; exact Nat.mod_lt _ hp0⟩
  rcases hr with ⟨e_wit, he1, heU, heE, hS_all⟩
  rcases hbe : geomBuildPEntries k ps with ⟨entries, totG, totN, totP⟩
  change geomCheckLeaf k (geomBuildPEntries k ps).1 (geomBuildPEntries k ps).2.1 d sufGd sufNd sufPd ass wildN m1 rule = true at hleaf
  rw [hbe] at hleaf; dsimp only at hleaf
  have hspec := geomBuildPEntries_spec k ps
  rw [hbe] at hspec; dsimp only at hspec
  rcases hspec with ⟨hlen_e, hmap_e, hsum_e, hsuf_e⟩
  -- Helper: countHits2Ge spec for acc = 0!
  have hhits2 : ∀ (m1 i : ℕ) (ass : List GeomAss),
      geomCountHits2Ge m1 i ass 0 =
        min 2 (ass.countP (fun a => Nat.ble m1 a.idx && (i % a.p == a.r))) := by
    intro m1 i ass
    have haux : ∀ (xs : List GeomAss) (acc : ℕ), acc ≤ 1 →
        geomCountHits2Ge m1 i xs acc =
          min 2 (acc + xs.countP (fun a => Nat.ble m1 a.idx && (i % a.p == a.r))) := by
      intro xs; induction xs with
      | nil => intro acc h; unfold geomCountHits2Ge; simp; omega
      | cons a rest ih =>
        intro acc hacc; unfold geomCountHits2Ge; rw [List.countP_cons]
        by_cases h : (Nat.ble m1 a.idx && (i % a.p == a.r)) = true
        · rw [ite_eq_left h, h]; simp only [↓reduceIte]
          by_cases ha1 : acc = 1
          · subst ha1; simp; omega
          · have h0 : acc = 0 := by omega
            subst h0
            have hne : ((0 : ℕ) == 1) = false := rfl
            rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ih 1 (by omega)]
            simp only [Nat.min_def]; split_ifs <;> omega
        · have hf : (Nat.ble m1 a.idx && (i % a.p == a.r)) = false := Bool.eq_false_iff.mpr h
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih acc hacc
    simpa using haux ass 0 (by omega)
  have hnuQ1_eq : ∀ (m1 : ℕ) (ass : List GeomAss) (n nu0 q10 : ℕ),
      geomCountNuQ1 m1 ass n nu0 q10 =
        (nu0 + ((Finset.range n).filter (fun i =>
            (∃ a ∈ ass, a.idx < m1 ∧ i % a.p = a.r) ∧
            (∀ a ∈ ass, m1 ≤ a.idx → i % a.p ≠ a.r))).card,
         q10 + ((Finset.range n).filter (fun i =>
            ass.countP (fun a => Nat.ble m1 a.idx && (i % a.p == a.r)) = 1)).card) := by
    intro m1 ass n; induction n with
    | zero => intro nu0 q10; simp [geomCountNuQ1]
    | succ n ih =>
      intro nu0 q10; unfold geomCountNuQ1
      rw [hhits2, Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
      set cnt := ass.countP (fun a => Nat.ble m1 a.idx && (n % a.p == a.r))
      have hcnt0_iff : cnt = 0 ↔ ∀ a ∈ ass, m1 ≤ a.idx → n % a.p ≠ a.r := by
        simp only [cnt, List.countP_eq_zero, Bool.and_eq_true, nat_ble_iff, beq_iff_eq, not_and]
      rcases hc_cases : cnt with _ | _ | c2
      · simp only [Nat.min_eq_right (by omega : 0 ≤ 2)]
        have hnone : ∀ a ∈ ass, m1 ≤ a.idx → n % a.p ≠ a.r := hcnt0_iff.mp hc_cases
        rw [ite_eq_right (by omega : ¬ (0 : ℕ) = 1)]
        by_cases hS : ∃ a ∈ ass, a.idx < m1 ∧ n % a.p = a.r
        · rw [ite_eq_left ((geomAnyHitLt_iff m1 n ass).mpr hS), ite_eq_left ⟨hS, hnone⟩,
            Finset.card_insert_of_notMem (by simp), ih (nu0 + 1) q10]
          exact Prod.ext (by omega) rfl
        · have hf : geomAnyHitLt m1 n ass = false := by
            cases hb : geomAnyHitLt m1 n ass
            · rfl
            · exact absurd ((geomAnyHitLt_iff m1 n ass).mp hb) hS
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right (fun hp => hS hp.1), ih nu0 q10]
      · simp only [Nat.min_eq_right (by omega : 1 ≤ 2)]
        have hnot0 : ¬ (∀ a ∈ ass, m1 ≤ a.idx → n % a.p ≠ a.r) := fun h => by
          have := hcnt0_iff.mpr h; omega
        rw [ite_eq_right (fun hp => hnot0 hp.2)]
        simp only [↓reduceIte, Finset.card_insert_of_notMem (by simp : n ∉ Finset.filter _ (Finset.range n))]
        rw [ih nu0 (q10 + 1)]
        exact Prod.ext rfl (by omega)
      · simp only [Nat.min_eq_left (by omega : 2 ≤ c2 + 2)]
        have hnot0 : ¬ (∀ a ∈ ass, m1 ≤ a.idx → n % a.p ≠ a.r) := fun h => by
          have := hcnt0_iff.mpr h; omega
        rw [ite_eq_right (fun hp => hnot0 hp.2), ite_eq_right (by omega : ¬ (c2 + 2 : ℕ) = 1), ih nu0 q10]
  have hm1_le5 : m1 ≤ 5 := by
    by_contra hgt
    have hl := hleaf; unfold geomCheckLeaf at hl
    rw [ite_eq_left (nat_blt_iff.mpr (by omega : 5 < m1))] at hl; cases hl
  have hfm5 : Nat.blt 5 m1 = false := by
    cases hb : Nat.blt 5 m1
    · rfl
    · have := nat_blt_iff.mp hb; omega
  change m1 ≤ ps.length at hm1_le_len
  change d ≤ ps.length at hd
  change (sufGd, sufNd, sufPd) = (geomBuildPEntries k (ps.drop d)).2 at hsuf_d
  -- Core leaf impossibility proof!
  suffices hfalse : False from hfalse
  by_cases _hdummy : True
  swap; · exact absurd trivial _hdummy
  ·
    -- Instantiate CubeGeomVecFeasible on S = (ps.take m1).toFinset!
    let S : Finset ℕ := (ps.take m1).toFinset
    have hS_sub : S ⊆ primesBelowFinset k := fun p hp =>
      (hps_mem p).mp (List.mem_of_mem_take (List.mem_toFinset.mp hp))
    have hS_card : S.card = m1 := by
      rw [List.toFinset_card_of_nodup hps_nd.take, List.length_take, min_eq_left hm1_le_len]
    let O := primesBelowFinset k \ S
    have hO_eq_drop : O = (ps.drop m1).toFinset := by
      ext p; simp only [O, S, Finset.mem_sdiff, List.mem_toFinset, ← hps_mem p]
      constructor
      · rintro ⟨hp, hnt⟩
        have hp' : p ∈ ps.take m1 ++ ps.drop m1 := by rwa [List.take_append_drop]
        exact (List.mem_append.mp hp').resolve_left hnt
      · intro hpd
        refine ⟨List.mem_of_mem_drop hpd, fun hpt => ?_⟩
        have hnd := hps_nd; rw [← List.take_append_drop m1 ps, List.nodup_append] at hnd
        exact hnd.2.2 p hpt p hpd rfl
    have hO_nd : (ps.drop m1).Nodup := hps_nd.drop
    have horig := hS_all S hS_sub; dsimp only at horig; rw [hS_card] at horig
    have hBm_eq : geomBmVal m1 = (3 ^ (m1 + 1) - 1) / 2 := by
      interval_cases m1 <;> decide
    have hQcap_spec : ∀ q : ℕ, q * (q + 1) ≤ 2 * 3 ^ m1 → q ≤ geomQcapVal m1 := by
      intro q hq; interval_cases m1 <;> simp only [geomQcapVal] at hq ⊢ <;> nlinarith
    rcases hval with ⟨hass_nd, hass_spec, hwild_spec, hwild_card⟩
    -- Partition indices `m1 ≤ j < ps.length` into assigned (`O_ass`) vs unassigned (`O_wild ∪ O_rem`)!
    let assIdxSet : Finset ℕ := (ass.map (·.idx)).toFinset
    let O_idx_ass : Finset ℕ := assIdxSet.filter (fun j => m1 ≤ j)
    let O_idx_wild : Finset ℕ := (Finset.range d).filter (fun j => j ∉ ass.map (·.idx) ∧ m1 ≤ j)
    let O_idx_rem : Finset ℕ := Finset.Ico (max d m1) ps.length
    have hps_inj : ∀ j1 j2 (h1 : j1 < ps.length) (h2 : j2 < ps.length), ps[j1]'h1 = ps[j2]'h2 → j1 = j2 :=
      fun j1 j2 h1 h2 heq => (List.Nodup.getElem_inj_iff hps_nd).mp heq
    have hrem_spec := (geomBuildPEntries_spec k (ps.drop d)).2.2.1 rfn (fun p hp => hrfn_prop p (List.mem_of_mem_drop hp))
    rw [← hsuf_d] at hrem_spec; dsimp only at hrem_spec
    -- Bound on U_actual ≤ geomCountUnow ass (k - 2) 0
    have hU_le : ((Finset.Icc 1 (k - 2)).filter (fun i =>
        i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card ≤
        geomCountUnow ass (k - 2) 0 := by
      rw [geomCountUnow_eq, Nat.zero_add]
      refine Finset.card_le_card (fun i hi => ?_)
      rcases Finset.mem_filter.mp hi with ⟨hI, hnc⟩
      refine Finset.mem_filter.mpr ⟨hI, fun ⟨a, ha, hmod⟩ => hnc ?_⟩
      rcases hass_spec a ha with ⟨hj_lt, _, hap, har⟩
      have hpm := (hps_mem ps[a.idx]).mp (List.getElem_mem hj_lt)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hI).2; omega), ⟨ps[a.idx], hpm⟩, ?_⟩
      rw [hap, har] at hmod; dsimp [rfn] at hmod; rwa [dite_eq_left hpm] at hmod
    -- Exact formula for O-side `H + nPlus` in terms of `geomGainVal` on `ps.drop m1`!
    have hG_O_eq : (∑ p ∈ O, ((if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
        then (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
        else (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) : ℕ))) +
      (O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
        then (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
        else (if hp : p ∈ primesBelowFinset k then
          ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card =
      ((ps.drop m1).map (fun p => geomGainVal k p (rfn p))).sum := by
      have h1 : ∀ p ∈ O,
          (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
            then (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
            else (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)) =
          geomNpVal k p (rfn p) := fun p hpO => by
        have hpm := (Finset.mem_sdiff.mp hpO).1
        simp only [dite_eq_left hpm, rfn]
        exact (geomNpVal_eq hpm).symm
      rw [Finset.sum_congr rfl h1, Finset.card_filter]
      have h2 : ∑ p ∈ O, (if 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
            then (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
            else (if hp : p ∈ primesBelowFinset k then
              ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)) then 1 else 0) =
          ∑ p ∈ O, if 1 ≤ geomNpVal k p (rfn p) then 1 else 0 :=
        Finset.sum_congr rfl (fun p hpO => by rw [h1 p hpO])
      rw [h2, ← Finset.sum_add_distrib, hO_eq_drop, List.sum_toFinset _ hO_nd]
      congr 1; refine List.map_congr_left (fun p _ => geomGainVal_eq.symm)
    -- Bound on `((ps.drop m1).map (fun p => geomGainVal k p (rfn p))).sum ≤ geomSumG k m1 ass 0 + sg`!
    let sg := if Nat.ble m1 d then sufGd else geomGetSufGAt entries totG m1
    have hG_le : ((ps.drop m1).map (fun p => geomGainVal k p (rfn p))).sum ≤
        geomSumG k m1 ass 0 + sg := by
      rw [geomSumG_eq, Nat.zero_add]
      by_cases hmd : m1 ≤ d
      · have hsg_eq : sg = sufGd := by dsimp [sg]; rw [ite_eq_left (nat_ble_iff.mpr hmd)]
        rw [hsg_eq]
        have hsplit : ps.drop m1 = (ps.take d).drop m1 ++ ps.drop d := by
          conv_lhs => rw [← List.take_append_drop d ps]
          rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
        rw [hsplit, List.map_append, List.sum_append]
        have htake_le : (((ps.take d).drop m1).map (fun p => geomGainVal k p (rfn p))).sum ≤
            (ass.map (fun a => if m1 ≤ a.idx then geomGainVal k a.p a.r else 0)).sum := by
          -- Every element in `(ps.take d).drop m1` is `ps[j]` for `m1 ≤ j < d`: either in `ass` or wildcard (`gain = 0`)!
          have h1 : (((ps.take d).drop m1).map (fun p => geomGainVal k p (rfn p))).sum =
              ∑ j ∈ Finset.Ico m1 d, if h : j < ps.length then geomGainVal k ps[j] (rfn ps[j]) else 0 := by
            have htd : (ps.take d).drop m1 = (List.range (d - m1)).map (fun t =>
                if h : m1 + t < ps.length then ps[m1 + t] else 0) := by
              refine List.ext_getElem (by simp; omega) (fun t h1 h2 => ?_)
              simp [List.getElem_drop, List.getElem_take, show m1 + t < ps.length by simp at h1; omega]
            rw [htd, List.map_map, ← List.sum_toFinset _ (List.nodup_range (n := d - m1))]
            refine Finset.sum_bij (fun t _ => m1 + t) (fun t ht => by
              have := List.mem_range.mp (List.mem_toFinset.mp ht); exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
              (fun _ _ _ _ h => by omega) (fun j hj => by
                rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
                exact ⟨j - m1, List.mem_toFinset.mpr (List.mem_range.mpr (by omega)), by omega⟩)
              (fun t ht => by
                have htl : m1 + t < ps.length := by
                  have := List.mem_range.mp (List.mem_toFinset.mp ht); omega
                simp only [Function.comp_apply, dif_pos htl])
          have h2 : (ass.map (fun a => if m1 ≤ a.idx then geomGainVal k a.p a.r else 0)).sum =
              ∑ a ∈ ass.toFinset, if m1 ≤ a.idx then geomGainVal k a.p a.r else 0 := by
            have hnd_a : ass.Nodup := List.Nodup.of_map (·.idx) hass_nd
            rw [← List.sum_toFinset _ hnd_a]
          rw [h1, h2]
          -- Inject non-zero terms of `Finset.Ico m1 d` into `ass.toFinset`!
          have hfilt : ∑ j ∈ Finset.Ico m1 d, (if h : j < ps.length then geomGainVal k ps[j] (rfn ps[j]) else 0) =
              ∑ j ∈ (Finset.Ico m1 d).filter (fun j => j ∈ ass.map (·.idx)),
                if h : j < ps.length then geomGainVal k ps[j] (rfn ps[j]) else 0 := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun j hj hnot => ?_)
            have hjb := Finset.mem_Ico.mp hj
            have hnotm : j ∉ ass.map (·.idx) := fun hm => hnot (Finset.mem_filter.mpr ⟨hj, hm⟩)
            split_ifs with hlt
            · have hw := (hwild_spec j hjb.2 hnotm).2 hlt
              rw [geomGainVal_eq, hw.1]; rfl
            · rfl
          rw [hfilt]
          have hnd_a : ass.Nodup := List.Nodup.of_map (·.idx) hass_nd
          have hbij_eq : ∑ j ∈ (Finset.Ico m1 d).filter (fun j => j ∈ ass.map (·.idx)),
                (if h : j < ps.length then geomGainVal k ps[j] (rfn ps[j]) else 0) =
              ∑ a ∈ ass.toFinset.filter (fun a => m1 ≤ a.idx), geomGainVal k a.p a.r := by
            symm
            refine Finset.sum_bij (fun a _ => a.idx) ?_ ?_ ?_ ?_
            · intro a ha
              rcases Finset.mem_filter.mp ha with ⟨ham, hge⟩
              have ham' := List.mem_toFinset.mp ham
              rcases hass_spec a ham' with ⟨_, hlt, _, _⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hlt⟩, List.mem_map.mpr ⟨a, ham', rfl⟩⟩
            · intro a1 h1 a2 h2 heq
              have h1m := List.mem_toFinset.mp (Finset.mem_filter.mp h1).1
              have h2m := List.mem_toFinset.mp (Finset.mem_filter.mp h2).1
              rcases hass_spec a1 h1m with ⟨h1lt, _, hp1, hr1⟩
              rcases hass_spec a2 h2m with ⟨h2lt, _, hp2, hr2⟩
              cases a1; cases a2; dsimp only at heq hp1 hr1 hp2 hr2
              subst heq; exact congrArg₂ (GeomAss.mk _) (hp1.trans hp2.symm) (hr1.trans hr2.symm)
            · intro j hj
              rcases Finset.mem_filter.mp hj with ⟨hI, hmem⟩
              rcases List.mem_map.mp hmem with ⟨a, ham, rfl⟩
              exact ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ham, (Finset.mem_Ico.mp hI).1⟩, rfl⟩
            · intro a ha
              have ham' := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
              rcases hass_spec a ham' with ⟨hlt, _, hap, har⟩
              rw [dif_pos hlt, hap, har]
          rw [hbij_eq, ← Finset.sum_filter]
        exact Nat.add_le_add htake_le hrem_spec.1
      · have hdm : d < m1 := by omega
        have hsg_eq : sg = geomGetSufGAt entries totG m1 := by
          dsimp [sg]; have hf : Nat.ble m1 d = false := by
            cases hb : Nat.ble m1 d
            · rfl
            · exact absurd (nat_ble_iff.mp hb) hmd
          rw [hf]; rfl
        rw [hsg_eq]
        have hget : geomGetSufGAt entries totG m1 = (geomBuildPEntries k (ps.drop m1)).2.1 := by
          cases m1 with
          | zero => simp [geomGetSufGAt, hbe]
          | succ m =>
            have hm_lt : m < entries.length := by omega
            unfold geomGetSufGAt; dsimp only; rw [List.getElem?_eq_getElem hm_lt]; dsimp only
            exact (Prod.mk.inj (hsuf_e m hm_lt)).1
        rw [hget]
        have hm1_spec := (geomBuildPEntries_spec k (ps.drop m1)).2.2.1 rfn (fun p hp => hrfn_prop p (List.mem_of_mem_drop hp))
        exact le_trans hm1_spec.1 (Nat.le_add_left _ _)
    -- Check the 4 pruning rules!
    let remN := sufNd + wildN
    by_cases hr1 : rule = 1
    · subst hr1
      unfold geomCheckLeaf at hleaf
      rw [hfm5] at hleaf; simp only [Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, nat_blt_iff] at hleaf
      have h1 := horig.1
      have hgf := geomF_le_one (((Finset.range k).filter (fun i =>
        (∃ p : primesBelowFinset k, p.1 ∈ S ∧ i % p.1 = r p % p.1) ∧
        (∀ p : primesBelowFinset k, p.1 ∈ O → i % p.1 ≠ r p % p.1))).card +
        (({0, k - 1} : Finset ℕ).filter (fun i =>
          i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card + e_wit)
      have hBm_z : (((3 ^ (m1 + 1) - 1) / 2 : ℕ) : ℤ) = (geomBmVal m1 : ℤ) := by exact_mod_cast hBm_eq.symm
      have hUz : (((Finset.Icc 1 (k - 2)).filter (fun i =>
          i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card : ℤ) ≤
          (geomCountUnow ass (k - 2) 0 : ℤ) := by exact_mod_cast hU_le
      have hGz : (∑ p ∈ O, ((if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
          then (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
          else (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) : ℕ) : ℤ)) +
        ((O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
          then (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
          else (if hp : p ∈ primesBelowFinset k then
            ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card : ℤ) ≤
          (geomSumG k m1 ass 0 : ℤ) + (sg : ℤ) := by
        rw [← Nat.cast_sum, ← Nat.cast_add, hG_O_eq]; exact_mod_cast hG_le
      rw [hBm_z] at h1
      have hlt_z : (2 * geomCountUnow ass (k - 2) 0 + geomSumG k m1 ass 0 + sg + geomBmVal m1 + 1 : ℤ) < (2 * k : ℤ) := by
        exact_mod_cast hleaf
      linarith only [h1, hgf, hUz, hGz, hlt_z]
    · have hf1 : (rule == 1) = false := beq_false_of_ne hr1
      have hmd : m1 ≤ d := by
        by_contra hlt
        have hl := hleaf; unfold geomCheckLeaf at hl
        rw [hfm5, hf1] at hl; simp only [Bool.false_eq_true, ↓reduceIte] at hl
        rw [ite_eq_left (nat_blt_iff.mpr (by omega : d < m1))] at hl; cases hl
      have hfdm : Nat.blt d m1 = false := by
        cases hb : Nat.blt d m1
        · rfl
        · have := nat_blt_iff.mp hb; omega
      have hsg_eq : sg = sufGd := by dsimp [sg]; rw [ite_eq_left (nat_ble_iff.mpr hmd)]
      -- Now m1 ≤ d ≤ ps.length! Establish exact O_ass vs O_unass decomposition!
      -- Since every j < min d 5 is in ass, and m1 ≤ 5 and m1 ≤ d, EVERY j < m1 is in ass!
      have hS_in_ass : ∀ j < m1, j ∈ ass.map (·.idx) := by
        intro j hj; by_contra hnot
        have := (hwild_spec j (by omega) hnot).1; omega
      let O_ass : Finset ℕ := (ass.toFinset.filter (fun a => m1 ≤ a.idx)).image (·.p)
      let O_unass : Finset ℕ := O \ O_ass
      have hO_ass_sub : O_ass ⊆ O := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        rcases Finset.mem_filter.mp ha with ⟨ham, hge⟩
        rcases hass_spec a (List.mem_toFinset.mp ham) with ⟨hlt, _, hap, _⟩
        rw [hO_eq_drop, List.mem_toFinset, hap]
        have hdrop : ps[a.idx]'hlt = (ps.drop m1)[a.idx - m1]'(by rw [List.length_drop]; omega) := by
          rw [List.getElem_drop]; congr 1; omega
        rw [hdrop]; exact List.getElem_mem _
      have hO_disj : Disjoint O_ass O_unass := Finset.disjoint_sdiff
      have hO_union : O = O_ass ∪ O_unass := (Finset.union_sdiff_of_subset hO_ass_sub).symm
      -- Total hits from O_unass on Finset.range k is ≤ sufNd + wildN = remN!
      have hrem_hits_le : ∑ p ∈ O_unass,
          ((Finset.range k).filter (fun i => i % p = rfn p)).card ≤ remN := by
        have hO_unass_sub : O_unass ⊆
            ((Finset.range d).filter (fun j => j ∉ ass.map (·.idx))).image (fun j => if h : j < ps.length then ps[j] else 0) ∪
            (ps.drop d).toFinset := by
          intro p hp
          rcases Finset.mem_sdiff.mp hp with ⟨hpO, hpna⟩
          rw [hO_eq_drop, List.mem_toFinset] at hpO
          obtain ⟨t, ht, hpt⟩ := List.getElem_of_mem hpO
          rw [List.length_drop] at ht; rw [List.getElem_drop] at hpt
          set j := m1 + t
          have hj_lt : j < ps.length := by omega
          by_cases hjd : j < d
          · apply Finset.mem_union_left
            refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjd, fun hmem => hpna ?_⟩, ?_⟩
            · rcases List.mem_map.mp hmem with ⟨a, ham, ha_eq⟩
              rcases hass_spec a ham with ⟨_, _, hap, _⟩
              have hpa : a.p = p := by rw [hap, ← hpt]; congr 1
              exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ham, by omega⟩, hpa⟩
            · rw [dif_pos hj_lt, hpt]
          · apply Finset.mem_union_right
            rw [List.mem_toFinset]
            have hdp : p = (ps.drop d)[j - d]'(by rw [List.length_drop]; omega) := by
              rw [List.getElem_drop, ← hpt]; congr 1; omega
            rw [hdp]; exact List.getElem_mem _
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun p => ((Finset.range k).filter (fun i => i % p = rfn p)).card)
          hO_unass_sub (fun _ _ _ => Nat.zero_le _)
        have h2 : ∑ p ∈ (((Finset.range d).filter (fun j => j ∉ ass.map (·.idx))).image
              (fun j => if h : j < ps.length then ps[j] else 0)) ∪ (ps.drop d).toFinset,
              ((Finset.range k).filter (fun i => i % p = rfn p)).card ≤
            (∑ p ∈ ((Finset.range d).filter (fun j => j ∉ ass.map (·.idx))).image
              (fun j => if h : j < ps.length then ps[j] else 0),
              ((Finset.range k).filter (fun i => i % p = rfn p)).card) +
            ∑ p ∈ (ps.drop d).toFinset, ((Finset.range k).filter (fun i => i % p = rfn p)).card := by
          have hui := Finset.sum_union_inter
            (s₁ := ((Finset.range d).filter (fun j => j ∉ ass.map (·.idx))).image
              (fun j => if h : j < ps.length then ps[j] else 0))
            (s₂ := (ps.drop d).toFinset)
            (f := fun p => ((Finset.range k).filter (fun i => i % p = rfn p)).card)
          omega
        have hwild_le : ∑ p ∈ ((Finset.range d).filter (fun j => j ∉ ass.map (·.idx))).image
              (fun j => if h : j < ps.length then ps[j] else 0),
              ((Finset.range k).filter (fun i => i % p = rfn p)).card ≤ wildN := by
          rw [hwild_card]
          have h1w : ∑ p ∈ ((Finset.range d).filter (fun j => j ∉ ass.map (·.idx))).image
                (fun j => if h : j < ps.length then ps[j] else 0),
                ((Finset.range k).filter (fun i => i % p = rfn p)).card ≤
              ∑ j ∈ (Finset.range d).filter (fun j => j ∉ ass.map (·.idx)),
                ((Finset.range k).filter (fun i => i % (if h : j < ps.length then ps[j] else 0) =
                  rfn (if h : j < ps.length then ps[j] else 0))).card :=
            Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
          have h2w : ∑ j ∈ (Finset.range d).filter (fun j => j ∉ ass.map (·.idx)),
                ((Finset.range k).filter (fun i => i % (if h : j < ps.length then ps[j] else 0) =
                  rfn (if h : j < ps.length then ps[j] else 0))).card ≤
              ∑ _j ∈ (Finset.range d).filter (fun j => j ∉ ass.map (·.idx)), 1 := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            rcases Finset.mem_filter.mp hj with ⟨hjr, hnot⟩
            have hjlt : j < ps.length := by have := Finset.mem_range.mp hjr; omega
            rw [dite_eq_left hjlt]
            have hpr := hrfn_prop ps[j] (List.getElem_mem hjlt)
            rw [geomNVal_eq_card hpr.1 hpr.2]
            exact ((hwild_spec j (Finset.mem_range.mp hjr) hnot).2 hjlt).2
          simpa using le_trans h1w h2w
        have hdrop_le : ∑ p ∈ (ps.drop d).toFinset, ((Finset.range k).filter (fun i => i % p = rfn p)).card ≤ sufNd := by
          rw [List.sum_toFinset _ hps_nd.drop]
          have hmap_eq : (ps.drop d).map (fun p => ((Finset.range k).filter (fun i => i % p = rfn p)).card) =
              (ps.drop d).map (fun p => geomNVal k p (rfn p)) := by
            refine List.map_congr_left (fun p hp => ?_)
            have hpr := hrfn_prop p (List.mem_of_mem_drop hp)
            exact geomNVal_eq_card hpr.1 hpr.2
          rw [hmap_eq]; exact hrem_spec.2.1
        dsimp [remN]; omega
      -- Bridge `S`-hit and `O_ass`-hit with `ass`!
      have hS_hit_iff : ∀ i, (∃ a ∈ ass, a.idx < m1 ∧ i % a.p = a.r) ↔
          (∃ p : primesBelowFinset k, p.1 ∈ S ∧ i % p.1 = r p % p.1) := by
        intro i; constructor
        · rintro ⟨a, ha, hlt, hm⟩
          rcases hass_spec a ha with ⟨hjlt, _, hap, har⟩
          have hpm := (hps_mem ps[a.idx]).mp (List.getElem_mem hjlt)
          refine ⟨⟨ps[a.idx], hpm⟩, ?_, ?_⟩
          · dsimp only; rw [List.mem_toFinset]
            have ht : ps[a.idx]'hjlt = (ps.take m1)[a.idx]'(by rw [List.length_take]; omega) := by
              rw [List.getElem_take]
            rw [ht]; exact List.getElem_mem _
          · rw [hap, har] at hm; dsimp [rfn] at hm; rwa [dite_eq_left hpm] at hm
        · rintro ⟨p, hpS, hm⟩
          rw [List.mem_toFinset] at hpS
          obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hpS
          rw [List.length_take] at hj; rw [List.getElem_take] at hpj
          have hjm1 : j < m1 := by omega
          rcases List.mem_map.mp (hS_in_ass j hjm1) with ⟨a, ha, rfl⟩
          rcases hass_spec a ha with ⟨hjlt, _, hap, har⟩
          refine ⟨a, ha, hjm1, ?_⟩
          rw [hap, har, hpj]; simp only [rfn, p.2, ↓reduceDIte]; exact hm
      have hOass_hit_iff : ∀ i, (∃ a ∈ ass, m1 ≤ a.idx ∧ i % a.p = a.r) ↔
          (∃ p ∈ O_ass, i % p = rfn p) := by
        intro i; constructor
        · rintro ⟨a, ha, hge, hm⟩
          rcases hass_spec a ha with ⟨_, _, hap, har⟩
          refine ⟨a.p, Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, hge⟩, rfl⟩, ?_⟩
          rw [hap] at hm ⊢; rw [har] at hm; exact hm
        · rintro ⟨p, hp, hm⟩
          rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
          rcases Finset.mem_filter.mp ha with ⟨ham, hge⟩
          have ham' := List.mem_toFinset.mp ham
          rcases hass_spec a ham' with ⟨_, _, hap, har⟩
          exact ⟨a, ham', hge, by rw [hap, har]; rw [hap] at hm; exact hm⟩
      have hOass_cnt_eq : ∀ i, ass.countP (fun a => Nat.ble m1 a.idx && (i % a.p == a.r)) =
          (O_ass.filter (fun p => i % p = rfn p)).card := by
        intro i
        have hnd_a : ass.Nodup := List.Nodup.of_map (·.idx) hass_nd
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd_a.filter _)]
        refine Finset.card_bij (fun a _ => a.p) ?_ ?_ ?_
        · intro a ha
          have haf := List.mem_filter.mp (List.mem_toFinset.mp ha)
          simp only [Bool.and_eq_true, nat_ble_iff, beq_iff_eq] at haf
          rcases hass_spec a haf.1 with ⟨_, _, hap, har⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr haf.1, haf.2.1⟩, rfl⟩, ?_⟩
          rw [hap] at haf ⊢; rw [har] at haf; exact haf.2.2
        · intro a1 h1 a2 h2 heq
          have h1m := (List.mem_filter.mp (List.mem_toFinset.mp h1)).1
          have h2m := (List.mem_filter.mp (List.mem_toFinset.mp h2)).1
          rcases hass_spec a1 h1m with ⟨h1lt, _, hp1, hr1⟩
          rcases hass_spec a2 h2m with ⟨h2lt, _, hp2, hr2⟩
          have hidx_eq : a1.idx = a2.idx := hps_inj a1.idx a2.idx h1lt h2lt (hp1.symm.trans (heq.trans hp2))
          cases a1; cases a2; dsimp only at hidx_eq hp1 hr1 hp2 hr2
          subst hidx_eq; exact congrArg₂ (GeomAss.mk _) (hp1.trans hp2.symm) (hr1.trans hr2.symm)
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpO, hmod⟩
          rcases Finset.mem_image.mp hpO with ⟨a, ha, rfl⟩
          rcases Finset.mem_filter.mp ha with ⟨ham, hge⟩
          have ham' := List.mem_toFinset.mp ham
          rcases hass_spec a ham' with ⟨_, _, hap, har⟩
          refine ⟨a, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ham', ?_⟩), rfl⟩
          simp only [Bool.and_eq_true, nat_ble_iff, beq_iff_eq]
          exact ⟨hge, by rw [hap, har]; rw [hap] at hmod; exact hmod⟩
      -- Define Nu_ass, Nu_actual, Q1_ass, Q1_actual, X (nu hits), X2 (nu hit ≥ 2), Y (q1 hits)!
      let nuNowSet := (Finset.range k).filter (fun i =>
        (∃ a ∈ ass, a.idx < m1 ∧ i % a.p = a.r) ∧ (∀ a ∈ ass, m1 ≤ a.idx → i % a.p ≠ a.r))
      let nuFinSet := (Finset.range k).filter (fun i =>
        (∃ p : primesBelowFinset k, p.1 ∈ S ∧ i % p.1 = r p % p.1) ∧
        (∀ p : primesBelowFinset k, p.1 ∈ O → i % p.1 ≠ r p % p.1))
      let q1NowSet := (Finset.range k).filter (fun i =>
        ass.countP (fun a => Nat.ble m1 a.idx && (i % a.p == a.r)) = 1)
      let rho1FinSet := (Finset.range k).filter (fun i =>
        (O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, i % p = r ⟨p, hp⟩ % p)).card = 1)
      let X := nuNowSet \ nuFinSet
      let X2 := X.filter (fun i => 2 ≤ (O_unass.filter (fun p => i % p = rfn p)).card)
      let Y := q1NowSet.filter (fun i => 1 ≤ (O_unass.filter (fun p => i % p = rfn p)).card)
      have hnu_sub : nuFinSet ⊆ nuNowSet := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hir, hS, hO⟩
        refine Finset.mem_filter.mpr ⟨hir, (hS_hit_iff i).mpr hS, fun a ha hge hm => ?_⟩
        obtain ⟨p, hpOa, hmp⟩ := (hOass_hit_iff i).mp ⟨a, ha, hge, hm⟩
        have hpO := hO_ass_sub hpOa
        have hpm := (Finset.mem_sdiff.mp hpO).1
        dsimp [rfn] at hmp; rw [dite_eq_left hpm] at hmp
        exact hO ⟨p, hpm⟩ hpO hmp
      have hX_le_nu : X.card ≤ nuNowSet.card := Finset.card_le_card Finset.sdiff_subset
      have hnu_fin_card : nuFinSet.card = nuNowSet.card - X.card := by
        have := Finset.card_sdiff_add_card_eq_card hnu_sub; dsimp only [X]; omega
      have hX_hit_ge1 : ∀ i ∈ X, 1 ≤ (O_unass.filter (fun p => i % p = rfn p)).card := by
        intro i hi
        rcases Finset.mem_sdiff.mp hi with ⟨hiN, hiNF⟩
        rcases Finset.mem_filter.mp hiN with ⟨hir, hS_a, hO_a⟩
        have hS := (hS_hit_iff i).mp hS_a
        by_contra hlt
        have h0 : (O_unass.filter (fun p => i % p = rfn p)).card = 0 := by omega
        apply hiNF
        refine Finset.mem_filter.mpr ⟨hir, hS, fun p hpO hmp => ?_⟩
        have hmp' : i % p.1 = rfn p.1 := by simp only [rfn, p.2, ↓reduceDIte]; exact hmp
        rcases Finset.mem_union.mp (hO_union ▸ hpO) with hpA | hpU
        · rcases (hOass_hit_iff i).mpr ⟨p.1, hpA, hmp'⟩ with ⟨a, ha, hge, hma⟩
          exact hO_a a ha hge hma
        · have hpos : 0 < (O_unass.filter (fun p => i % p = rfn p)).card :=
            Finset.card_pos.mpr ⟨p.1, Finset.mem_filter.mpr ⟨hpU, hmp'⟩⟩
          omega
      have hXY_disj : Disjoint X Y := by
        rw [Finset.disjoint_left]; intro i hiX hiY
        have hiN := (Finset.mem_sdiff.mp hiX).1
        have hiQ := (Finset.mem_filter.mp hiY).1
        have h0 : (O_ass.filter (fun p => i % p = rfn p)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hmp
          rcases (hOass_hit_iff i).mpr ⟨p, hp, hmp⟩ with ⟨a, ha, hge, hma⟩
          exact (Finset.mem_filter.mp hiN).2.2 a ha hge hma
        have h1 : (O_ass.filter (fun p => i % p = rfn p)).card = 1 := by
          rw [← hOass_cnt_eq]; exact (Finset.mem_filter.mp hiQ).2
        omega
      -- Double counting hits from O_unass: X.card + X2.card + Y.card ≤ remN!
      have hhits_dc : X.card + X2.card + Y.card ≤ remN := by
        have hswap : ∑ i ∈ Finset.range k, (O_unass.filter (fun p => i % p = rfn p)).card =
            ∑ p ∈ O_unass, ((Finset.range k).filter (fun i => i % p = rfn p)).card := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
        have hXY_sub : X ∪ Y ⊆ Finset.range k := by
          intro i hi; rcases Finset.mem_union.mp hi with h1 | h2
          · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
        have h1 : ∑ i ∈ X ∪ Y, (O_unass.filter (fun p => i % p = rfn p)).card ≤
            ∑ i ∈ Finset.range k, (O_unass.filter (fun p => i % p = rfn p)).card :=
          Finset.sum_le_sum_of_subset_of_nonneg hXY_sub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_union hXY_disj] at h1
        have hX_lb : X.card + X2.card ≤ ∑ i ∈ X, (O_unass.filter (fun p => i % p = rfn p)).card := by
          have hXsplit : X = X2 ∪ (X \ X2) := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
          have hdisj2 : Disjoint X2 (X \ X2) := Finset.disjoint_sdiff
          have hc : X.card = X2.card + (X \ X2).card := by
            conv_lhs => rw [hXsplit]
            exact Finset.card_union_of_disjoint hdisj2
          have h2 : ∑ i ∈ X2, 2 ≤ ∑ i ∈ X2, (O_unass.filter (fun p => i % p = rfn p)).card :=
            Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
          have h3 : ∑ i ∈ X \ X2, 1 ≤ ∑ i ∈ X \ X2, (O_unass.filter (fun p => i % p = rfn p)).card :=
            Finset.sum_le_sum (fun i hi => hX_hit_ge1 i (Finset.mem_sdiff.mp hi).1)
          conv_rhs => rw [hXsplit, Finset.sum_union hdisj2]
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2 h3
          omega
        have hY_lb : Y.card ≤ ∑ i ∈ Y, (O_unass.filter (fun p => i % p = rfn p)).card := by
          calc Y.card = ∑ _i ∈ Y, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
        omega
      have hrho0_ge : nuNowSet.card - remN ≤ nuFinSet.card +
          (({0, k - 1} : Finset ℕ).filter (fun i =>
            i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card + e_wit := by
        omega
      have hnuNow_eq : geomCountNu m1 ass k 0 = nuNowSet.card := by
        rw [geomCountNu_eq, Nat.zero_add]
      unfold geomCheckLeaf at hleaf
      rw [hfm5, hf1, hfdm] at hleaf; simp only [Bool.false_eq_true, ↓reduceIte] at hleaf
      by_cases hr2 : rule = 2
      · subst hr2; simp only [beq_self_eq_true, ↓reduceIte, nat_blt_iff, hnuNow_eq] at hleaf
        have h2 := hQcap_spec _ horig.2.2
        dsimp only [nuFinSet, O] at hrho0_ge
        omega
      · have hf2 : (rule == 2) = false := beq_false_of_ne hr2
        rw [hf2] at hleaf; simp only [Bool.false_eq_true, ↓reduceIte] at hleaf
        by_cases hr3 : rule = 3
        · subst hr3; simp only [beq_self_eq_true, ↓reduceIte, hnuNow_eq] at hleaf
          have hsg_rw : (if Nat.ble m1 d = true then sufGd else geomGetSufGAt entries totG m1) = sufGd := hsg_eq
          rw [hsg_rw] at hleaf
          have h1 := horig.1
          have hgf := geomF_antitone hrho0_ge
          have hBm_z : (((3 ^ (m1 + 1) - 1) / 2 : ℕ) : ℤ) = (geomBmVal m1 : ℤ) := by exact_mod_cast hBm_eq.symm
          have hUz : (((Finset.Icc 1 (k - 2)).filter (fun i =>
              i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card : ℤ) ≤
              (geomCountUnow ass (k - 2) 0 : ℤ) := by exact_mod_cast hU_le
          have hGz : (∑ p ∈ O, ((if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
              then (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
              else (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) : ℕ) : ℤ)) +
            ((O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
              then (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
              else (if hp : p ∈ primesBelowFinset k then
                ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card : ℤ) ≤
              (geomSumG k m1 ass 0 : ℤ) + (sufGd : ℤ) := by
            rw [← Nat.cast_sum, ← Nat.cast_add, hG_O_eq, ← hsg_eq]; exact_mod_cast hG_le
          rw [hBm_z] at h1
          set q0 := nuNowSet.card - remN
          by_cases hq0 : q0 ≤ 1
          · rw [ite_eq_left (nat_ble_iff.mpr hq0)] at hleaf
            have hlt := nat_blt_iff.mp hleaf
            have hgf1 : geomF q0 = 1 := by unfold geomF; simp [hq0]
            rw [hgf1] at hgf
            have hlt_z : ((2 * geomCountUnow ass (k - 2) 0 + geomSumG k m1 ass 0 + sufGd + geomBmVal m1 + 1 : ℕ) : ℤ) < ((2 * k : ℕ) : ℤ) := by
              exact_mod_cast hlt
            push_cast at hlt_z
            linarith only [h1, hgf, hUz, hGz, hlt_z]
          · have hfq0 : Nat.ble q0 1 = false := by
              cases hb : Nat.ble q0 1
              · rfl
              · exact absurd (nat_ble_iff.mp hb) hq0
            rw [hfq0] at hleaf; simp only [Bool.false_eq_true, ↓reduceIte, nat_blt_iff] at hleaf
            have hgf2 : geomF q0 = 2 * (q0 : ℤ) - (q0 : ℤ) ^ 2 := by unfold geomF; rw [ite_eq_right hq0]
            rw [hgf2] at hgf
            have hlt_z : ((2 * geomCountUnow ass (k - 2) 0 + geomSumG k m1 ass 0 + sufGd + geomBmVal m1 + 2 * q0 : ℕ) : ℤ) <
                ((2 * k + q0 * q0 : ℕ) : ℤ) := by exact_mod_cast hleaf
            push_cast at hlt_z
            nlinarith only [h1, hgf, hUz, hGz, hlt_z]
        · have hf3 : (rule == 3) = false := beq_false_of_ne hr3
          rw [hf3] at hleaf; simp only [Bool.false_eq_true, ↓reduceIte] at hleaf
          by_cases hr4 : rule = 4
          · subst hr4; simp only [beq_self_eq_true, ↓reduceIte] at hleaf
            rw [hnuQ1_eq, Nat.zero_add, Nat.zero_add] at hleaf
            dsimp only at hleaf
            -- Exact nPlus bound!
            have hnPlus_eq : (O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
                  ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
                then (if hp : p ∈ primesBelowFinset k then
                  ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
                else (if hp : p ∈ primesBelowFinset k then
                  ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card =
                ((ps.drop m1).map (fun p => if 1 ≤ geomNpVal k p (rfn p) then 1 else 0)).sum := by
              rw [Finset.card_filter, hO_eq_drop, List.sum_toFinset _ hO_nd]
              congr 1; refine List.map_congr_left (fun p hp => ?_)
              have hpm := (hps_mem p).mp (List.mem_of_mem_drop hp)
              simp only [dite_eq_left hpm, rfn, geomNpVal_eq hpm]
            have hnPlus_le : ((ps.drop m1).map (fun p => if 1 ≤ geomNpVal k p (rfn p) then 1 else 0)).sum ≤
                geomSumNplus k m1 ass 0 + sufPd := by
              rw [geomSumNplus_eq, Nat.zero_add]
              have hsplit : ps.drop m1 = (ps.take d).drop m1 ++ ps.drop d := by
                conv_lhs => rw [← List.take_append_drop d ps]
                rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
              rw [hsplit, List.map_append, List.sum_append]
              have htake_le : (((ps.take d).drop m1).map (fun p => if 1 ≤ geomNpVal k p (rfn p) then 1 else 0)).sum ≤
                  (ass.map (fun a => if m1 ≤ a.idx ∧ 1 ≤ geomNpVal k a.p a.r then 1 else 0)).sum := by
                have h1 : (((ps.take d).drop m1).map (fun p => if 1 ≤ geomNpVal k p (rfn p) then 1 else 0)).sum =
                    ∑ j ∈ Finset.Ico m1 d, if h : j < ps.length then (if 1 ≤ geomNpVal k ps[j] (rfn ps[j]) then 1 else 0) else 0 := by
                  have htd : (ps.take d).drop m1 = (List.range (d - m1)).map (fun t =>
                      if h : m1 + t < ps.length then ps[m1 + t] else 0) := by
                    refine List.ext_getElem (by simp; omega) (fun t h1 h2 => ?_)
                    simp [List.getElem_drop, List.getElem_take, show m1 + t < ps.length by simp at h1; omega]
                  rw [htd, List.map_map, ← List.sum_toFinset _ (List.nodup_range (n := d - m1))]
                  refine Finset.sum_bij (fun t _ => m1 + t) (fun t ht => by
                    have := List.mem_range.mp (List.mem_toFinset.mp ht); exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
                    (fun _ _ _ _ h => by omega) (fun j hj => by
                      rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
                      exact ⟨j - m1, List.mem_toFinset.mpr (List.mem_range.mpr (by omega)), by omega⟩)
                    (fun t ht => by
                have htl : m1 + t < ps.length := by
                  have := List.mem_range.mp (List.mem_toFinset.mp ht); omega
                simp only [Function.comp_apply, dif_pos htl])
                have hnd_a : ass.Nodup := List.Nodup.of_map (·.idx) hass_nd
                have h2 : (ass.map (fun a => if m1 ≤ a.idx ∧ 1 ≤ geomNpVal k a.p a.r then 1 else 0)).sum =
                    ∑ a ∈ ass.toFinset.filter (fun a => m1 ≤ a.idx), if 1 ≤ geomNpVal k a.p a.r then 1 else 0 := by
                  rw [← List.sum_toFinset _ hnd_a, Finset.sum_filter]
                  refine Finset.sum_congr rfl (fun a _ => by by_cases h1 : m1 ≤ a.idx <;> simp [h1])
                rw [h1, h2]
                have hfilt : ∑ j ∈ Finset.Ico m1 d, (if h : j < ps.length then (if 1 ≤ geomNpVal k ps[j] (rfn ps[j]) then 1 else 0) else 0) =
                    ∑ j ∈ (Finset.Ico m1 d).filter (fun j => j ∈ ass.map (·.idx)),
                      if h : j < ps.length then (if 1 ≤ geomNpVal k ps[j] (rfn ps[j]) then 1 else 0) else 0 := by
                  symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun j hj hnot => ?_)
                  have hjb := Finset.mem_Ico.mp hj
                  have hnotm : j ∉ ass.map (·.idx) := fun hm => hnot (Finset.mem_filter.mpr ⟨hj, hm⟩)
                  by_cases hlt : j < ps.length
                  · rw [dite_eq_left hlt]
                    have hw := (hwild_spec j hjb.2 hnotm).2 hlt; rw [hw.1]; decide
                  · rw [dite_eq_right hlt]
                rw [hfilt]
                apply le_of_eq; symm
                refine Finset.sum_bij (fun a _ => a.idx) ?_ ?_ ?_ ?_
                · intro a ha
                  rcases Finset.mem_filter.mp ha with ⟨ham, hge⟩
                  have ham' := List.mem_toFinset.mp ham
                  rcases hass_spec a ham' with ⟨_, hlt, _, _⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hlt⟩, List.mem_map.mpr ⟨a, ham', rfl⟩⟩
                · intro a1 h1 a2 h2 heq
                  have h1m := List.mem_toFinset.mp (Finset.mem_filter.mp h1).1
                  have h2m := List.mem_toFinset.mp (Finset.mem_filter.mp h2).1
                  rcases hass_spec a1 h1m with ⟨h1lt, _, hp1, hr1⟩
                  rcases hass_spec a2 h2m with ⟨h2lt, _, hp2, hr2⟩
                  cases a1; cases a2; dsimp only at heq hp1 hr1 hp2 hr2
                  subst heq; exact congrArg₂ (GeomAss.mk _) (hp1.trans hp2.symm) (hr1.trans hr2.symm)
                · intro j hj
                  rcases Finset.mem_filter.mp hj with ⟨hI, hmem⟩
                  rcases List.mem_map.mp hmem with ⟨a, ham, rfl⟩
                  exact ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ham, (Finset.mem_Ico.mp hI).1⟩, rfl⟩
                · intro a ha
                  have ham' := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
                  rcases hass_spec a ham' with ⟨hlt, _, hap, har⟩
                  rw [dif_pos hlt, hap, har]
              exact Nat.add_le_add htake_le hrem_spec.2.2
            -- Disjoint union into rho1FinSet: (q1NowSet \ Y) ∪ (X \ X2) ⊆ rho1FinSet!
            have hO_card_split : ∀ i,
                (O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, i % p = r ⟨p, hp⟩ % p)).card =
                (O_ass.filter (fun p => i % p = rfn p)).card + (O_unass.filter (fun p => i % p = rfn p)).card := by
              intro i
              have heq1 : O.filter (fun p => ∃ hp : p ∈ primesBelowFinset k, i % p = r ⟨p, hp⟩ % p) =
                  O.filter (fun p => i % p = rfn p) := by
                ext p; simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hpO, hpm, hm⟩; exact ⟨hpO, by dsimp [rfn]; rw [dite_eq_left hpm]; exact hm⟩
                · rintro ⟨hpO, hm⟩
                  have hpm := (Finset.mem_sdiff.mp hpO).1
                  dsimp [rfn] at hm; rw [dite_eq_left hpm] at hm; exact ⟨hpO, hpm, hm⟩
              rw [heq1, hO_union, Finset.filter_union, Finset.card_union_of_disjoint
                (Finset.disjoint_filter_filter hO_disj)]
            have hrho1_ge : (q1NowSet \ Y).card + (X \ X2).card ≤ rho1FinSet.card := by
              have hdisj_sub : Disjoint (q1NowSet \ Y) (X \ X2) := by
                rw [Finset.disjoint_left]; intro i h1 h2
                have hiN := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1
                have hiQ := (Finset.mem_sdiff.mp h1).1
                have h0 : (O_ass.filter (fun p => i % p = rfn p)).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro p hp hmp
                  rcases (hOass_hit_iff i).mpr ⟨p, hp, hmp⟩ with ⟨a, ha, hge, hma⟩
                  exact (Finset.mem_filter.mp hiN).2.2 a ha hge hma
                have h1' : (O_ass.filter (fun p => i % p = rfn p)).card = 1 := by
                  rw [← hOass_cnt_eq]; exact (Finset.mem_filter.mp hiQ).2
                omega
              rw [← Finset.card_union_of_disjoint hdisj_sub]
              refine Finset.card_le_card (fun i hi => ?_)
              rcases Finset.mem_union.mp hi with h1 | h2
              · rcases Finset.mem_sdiff.mp h1 with ⟨hiQ, hinY⟩
                have hir := (Finset.mem_filter.mp hiQ).1
                have hcA : (O_ass.filter (fun p => i % p = rfn p)).card = 1 := by
                  rw [← hOass_cnt_eq]; exact (Finset.mem_filter.mp hiQ).2
                have hcU : (O_unass.filter (fun p => i % p = rfn p)).card = 0 := by
                  by_contra hne
                  exact hinY (Finset.mem_filter.mpr ⟨hiQ, by omega⟩)
                refine Finset.mem_filter.mpr ⟨hir, by rw [hO_card_split, hcA, hcU]⟩
              · rcases Finset.mem_sdiff.mp h2 with ⟨hiX, hinX2⟩
                have hiN := (Finset.mem_sdiff.mp hiX).1
                have hir := (Finset.mem_filter.mp hiN).1
                have hcA : (O_ass.filter (fun p => i % p = rfn p)).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro p hp hmp
                  rcases (hOass_hit_iff i).mpr ⟨p, hp, hmp⟩ with ⟨a, ha, hge, hma⟩
                  exact (Finset.mem_filter.mp hiN).2.2 a ha hge hma
                have hge1 := hX_hit_ge1 i hiX
                have hlt2 : ¬ (2 ≤ (O_unass.filter (fun p => i % p = rfn p)).card) := fun h2' =>
                  hinX2 (Finset.mem_filter.mpr ⟨hiX, h2'⟩)
                refine Finset.mem_filter.mpr ⟨hir, by rw [hO_card_split, hcA]; omega⟩
            have hq1_card : (q1NowSet \ Y).card = q1NowSet.card - Y.card := by
              have hsub : Y ⊆ q1NowSet := Finset.filter_subset _ _
              have := Finset.card_sdiff_add_card_eq_card hsub; omega
            have hX2_card : (X \ X2).card = X.card - X2.card := by
              have hsub : X2 ⊆ X := Finset.filter_subset _ _
              have := Finset.card_sdiff_add_card_eq_card hsub; omega
            have hrho1_z : (q1NowSet.card : ℤ) + 2 * (X.card : ℤ) - (remN : ℤ) ≤ (rho1FinSet.card : ℤ) := by
              have : (q1NowSet.card - Y.card) + (X.card - X2.card) ≤ rho1FinSet.card := by
                rwa [← hq1_card, ← hX2_card]
              have hY_le : Y.card ≤ q1NowSet.card := Finset.card_le_card (Finset.filter_subset _ _)
              have hX2_le : X2.card ≤ X.card := Finset.card_le_card (Finset.filter_subset _ _)
              omega
            have hconv := convexity_lb2 (nu := nuNowSet.card) (remN := remN) (x := X.card) hX_le_nu (by omega)
            have h1_z : (rho1FinSet.card : ℤ) + (nuFinSet.card : ℤ) ^ 2 ≤
                (geomSumNplus k m1 ass 0 : ℤ) + (sufPd : ℤ) + (geomBmVal m1 : ℤ) := by
              have h2 := horig.2.1
              have hBm_z : (((3 ^ (m1 + 1) - 1) / 2 : ℕ) : ℤ) = (geomBmVal m1 : ℤ) := by exact_mod_cast hBm_eq.symm
              have hnp_z : ((O.filter (fun p => 1 ≤ (if k ≤ p * p ∧ (if hp : p ∈ primesBelowFinset k then
                    ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) % 3 = 1
                  then (if hp : p ∈ primesBelowFinset k then
                    ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0) - 1
                  else (if hp : p ∈ primesBelowFinset k then
                    ((Finset.range k).filter (fun i => i % p = r ⟨p, hp⟩ % p)).card else 0)))).card : ℤ) ≤
                  (geomSumNplus k m1 ass 0 : ℤ) + (sufPd : ℤ) := by
                rw [hnPlus_eq]; exact_mod_cast hnPlus_le
              have hnu_le_rho0 : (nuFinSet.card : ℤ) ≤ ((nuFinSet.card +
                  (({0, k - 1} : Finset ℕ).filter (fun i =>
                    i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card + e_wit : ℕ) : ℤ) := by
                exact_mod_cast (by omega : nuFinSet.card ≤ _)
              have hsq : (nuFinSet.card : ℤ) ^ 2 ≤ ((nuFinSet.card +
                  (({0, k - 1} : Finset ℕ).filter (fun i =>
                    i ∉ (Finset.range k).filter (fun i => ∃ p : primesBelowFinset k, i % p.1 = r p % p.1))).card + e_wit : ℕ) : ℤ) ^ 2 := by
                nlinarith
              rw [hBm_z] at h2; linarith
            have hcnu_eq : (if Nat.blt 1 nuNowSet.card = true then
                (if Nat.ble (nuNowSet.card - 1) remN = true then nuNowSet.card - 1 else remN) else 0) =
                (if 1 < nuNowSet.card then min remN (nuNowSet.card - 1) else 0) := by
              by_cases h1 : 1 < nuNowSet.card
              · rw [ite_eq_left (nat_blt_iff.mpr h1), ite_eq_left h1]
                by_cases h2 : nuNowSet.card - 1 ≤ remN
                · rw [ite_eq_left (nat_ble_iff.mpr h2), min_eq_right h2]
                · have hf : Nat.ble (nuNowSet.card - 1) remN = false := by
                    cases hb : Nat.ble (nuNowSet.card - 1) remN
                    · rfl
                    · exact absurd (nat_ble_iff.mp hb) h2
                  rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; exact (min_eq_left (by omega)).symm
              · have hf : Nat.blt 1 nuNowSet.card = false := by
                  cases hb : Nat.blt 1 nuNowSet.card
                  · rfl
                  · exact absurd (nat_blt_iff.mp hb) h1
                rw [hf]; simp [h1]
            have hlt := nat_blt_iff.mp hleaf
            rw [hcnu_eq] at hlt
            set cNu := if 1 < nuNowSet.card then min remN (nuNowSet.card - 1) else 0
            have hlt_z : ((geomSumNplus k m1 ass 0 + sufPd + geomBmVal m1 + remN : ℕ) : ℤ) <
                ((q1NowSet.card + 2 * cNu + (nuNowSet.card - cNu) * (nuNowSet.card - cNu) : ℕ) : ℤ) := by
              exact_mod_cast hlt
            rw [hnu_fin_card] at h1_z
            dsimp only at hconv
            change 2 * (cNu : ℤ) + ((nuNowSet.card - cNu : ℕ) : ℤ) ^ 2 ≤ 2 * (X.card : ℤ) + ((nuNowSet.card - X.card : ℕ) : ℤ) ^ 2 at hconv
            push_cast at hlt_z
            nlinarith only [h1_z, hrho1_z, hconv, hlt_z]
          · have hf4 : (rule == 4) = false := beq_false_of_ne hr4
            rw [hf4] at hleaf; simp at hleaf

set_option maxHeartbeats 800000 in
/-- Master soundness of the `GeomCert` refutation verifier (`geomVerifyK_infeasible`):
If `geomVerifyK k c = true` for `24 ≤ k ≤ 54`, then `¬ CubeGeomFeasible k`. -/
theorem geomVerifyK_infeasible {k : ℕ} (hk24 : 24 ≤ k) (hk54 : k ≤ 54) {c : GeomCert}
    (hc : geomVerifyK k c = true) : ¬ CubeGeomFeasible k := by
  classical
  intro ⟨r, hr⟩
  let ps := geomMrvPrimes k
  have hps_nd : ps.Nodup := geomMrvPrimes_nodup k
  have hps_mem : ∀ p, p ∈ ps ↔ p ∈ primesBelowFinset k := fun _ => mem_geomMrvPrimes_iff
  have hps_len5 : 5 ≤ ps.length := by
    have hsub : ({2, 3, 5, 7, 11} : Finset ℕ) ⊆ primesBelowFinset k := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        exact mem_primesBelowFinset.mpr ⟨by omega, by decide⟩
    have hc1 : ({2, 3, 5, 7, 11} : Finset ℕ).card ≤ (primesBelowFinset k).card := Finset.card_le_card hsub
    have hps_eq : ps.toFinset = primesBelowFinset k := by ext p; simp [hps_mem]
    have hlen_eq : ps.length = (primesBelowFinset k).card := by
      rw [← hps_eq, List.toFinset_card_of_nodup hps_nd]
    have hc5 : ({2, 3, 5, 7, 11} : Finset ℕ).card = 5 := by decide
    omega
  -- Reduce by reverse symmetry so `lexLe (ps.map rfn) (ps.map (revRes k · (rfn ·))) = true`
  suffices hlex_imp : ∀ (r0 : primesBelowFinset k → ℕ), CubeGeomVecFeasible k r0 →
      lexLe (ps.map (fun p => if hp : p ∈ primesBelowFinset k then r0 ⟨p, hp⟩ % p else 0))
            (ps.map (fun p => if hp : p ∈ primesBelowFinset k then revRes k p (r0 ⟨p, hp⟩ % p) else 0)) = true →
      False by
    let rList := ps.map (fun p => if hp : p ∈ primesBelowFinset k then r ⟨p, hp⟩ % p else 0)
    let revList := ps.map (fun p => if hp : p ∈ primesBelowFinset k then revRes k p (r ⟨p, hp⟩ % p) else 0)
    rcases lexLe_total rList revList (by simp [rList, revList]) with h1 | h2
    · exact hlex_imp r hr h1
    · let r' : primesBelowFinset k → ℕ := fun p => revRes k p.1 (r p)
      have hr' := cubeGeomVec_rev (by omega) hr
      have hrev_eq : ps.map (fun p => if hp : p ∈ primesBelowFinset k then r' ⟨p, hp⟩ % p else 0) = revList := by
        refine List.map_congr_left (fun p hp => ?_)
        have hpm := (hps_mem p).mp hp; simp only [dite_eq_left hpm, r']
        have hp0 := (mem_primesBelowFinset.mp hpm).2.pos
        have h1 : revRes k p (r ⟨p, hpm⟩) = revRes k p (r ⟨p, hpm⟩ % p) := by unfold revRes; rw [Nat.mod_mod]
        rw [h1, Nat.mod_eq_of_lt (revRes_lt hp0)]
      have hrev_rev_eq : ps.map (fun p => if hp : p ∈ primesBelowFinset k then revRes k p (r' ⟨p, hp⟩ % p) else 0) = rList := by
        refine List.map_congr_left (fun p hp => ?_)
        have hpm := (hps_mem p).mp hp; simp only [dite_eq_left hpm, r']
        have hp0 := (mem_primesBelowFinset.mp hpm).2.pos
        have h1 : revRes k p (r ⟨p, hpm⟩) = revRes k p (r ⟨p, hpm⟩ % p) := by unfold revRes; rw [Nat.mod_mod]
        rw [h1, Nat.mod_eq_of_lt (revRes_lt hp0), revRes_invol hp0 (Nat.mod_lt _ hp0)]
      exact hlex_imp r' hr' (by rw [hrev_eq, hrev_rev_eq]; exact h2)
  clear r hr
  intro r hr hlex
  let rfn : ℕ → ℕ := fun p => if hp : p ∈ primesBelowFinset k then r ⟨p, hp⟩ % p else 0
  have hrfn_prop : ∀ p ∈ ps, 0 < p ∧ rfn p < p := by
    intro p hp; have hpm := (hps_mem p).mp hp
    have hp0 := (mem_primesBelowFinset.mp hpm).2.pos
    exact ⟨hp0, by dsimp [rfn]; rw [dite_eq_left hpm]; exact Nat.mod_lt _ hp0⟩
  unfold geomVerifyK at hc; dsimp only at hc
  rcases hbe : geomBuildPEntries k ps with ⟨entries, totG, totN, totP⟩
  rw [hbe] at hc; dsimp only at hc
  have hspec := geomBuildPEntries_spec k ps
  rw [hbe] at hspec; dsimp only at hspec
  rcases hspec with ⟨hlen_e, hmap_e, hsum_e, hsuf_e⟩
  let assValid := GeomAssValid k r
  have hleaf_false : ∀ (d sufGd sufNd sufPd : ℕ) (ass : List GeomAss) (wildN m1 rule : ℕ),
      d ≤ ps.length →
      (sufGd, sufNd, sufPd) = (geomBuildPEntries k (ps.drop d)).2 →
      assValid d ass wildN →
      geomCheckLeaf k entries totG d sufGd sufNd sufPd ass wildN m1 rule = true → False := by
    intro d sufGd sufNd sufPd ass wildN m1 rule hd hsuf_d hval hleaf
    have hm1_le5 : m1 ≤ 5 := by
      by_contra hgt
      have hl := hleaf; unfold geomCheckLeaf at hl
      rw [ite_eq_left (nat_blt_iff.mpr (by omega : 5 < m1))] at hl; cases hl
    refine geomCheckLeaf_infeasible (by omega) hk54 hr (m1 := m1) (rule := rule) (le_trans hm1_le5 hps_len5) hd hsuf_d hval ?_
    change geomCheckLeaf k (geomBuildPEntries k ps).1 (geomBuildPEntries k ps).2.1 d sufGd sufNd sufPd ass wildN m1 rule = true
    rw [hbe]; exact hleaf
  -- Main structural induction on `rem = entries.drop d`:
  have hmain : ∀ (rem : List GeomPEntry) (d sufGd sufNd sufPd : ℕ) (ass : List GeomAss) (wildN : ℕ)
      (symTied : Bool) (cert : GeomCert),
      rem = entries.drop d → d ≤ ps.length →
      (sufGd, sufNd, sufPd) = (geomBuildPEntries k (ps.drop d)).2 →
      assValid d ass wildN →
      (symTied = true → lexLe ((ps.drop d).map rfn) ((ps.drop d).map (fun p => revRes k p (rfn p))) = true) →
      geomCheckCert k entries totG rem d sufGd sufNd sufPd ass wildN symTied cert = true → False := by
    intro rem
    induction rem with
    | nil =>
      intro d sufGd sufNd sufPd ass wildN symTied cert _ hd hsuf hval _ hchk
      cases cert with
      | d m1 rule => exact hleaf_false d sufGd sufNd sufPd ass wildN m1 rule hd hsuf hval hchk
      | b _ => simp [geomCheckCert] at hchk
      | w _ _ => simp [geomCheckCert] at hchk
    | cons ent rest ih =>
      intro d sufGd sufNd sufPd ass wildN symTied cert hrem hd hsuf hval hsym hchk
      have hd_lt : d < ps.length := by
        by_contra hge
        have : entries.drop d = [] := List.drop_eq_nil_of_le (by omega)
        rw [this] at hrem; cases hrem
      have hent_eq : ent = entries[d]'(by omega) := by
        have hdrop := List.drop_eq_getElem_cons (show d < entries.length by omega)
        rw [hdrop] at hrem; exact (List.cons.inj hrem).1
      have hrest_eq : rest = entries.drop (d + 1) := by
        have hdrop := List.drop_eq_getElem_cons (show d < entries.length by omega)
        rw [hdrop] at hrem; exact (List.cons.inj hrem).2
      have hp_eq : ent.p = ps[d] := by
        rw [hent_eq]
        have := congr_arg (fun l => l[d]?) hmap_e
        simp [List.getElem?_eq_getElem (show d < entries.length by omega),
          List.getElem?_eq_getElem hd_lt] at this
        exact this
      have hsuf_next : (ent.sufG, ent.sufN, ent.sufPlus) = (geomBuildPEntries k (ps.drop (d + 1))).2 := by
        rw [hent_eq]; exact hsuf_e d (by omega)
      have hr0_lt : rfn ps[d] < ps[d] := (hrfn_prop ps[d] (List.getElem_mem hd_lt)).2
      have hsym_r0 : symTied = true → rfn ps[d] ≤ geomRevRes k ps[d] (rfn ps[d]) := by
        intro hst; have hl := hsym hst
        have hdrop_p : ps.drop d = ps[d] :: ps.drop (d + 1) := List.drop_eq_getElem_cons hd_lt
        rw [hdrop_p] at hl; simp only [List.map_cons, lexLe] at hl
        by_cases heq : rfn ps[d] = revRes k ps[d] (rfn ps[d])
        · change rfn ps[d] ≤ revRes k ps[d] (rfn ps[d]); omega
        · have hf : (rfn ps[d] == revRes k ps[d] (rfn ps[d])) = false := beq_false_of_ne heq
          rw [hf] at hl; simp only [Bool.false_eq_true, ↓reduceIte, fastLt_iff] at hl
          change rfn ps[d] ≤ revRes k ps[d] (rfn ps[d]); omega
      have hsym_next : ∀ hnt : (symTied && (rfn ps[d] == geomRevRes k ps[d] (rfn ps[d]))) = true,
          lexLe ((ps.drop (d + 1)).map rfn) ((ps.drop (d + 1)).map (fun p => revRes k p (rfn p))) = true := by
        intro hnt
        simp only [Bool.and_eq_true, beq_iff_eq] at hnt
        have hl := hsym hnt.1
        have hdrop_p : ps.drop d = ps[d] :: ps.drop (d + 1) := List.drop_eq_getElem_cons hd_lt
        rw [hdrop_p] at hl; simp only [List.map_cons, lexLe] at hl
        have heq : rfn ps[d] = revRes k ps[d] (rfn ps[d]) := hnt.2
        rw [beq_iff_eq.mpr heq] at hl; simpa using hl
      have hass_step : assValid (d + 1) (⟨d, ps[d], rfn ps[d]⟩ :: ass) wildN := by
        rcases hval with ⟨hnd, hsp, hwsp, hwc⟩
        have hd_not : d ∉ ass.map (·.idx) := by
          intro hm; rcases List.mem_map.mp hm with ⟨a, ha, hae⟩
          rcases hsp a ha with ⟨_, hlt, _, _⟩; omega
        refine ⟨List.nodup_cons.mpr ⟨hd_not, hnd⟩, ?_, ?_, ?_⟩
        · intro a ha; rcases List.mem_cons.mp ha with rfl | hm
          · exact ⟨hd_lt, by dsimp only; omega, rfl, rfl⟩
          · rcases hsp a hm with ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, h3, h4⟩
        · intro j hj hnot
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          exact hwsp j (by omega) hnot.2
        · rw [hwc, Finset.range_add_one, Finset.filter_insert]
          have hmem_d : d ∈ (⟨d, ps[d], rfn ps[d]⟩ :: ass).map (·.idx) := List.mem_cons_self ..
          rw [ite_eq_right (not_not.mpr hmem_d)]
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range, List.map_cons, List.mem_cons, not_or]
          constructor
          · rintro ⟨hjr, hnj⟩; exact ⟨hjr, by omega, hnj⟩
          · rintro ⟨hjr, _, hnj⟩; exact ⟨hjr, hnj⟩
      cases cert with
      | d m1 rule => exact hleaf_false d sufGd sufNd sufPd ass wildN m1 rule hd hsuf hval hchk
      | b kids =>
        unfold geomCheckCert at hchk; dsimp only at hchk
        rw [hp_eq] at hchk
        obtain ⟨c, hc_ok⟩ := geomCheckKids_mem k ps[d] symTied _ ps[d] 0 kids (rfn ps[d]) hchk
          (Nat.zero_le _) (by omega) hsym_r0
        exact ih (d + 1) ent.sufG ent.sufN ent.sufPlus (⟨d, ps[d], rfn ps[d]⟩ :: ass) wildN
          (symTied && (rfn ps[d] == geomRevRes k ps[d] (rfn ps[d]))) c
          hrest_eq (by omega) hsuf_next hass_step hsym_next hc_ok
      | w kids wild =>
        unfold geomCheckCert at hchk; dsimp only at hchk
        rw [hp_eq] at hchk
        by_cases hcond : (Nat.ble k (ps[d] * ps[d]) && Nat.blt k (2 * ps[d]) && Nat.ble 5 d) = true
        · rw [ite_eq_left hcond] at hchk
          simp only [Bool.and_eq_true, nat_ble_iff, nat_blt_iff] at hcond
          rcases hcond with ⟨⟨hpsq, h2p⟩, hd5⟩
          cases hkids_ok : geomCheckKids k ps[d] symTied
              (fun r nextTied c => geomCheckCert k entries totG rest (d + 1) ent.sufG ent.sufN ent.sufPlus
                (⟨d, ps[d], r⟩ :: ass) wildN nextTied c)
              (k - ps[d]) 0 kids with
          | false => rw [hkids_ok] at hchk; simp at hchk
          | true =>
            rw [hkids_ok] at hchk; simp only [↓reduceIte] at hchk
            by_cases hr_lt : rfn ps[d] < k - ps[d]
            · obtain ⟨c, hc_ok⟩ := geomCheckKids_mem k ps[d] symTied _ (k - ps[d]) 0 kids (rfn ps[d])
                hkids_ok (Nat.zero_le _) (by omega) hsym_r0
              exact ih (d + 1) ent.sufG ent.sufN ent.sufPlus (⟨d, ps[d], rfn ps[d]⟩ :: ass) wildN
                (symTied && (rfn ps[d] == geomRevRes k ps[d] (rfn ps[d]))) c
                hrest_eq (by omega) hsuf_next hass_step hsym_next hc_ok
            · -- Wildcard branch: k - ps[d] ≤ rfn ps[d] < ps[d] < k => geomNVal = 1, geomNpVal = 0!
              have hpk : ps[d] < k := (mem_primesBelowFinset.mp ((hps_mem ps[d]).mp (List.getElem_mem hd_lt))).1
              have hN1 : geomNVal k ps[d] (rfn ps[d]) = 1 := by
                unfold geomNVal
                rw [ite_eq_left (nat_blt_iff.mpr (by omega))]
                have hdiv0 : (k - 1 - rfn ps[d]) / ps[d] = 0 := Nat.div_eq_of_lt (by omega)
                rw [hdiv0]
              have hNp0 : geomNpVal k ps[d] (rfn ps[d]) = 0 := by
                unfold geomNpVal; rw [hN1]
                have hb : (Nat.ble k (ps[d] * ps[d]) && (1 % 3 == 1)) = true := by
                  simp [nat_ble_iff, hpsq]
                rw [ite_eq_left hb]
              have hass_wild : assValid (d + 1) ass (wildN + 1) := by
                rcases hval with ⟨hnd, hsp, hwsp, hwc⟩
                have hd_not : d ∉ ass.map (·.idx) := by
                  intro hm; rcases List.mem_map.mp hm with ⟨a, ha, hae⟩
                  rcases hsp a ha with ⟨_, hlt, _, _⟩; omega
                refine ⟨hnd, ?_, ?_, ?_⟩
                · intro a ha; rcases hsp a ha with ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, h3, h4⟩
                · intro j hj hnot
                  by_cases hjd : j = d
                  · subst hjd
                    exact ⟨hd5, fun _ => ⟨hNp0, le_of_eq hN1⟩⟩
                  · exact hwsp j (by omega) hnot
                · rw [hwc, Finset.range_add_one, Finset.filter_insert, ite_eq_left hd_not,
                    Finset.card_insert_of_notMem (by simp)]
              exact ih (d + 1) ent.sufG ent.sufN ent.sufPlus ass (wildN + 1) false wild
                hrest_eq (by omega) hsuf_next hass_wild (fun h => by cases h) hchk
        · have hf : (Nat.ble k (ps[d] * ps[d]) && Nat.blt k (2 * ps[d]) && Nat.ble 5 d) = false :=
            Bool.eq_false_iff.mpr hcond
          rw [hf] at hchk; simp at hchk
  have hlex_rfn : lexLe (ps.map rfn) (ps.map (fun p => revRes k p (rfn p))) = true := by
    have hmap_rev : ps.map (fun p => revRes k p (rfn p)) =
        ps.map (fun p => if hp : p ∈ primesBelowFinset k then revRes k p (r ⟨p, hp⟩ % p) else 0) :=
      List.map_congr_left (fun p hp => by have hpm := (hps_mem p).mp hp; simp only [rfn, hpm, ↓reduceDIte])
    rw [hmap_rev]; exact hlex
  exact hmain entries 0 totG totN totP [] 0 true c (by simp) (Nat.zero_le _) (by simp [hbe])
    ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => by omega, by simp⟩
    (fun _ => by simpa using hlex_rfn) hc

/-- **Complete Pure-Kernel Discharge of `geom.c` (`cubeGeom_infeasible_24_to_54`)**:
ZERO external compute certificates! Eliminates ALL `24 ≤ k ≤ 54` inside Lean 4's pure kernel
via the 4 zero-Mathlib `GeomCert` modules (`Phase5GeomCertA..D`). -/
theorem cubeGeom_infeasible_24_to_54 (k : ℕ) (h1 : 24 ≤ k) (h2 : k ≤ 54) :
    ¬ CubeGeomFeasible k := by
  interval_cases k
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_24_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_25_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_26_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_27_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_28_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_29_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_30_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_31_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_32_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_33_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_34_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_35_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_36_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_37_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_38_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_39_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_40_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_41_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_42_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_43_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_44_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_45_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_46_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_47_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_48_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_49_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_50_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_51_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_52_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_53_ok
  · exact geomVerifyK_infeasible (by decide) (by decide) geomCert_54_ok

end ConsecutiveComposites
