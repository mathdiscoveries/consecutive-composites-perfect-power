module

public import ConsecutiveComposites.Phase5CubeCountDischarge
public import Mathlib.Algebra.BigOperators.Field

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Phase-5 Certified Log Table & SizeBound Soundness (`Phase5LogAndSizeSound.lean`)

Zero-calculus pure-kernel infrastructure eliminating `size_bound.py` (`l = 4` AND `l ≥ 5`):
1. Depth-10 `NatTree` O(1)-lookup log bounds (`bits = 11`, `M0 = 1024`, `LOG_SCALE = 2^26`),
   proved sound solely from `Real.log_le_sub_one_of_pos` and `Real.log_two_{gt,lt}_d9` (NO hardcoded logs!).
2. Exact fast primality `isPrimeFast90000_iff` up to `90,000` (62 trial primes `≤ 293`).
3. Certified `omegaLogHi` prime-power log-sum upper bound (`omegaLogHi_sound`).
4. Soundness of chunked Pass-A prime/factorial walkers (`walkPrimeChunk_sound`) and
   Pass-B rough-composite walkers (`walkCompChunk_sound`).
5. The 10-line exchange proof `sizeBound_interval_sound` + `sieve7`/`sieve8` inner-prime bounds.
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. Zero-Calculus 4-Substep Telescoping Log Table & Depth-10 `NatTree` -/

def LOG_SCALE : ℕ := 67108864
def L2_LO : ℕ := 46516319
def L2_HI : ℕ := 46516320

private theorem log_scale_pos : (0 : ℝ) < (LOG_SCALE : ℝ) := by
  unfold LOG_SCALE; positivity

private theorem log2_bounds :
    (L2_LO : ℝ) / (LOG_SCALE : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (L2_HI : ℝ) / (LOG_SCALE : ℝ) := by
  unfold L2_LO L2_HI LOG_SCALE
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

private theorem log_step_bounds {a : ℝ} (ha : 0 < a) :
    1 / (a + 1) ≤ Real.log ((a + 1) / a) ∧ Real.log ((a + 1) / a) ≤ 1 / a := by
  have ha1 : 0 < a + 1 := by linarith
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (div_pos ha ha1)
    have hlog : Real.log (a / (a + 1)) = -Real.log ((a + 1) / a) := by
      rw [Real.log_div ha.ne' ha1.ne', Real.log_div ha1.ne' ha.ne']; ring
    have hsub : a / (a + 1) - 1 = -(1 / (a + 1)) := by field_simp; ring
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos ha1 ha)
    have hsub : (a + 1) / a - 1 = 1 / a := by field_simp; ring
    linarith

private theorem log_4step_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 / (4 * (m : ℝ) + 1) + 1 / (4 * (m : ℝ) + 2) +
      1 / (4 * (m : ℝ) + 3) + 1 / (4 * (m : ℝ) + 4) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ∧
    Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤
      1 / (4 * (m : ℝ)) + 1 / (4 * (m : ℝ) + 1) +
      1 / (4 * (m : ℝ) + 2) + 1 / (4 * (m : ℝ) + 3) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h0 : 0 < 4 * (m : ℝ) := by linarith
  have h1 : 0 < 4 * (m : ℝ) + 1 := by linarith
  have h2 : 0 < 4 * (m : ℝ) + 2 := by linarith
  have h3 : 0 < 4 * (m : ℝ) + 3 := by linarith
  have h4 : 0 < 4 * (m : ℝ) + 4 := by linarith
  have hrat : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
      (((4 * (m : ℝ) + 1) / (4 * (m : ℝ))) * ((4 * (m : ℝ) + 2) / (4 * (m : ℝ) + 1))) *
      (((4 * (m : ℝ) + 3) / (4 * (m : ℝ) + 2)) * ((4 * (m : ℝ) + 4) / (4 * (m : ℝ) + 3))) := by
    push_cast; field_simp
  rw [hrat, Real.log_mul (mul_pos (div_pos h1 h0) (div_pos h2 h1)).ne'
      (mul_pos (div_pos h3 h2) (div_pos h4 h3)).ne',
    Real.log_mul (div_pos h1 h0).ne' (div_pos h2 h1).ne',
    Real.log_mul (div_pos h3 h2).ne' (div_pos h4 h3).ne']
  have s0 := log_step_bounds h0
  have s1 := log_step_bounds h1
  have s2 := log_step_bounds h2
  have s3 := log_step_bounds h3
  have ha1 : 4 * (m : ℝ) + 1 + 1 = 4 * (m : ℝ) + 2 := by ring
  have ha2 : 4 * (m : ℝ) + 2 + 1 = 4 * (m : ℝ) + 3 := by ring
  have ha3 : 4 * (m : ℝ) + 3 + 1 = 4 * (m : ℝ) + 4 := by ring
  rw [ha1] at s1; rw [ha2] at s2; rw [ha3] at s3
  constructor <;> linarith

/-- Integer lower step for `log((m + 1) / m)` scaled by `LOG_SCALE`. -/
def dlogLo (m : ℕ) : ℕ :=
  LOG_SCALE / (4 * m + 1) + LOG_SCALE / (4 * m + 2) +
  LOG_SCALE / (4 * m + 3) + LOG_SCALE / (4 * m + 4)

/-- Integer upper step for `log((m + 1) / m)` scaled by `LOG_SCALE`. -/
def dlogHi (m : ℕ) : ℕ :=
  (LOG_SCALE + 4 * m - 1) / (4 * m) + (LOG_SCALE + 4 * m) / (4 * m + 1) +
  (LOG_SCALE + 4 * m + 1) / (4 * m + 2) + (LOG_SCALE + 4 * m + 2) / (4 * m + 3)

private theorem div_floor_le_inv {d : ℕ} (hd : 0 < d) :
    ((LOG_SCALE / d : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤ 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_div_iff₀ log_scale_pos hd_pos, one_mul]
  have h := Nat.div_mul_le_self LOG_SCALE d
  exact_mod_cast h

private theorem inv_le_div_ceil {d : ℕ} (hd : 0 < d) :
    1 / (d : ℝ) ≤ (((LOG_SCALE + d - 1) / d : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_div_iff₀ hd_pos log_scale_pos, one_mul]
  have h : LOG_SCALE ≤ ((LOG_SCALE + d - 1) / d) * d := by
    have hq : ((LOG_SCALE + d - 1) / d) * d + (LOG_SCALE + d - 1) % d = LOG_SCALE + d - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (LOG_SCALE + d - 1) d
    have hm := Nat.mod_lt (LOG_SCALE + d - 1) hd
    omega
  exact_mod_cast h

private theorem dlogLo_le_log {m : ℕ} (hm : 1 ≤ m) :
    (dlogLo m : ℝ) / (LOG_SCALE : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
  unfold dlogLo
  push_cast
  have hsplit : (((LOG_SCALE / (4 * m + 1) : ℕ) : ℝ) + ((LOG_SCALE / (4 * m + 2) : ℕ) : ℝ) +
      ((LOG_SCALE / (4 * m + 3) : ℕ) : ℝ) + ((LOG_SCALE / (4 * m + 4) : ℕ) : ℝ)) / (LOG_SCALE : ℝ) =
      ((LOG_SCALE / (4 * m + 1) : ℕ) : ℝ) / (LOG_SCALE : ℝ) +
      ((LOG_SCALE / (4 * m + 2) : ℕ) : ℝ) / (LOG_SCALE : ℝ) +
      ((LOG_SCALE / (4 * m + 3) : ℕ) : ℝ) / (LOG_SCALE : ℝ) +
      ((LOG_SCALE / (4 * m + 4) : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by ring
  rw [hsplit]
  have h1 := div_floor_le_inv (d := 4 * m + 1) (by omega)
  have h2 := div_floor_le_inv (d := 4 * m + 2) (by omega)
  have h3 := div_floor_le_inv (d := 4 * m + 3) (by omega)
  have h4 := div_floor_le_inv (d := 4 * m + 4) (by omega)
  push_cast at h1 h2 h3 h4
  have hb := (log_4step_bounds hm).1; push_cast at hb
  linarith

private theorem log_le_dlogHi {m : ℕ} (hm : 1 ≤ m) :
    Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ (dlogHi m : ℝ) / (LOG_SCALE : ℝ) := by
  unfold dlogHi
  push_cast
  have hsplit : ((((LOG_SCALE + 4 * m - 1) / (4 * m) : ℕ) : ℝ) +
      (((LOG_SCALE + 4 * m) / (4 * m + 1) : ℕ) : ℝ) +
      (((LOG_SCALE + 4 * m + 1) / (4 * m + 2) : ℕ) : ℝ) +
      (((LOG_SCALE + 4 * m + 2) / (4 * m + 3) : ℕ) : ℝ)) / (LOG_SCALE : ℝ) =
      (((LOG_SCALE + 4 * m - 1) / (4 * m) : ℕ) : ℝ) / (LOG_SCALE : ℝ) +
      (((LOG_SCALE + 4 * m) / (4 * m + 1) : ℕ) : ℝ) / (LOG_SCALE : ℝ) +
      (((LOG_SCALE + 4 * m + 1) / (4 * m + 2) : ℕ) : ℝ) / (LOG_SCALE : ℝ) +
      (((LOG_SCALE + 4 * m + 2) / (4 * m + 3) : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by ring
  rw [hsplit]
  have h0 := inv_le_div_ceil (d := 4 * m) (by omega)
  have h1 := inv_le_div_ceil (d := 4 * m + 1) (by omega)
  have h2 := inv_le_div_ceil (d := 4 * m + 2) (by omega)
  have h3 := inv_le_div_ceil (d := 4 * m + 3) (by omega)
  have e1 : LOG_SCALE + (4 * m + 1) - 1 = LOG_SCALE + 4 * m := by omega
  have e2 : LOG_SCALE + (4 * m + 2) - 1 = LOG_SCALE + 4 * m + 1 := by omega
  have e3 : LOG_SCALE + (4 * m + 3) - 1 = LOG_SCALE + 4 * m + 2 := by omega
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  push_cast at h0 h1 h2 h3
  have hb := (log_4step_bounds hm).2; push_cast at hb
  linarith

/-- Exact recursive specification of the 1,025 lower mantissa log bounds for `1024 + i`. -/
def mLoVal : ℕ → ℕ
  | 0 => 10 * L2_LO
  | i + 1 => mLoVal i + dlogLo (1024 + i)

/-- Exact recursive specification of the 1,025 upper mantissa log bounds for `1024 + i`. -/
def mHiVal : ℕ → ℕ
  | 0 => 10 * L2_HI
  | i + 1 => mHiVal i + dlogHi (1024 + i)

theorem mLoVal_mono {i j : ℕ} (h : i ≤ j) : mLoVal i ≤ mLoVal j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (Nat.le_add_right _ _)

theorem mLoVal_ge_base (i : ℕ) : 10 * L2_LO ≤ mLoVal i :=
  mLoVal_mono (Nat.zero_le i)

theorem mHiVal_mono {i j : ℕ} (h : i ≤ j) : mHiVal i ≤ mHiVal j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (Nat.le_add_right _ _)

theorem mHiVal_ge_base (i : ℕ) : 10 * L2_HI ≤ mHiVal i :=
  mHiVal_mono (Nat.zero_le i)

theorem mLoVal_le_log (i : ℕ) :
    (mLoVal i : ℝ) / (LOG_SCALE : ℝ) ≤ Real.log ((1024 + i : ℕ) : ℝ) := by
  induction i with
  | zero =>
    have h1024 : ((1024 + 0 : ℕ) : ℝ) = (2 : ℝ) ^ 10 := by norm_num
    rw [h1024, Real.log_pow, mLoVal]
    push_cast
    have h := log2_bounds.1
    linarith [show (10 : ℝ) * (L2_LO : ℝ) / (LOG_SCALE : ℝ) = 10 * ((L2_LO : ℝ) / (LOG_SCALE : ℝ)) by ring]
  | succ i ih =>
    rw [mLoVal, Nat.cast_add, add_div]
    have hstep := dlogLo_le_log (m := 1024 + i) (by omega)
    have h1 : (0 : ℝ) < ((1024 + i : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((1024 + i + 1 : ℕ) : ℝ) := by positivity
    have hlog : Real.log ((1024 + (i + 1) : ℕ) : ℝ) =
        Real.log ((1024 + i : ℕ) : ℝ) + Real.log (((1024 + i + 1 : ℕ) : ℝ) / ((1024 + i : ℕ) : ℝ)) := by
      rw [Real.log_div h2.ne' h1.ne']
      have heq : ((1024 + (i + 1) : ℕ) : ℝ) = ((1024 + i + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [heq]; ring
    rw [hlog]
    linarith

theorem log_le_mHiVal (i : ℕ) :
    Real.log ((1024 + i : ℕ) : ℝ) ≤ (mHiVal i : ℝ) / (LOG_SCALE : ℝ) := by
  induction i with
  | zero =>
    have h1024 : ((1024 + 0 : ℕ) : ℝ) = (2 : ℝ) ^ 10 := by norm_num
    rw [h1024, Real.log_pow, mHiVal]
    push_cast
    have h := log2_bounds.2
    linarith [show (10 : ℝ) * (L2_HI : ℝ) / (LOG_SCALE : ℝ) = 10 * ((L2_HI : ℝ) / (LOG_SCALE : ℝ)) by ring]
  | succ i ih =>
    rw [mHiVal, Nat.cast_add (mHiVal i), add_div]
    have hstep := log_le_dlogHi (m := 1024 + i) (by omega)
    have h1 : (0 : ℝ) < ((1024 + i : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((1024 + i + 1 : ℕ) : ℝ) := by positivity
    have hlog : Real.log ((1024 + (i + 1) : ℕ) : ℝ) =
        Real.log ((1024 + i : ℕ) : ℝ) + Real.log (((1024 + i + 1 : ℕ) : ℝ) / ((1024 + i : ℕ) : ℝ)) := by
      rw [Real.log_div h2.ne' h1.ne']
      have heq : ((1024 + (i + 1) : ℕ) : ℝ) = ((1024 + i + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [heq]; ring
    rw [hlog]
    linarith

/-- Complete binary tree of `ℕ` for 10-hop O(1) kernel table lookups. -/
inductive NatTree where
  | leaf (v : ℕ)
  | node (l r : NatTree)
deriving DecidableEq

/-- Depth-indexed lookup into a complete binary `NatTree`. -/
def NatTree.get : NatTree → ℕ → ℕ → ℕ
  | .leaf v, _, _ => v
  | .node l _, 0, _ => l.get 0 0
  | .node l r, d + 1, idx =>
    let half := 2 ^ d
    if fastLt idx half then l.get d idx else r.get d (idx - half)

/-- Single-pass O(2^d) verifier that a `NatTree` matches a cumulative recurrence.
Uses `match` destructuring (never `let p1 := ...; p1.1 / p1.2`) to avoid 2^d call-by-name blowup! -/
def checkTreeRec (step : ℕ → ℕ) : ℕ → NatTree → ℕ → ℕ → Bool × ℕ
  | 0, .leaf v, idx, acc => (v == acc, acc + step idx)
  | d + 1, .node l r, idx, acc =>
    match checkTreeRec step d l idx acc with
    | (true, acc') => checkTreeRec step d r (idx + 2 ^ d) acc'
    | (false, _) => (false, 0)
  | _, _, _, _ => (false, 0)

theorem checkTreeRec_sound (step val : ℕ → ℕ) (hstep : ∀ i, val (i + 1) = val i + step i) :
    ∀ (d : ℕ) (t : NatTree) (idx acc : ℕ),
      acc = val idx →
      (checkTreeRec step d t idx acc).1 = true →
      (checkTreeRec step d t idx acc).2 = val (idx + 2 ^ d) ∧
      ∀ off < 2 ^ d, t.get d off = val (idx + off)
  | 0, .leaf v, idx, acc, hacc, hchk => by
    unfold checkTreeRec at hchk ⊢
    simp only [beq_iff_eq] at hchk
    refine ⟨?_, fun off hoff => ?_⟩
    · simp only [pow_zero]; rw [hacc, hstep]
    · have ho0 : off = 0 := by omega
      subst ho0; simp [NatTree.get, hchk, hacc]
  | 0, .node _ _, _, _, _, hchk => by simp [checkTreeRec] at hchk
  | d + 1, .leaf _, _, _, _, hchk => by simp [checkTreeRec] at hchk
  | d + 1, .node l r, idx, acc, hacc, hchk => by
    unfold checkTreeRec at hchk ⊢
    rcases hp1 : checkTreeRec step d l idx acc with ⟨ok, acc'⟩
    rw [hp1] at hchk
    cases ok with
    | false => simp at hchk
    | true =>
      dsimp only at hchk ⊢
      have hokL : (checkTreeRec step d l idx acc).1 = true := by rw [hp1]
      have ihL := checkTreeRec_sound step val hstep d l idx acc hacc hokL
      have hacc' : acc' = val (idx + 2 ^ d) := by rw [hp1] at ihL; exact ihL.1
      have ihR := checkTreeRec_sound step val hstep d r (idx + 2 ^ d) acc' hacc' hchk
      refine ⟨?_, fun off hoff => ?_⟩
      · rw [ihR.1, show idx + 2 ^ d + 2 ^ d = idx + 2 ^ (d + 1) by rw [pow_succ]; ring]
      · unfold NatTree.get
        dsimp only
        by_cases hlt : off < 2 ^ d
        · rw [ite_eq_left (fastLt_iff.mpr hlt)]
          exact ihL.2 off hlt
        · have hf : fastLt off (2 ^ d) = false := by
            cases h : fastLt off (2 ^ d)
            · rfl
            · exact absurd (fastLt_iff.mp h) hlt
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
          have h2 : off - 2 ^ d < 2 ^ d := by
            have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
            omega
          simpa [show idx + 2 ^ d + (off - 2 ^ d) = idx + off by omega] using ihR.2 (off - 2 ^ d) h2

/-- Certified fast `bitLen` for all `n < 2 ^ 18 = 262,144` (no `WellFounded.fix`). -/
def bitLenFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, n => 1 + bitLenFuel fuel (n / 2)

def bitLen18 (n : ℕ) : ℕ := bitLenFuel 18 n

private theorem bitLenFuel_spec :
    ∀ (fuel n : ℕ), 1 ≤ n → n < 2 ^ fuel →
      1 ≤ bitLenFuel fuel n ∧
      2 ^ (bitLenFuel fuel n - 1) ≤ n ∧
      n < 2 ^ (bitLenFuel fuel n)
  | 0, n, hn1, hlt => by simp at hlt; omega
  | fuel + 1, n, hn1, hlt => by
    have hn0 : n ≠ 0 := by omega
    have hdef : bitLenFuel (fuel + 1) n = 1 + bitLenFuel fuel (n / 2) := by
      cases n with
      | zero => exact absurd rfl hn0
      | succ m => rfl
    rw [hdef]
    by_cases hdiv0 : n / 2 = 0
    · have hn_eq1 : n = 1 := by omega
      subst hn_eq1
      have h0 : bitLenFuel fuel 0 = 0 := by cases fuel <;> rfl
      rw [h0]; simp
    · have hdiv_lt : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
        omega
      have ih := bitLenFuel_spec fuel (n / 2) (by omega) hdiv_lt
      refine ⟨by omega, ?_, ?_⟩
      · have heq : 1 + bitLenFuel fuel (n / 2) - 1 = (bitLenFuel fuel (n / 2) - 1) + 1 := by omega
        rw [heq, pow_succ]
        omega
      · rw [show 1 + bitLenFuel fuel (n / 2) = bitLenFuel fuel (n / 2) + 1 by omega, pow_succ]
        omega

/-- O(1)-lookup certified lower bound on `LOG_SCALE * log n`. -/
def logLoNat (mloT : NatTree) (n : ℕ) : ℕ :=
  if fastLe n 1 then 0
  else
    let b := bitLen18 n
    if fastLe b 11 then
      let s := 11 - b
      mloT.get 10 (n * 2 ^ s - 1024) - s * L2_HI
    else
      let s := b - 11
      mloT.get 10 (n / 2 ^ s - 1024) + s * L2_LO

/-- O(1)-lookup certified upper bound on `LOG_SCALE * log n`. -/
def logHiNat (mhiT : NatTree) (mhi1024 : ℕ) (n : ℕ) : ℕ :=
  if fastLe n 1 then 0
  else
    let b := bitLen18 n
    if fastLe b 11 then
      let s := 11 - b
      mhiT.get 10 (n * 2 ^ s - 1024) - s * L2_LO
    else
      let s := b - 11
      let q := n / 2 ^ s
      let idx := (q - 1024) + if fastLt (q * 2 ^ s) n then 1 else 0
      let base := if idx == 1024 then mhi1024 else mhiT.get 10 idx
      base + s * L2_HI

theorem logLoNat_le_log {mloT : NatTree} (hT : ∀ i < 1024, mloT.get 10 i = mLoVal i)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 2 ^ 18) :
    (logLoNat mloT n : ℝ) / (LOG_SCALE : ℝ) ≤ Real.log (n : ℝ) := by
  unfold logLoNat
  by_cases hle1 : n ≤ 1
  · have hn_eq1 : n = 1 := by omega
    subst hn_eq1; simp [fastLe]
  · have hf : fastLe n 1 = false := by
      cases h : fastLe n 1
      · rfl
      · exact absurd (fastLe_iff.mp h) hle1
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hbl := bitLenFuel_spec 18 n hn1 hn2
    change 1 ≤ bitLen18 n ∧ 2 ^ (bitLen18 n - 1) ≤ n ∧ n < 2 ^ bitLen18 n at hbl
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    by_cases hb11 : bitLen18 n ≤ 11
    · rw [ite_eq_left (fastLe_iff.mpr hb11)]
      set s := 11 - bitLen18 n
      have hlo1024 : 1024 ≤ n * 2 ^ s := by
        have h1 : 2 ^ (bitLen18 n - 1) * 2 ^ s ≤ n * 2 ^ s := Nat.mul_le_mul_right _ hbl.2.1
        rw [← pow_add] at h1
        have heq : bitLen18 n - 1 + s = 10 := by omega
        rw [heq] at h1; exact h1
      have hhi2048 : n * 2 ^ s < 2048 := by
        have h1 : n * 2 ^ s < 2 ^ bitLen18 n * 2 ^ s := Nat.mul_lt_mul_of_pos_right hbl.2.2 (by positivity)
        rw [← pow_add] at h1
        have heq : bitLen18 n + s = 11 := by omega
        rw [heq] at h1; exact h1
      have hidx : n * 2 ^ s - 1024 < 1024 := by omega
      rw [hT _ hidx]
      have hsub_le : s * L2_HI ≤ mLoVal (n * 2 ^ s - 1024) := by
        have hs9 : s ≤ 9 := by
          have hb2 : 2 ≤ bitLen18 n := by
            by_contra hlt; have hb1 : bitLen18 n = 1 := by omega
            rw [hb1] at hbl; omega
          omega
        have hbase := mLoVal_ge_base (n * 2 ^ s - 1024)
        have hcmp : s * L2_HI ≤ 10 * L2_LO := by unfold L2_HI L2_LO; omega
        exact le_trans hcmp hbase
      rw [Nat.cast_sub hsub_le, sub_div]
      have hmlo := mLoVal_le_log (n * 2 ^ s - 1024)
      have heq_m : (1024 + (n * 2 ^ s - 1024) : ℕ) = n * 2 ^ s := by omega
      rw [heq_m, Nat.cast_mul, Nat.cast_pow, Real.log_mul hn_pos.ne' (by positivity), Real.log_pow] at hmlo
      have hl2 := log2_bounds.2
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hmul : (s : ℝ) * Real.log 2 ≤ ((s * L2_HI : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
        rw [Nat.cast_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hl2 hs_nn
      push_cast at hmlo hmul ⊢
      linarith
    · have hf11 : fastLe (bitLen18 n) 11 = false := by
        cases h : fastLe (bitLen18 n) 11
        · rfl
        · exact absurd (fastLe_iff.mp h) hb11
      rw [hf11]; simp only [Bool.false_eq_true, ↓reduceIte]
      set s := bitLen18 n - 11
      have hq_lo : 1024 ≤ n / 2 ^ s := by
        rw [Nat.le_div_iff_mul_le (by positivity)]
        have heq : 1024 * 2 ^ s = 2 ^ (bitLen18 n - 1) := by
          have h10 : (1024 : ℕ) = 2 ^ 10 := by decide
          rw [h10, ← pow_add]; congr 1; omega
        rw [heq]; exact hbl.2.1
      have hq_hi : n / 2 ^ s < 2048 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have heq : 2048 * 2 ^ s = 2 ^ bitLen18 n := by
          have h11 : (2048 : ℕ) = 2 ^ 11 := by decide
          rw [h11, ← pow_add]; congr 1; omega
        rw [heq]; exact hbl.2.2
      have hidx : n / 2 ^ s - 1024 < 1024 := by omega
      rw [hT _ hidx, Nat.cast_add, add_div]
      have hmlo := mLoVal_le_log (n / 2 ^ s - 1024)
      have heq_m : (1024 + (n / 2 ^ s - 1024) : ℕ) = n / 2 ^ s := by omega
      rw [heq_m] at hmlo
      have hl2 := log2_bounds.1
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hmul : ((s * L2_LO : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤ (s : ℝ) * Real.log 2 := by
        rw [Nat.cast_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hl2 hs_nn
      have hqn_le : ((n / 2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ s ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n (2 ^ s)
      have hlog_le := Real.log_le_log (mul_pos (by positivity) (by positivity)) hqn_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
      linarith

theorem log_le_logHiNat {mhiT : NatTree} {mhi1024 : ℕ}
    (hT : ∀ i < 1024, mhiT.get 10 i = mHiVal i) (h1024 : mhi1024 = mHiVal 1024)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 2 ^ 18) :
    Real.log (n : ℝ) ≤ (logHiNat mhiT mhi1024 n : ℝ) / (LOG_SCALE : ℝ) := by
  unfold logHiNat
  by_cases hle1 : n ≤ 1
  · have hn_eq1 : n = 1 := by omega
    subst hn_eq1; simp [fastLe]
  · have hf : fastLe n 1 = false := by
      cases h : fastLe n 1
      · rfl
      · exact absurd (fastLe_iff.mp h) hle1
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hbl := bitLenFuel_spec 18 n hn1 hn2
    change 1 ≤ bitLen18 n ∧ 2 ^ (bitLen18 n - 1) ≤ n ∧ n < 2 ^ bitLen18 n at hbl
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    by_cases hb11 : bitLen18 n ≤ 11
    · rw [ite_eq_left (fastLe_iff.mpr hb11)]
      set s := 11 - bitLen18 n
      have hlo1024 : 1024 ≤ n * 2 ^ s := by
        have h1 : 2 ^ (bitLen18 n - 1) * 2 ^ s ≤ n * 2 ^ s := Nat.mul_le_mul_right _ hbl.2.1
        rw [← pow_add] at h1
        have heq : bitLen18 n - 1 + s = 10 := by omega
        rw [heq] at h1; exact h1
      have hhi2048 : n * 2 ^ s < 2048 := by
        have h1 : n * 2 ^ s < 2 ^ bitLen18 n * 2 ^ s := Nat.mul_lt_mul_of_pos_right hbl.2.2 (by positivity)
        rw [← pow_add] at h1
        have heq : bitLen18 n + s = 11 := by omega
        rw [heq] at h1; exact h1
      have hidx : n * 2 ^ s - 1024 < 1024 := by omega
      rw [hT _ hidx]
      have hsub_le : s * L2_LO ≤ mHiVal (n * 2 ^ s - 1024) := by
        have hs9 : s ≤ 9 := by
          have hb2 : 2 ≤ bitLen18 n := by
            by_contra hlt; have hb1 : bitLen18 n = 1 := by omega
            rw [hb1] at hbl; omega
          omega
        have hbase := mHiVal_ge_base (n * 2 ^ s - 1024)
        have hcmp : s * L2_LO ≤ 10 * L2_HI := by unfold L2_HI L2_LO; omega
        exact le_trans hcmp hbase
      rw [Nat.cast_sub hsub_le, sub_div]
      have hmhi := log_le_mHiVal (n * 2 ^ s - 1024)
      have heq_m : (1024 + (n * 2 ^ s - 1024) : ℕ) = n * 2 ^ s := by omega
      rw [heq_m, Nat.cast_mul, Nat.cast_pow, Real.log_mul hn_pos.ne' (by positivity), Real.log_pow] at hmhi
      have hl2 := log2_bounds.1
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hmul : ((s * L2_LO : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤ (s : ℝ) * Real.log 2 := by
        rw [Nat.cast_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hl2 hs_nn
      push_cast at hmhi hmul ⊢
      linarith
    · have hf11 : fastLe (bitLen18 n) 11 = false := by
        cases h : fastLe (bitLen18 n) 11
        · rfl
        · exact absurd (fastLe_iff.mp h) hb11
      rw [hf11]; simp only [Bool.false_eq_true, ↓reduceIte]
      set s := bitLen18 n - 11
      set q := n / 2 ^ s
      have hq_eq : q = n / 2 ^ s := rfl
      have hq_lo : 1024 ≤ q := by
        rw [hq_eq, Nat.le_div_iff_mul_le (by positivity)]
        have heq : 1024 * 2 ^ s = 2 ^ (bitLen18 n - 1) := by
          have h10 : (1024 : ℕ) = 2 ^ 10 := by decide
          rw [h10, ← pow_add]; congr 1; omega
        rw [heq]; exact hbl.2.1
      have hq_hi : q < 2048 := by
        rw [hq_eq, Nat.div_lt_iff_lt_mul (by positivity)]
        have heq : 2048 * 2 ^ s = 2 ^ bitLen18 n := by
          have h11 : (2048 : ℕ) = 2 ^ 11 := by decide
          rw [h11, ← pow_add]; congr 1; omega
        rw [heq]; exact hbl.2.2
      set idx := (q - 1024) + if fastLt (q * 2 ^ s) n then 1 else 0
      have hidx_le : idx ≤ 1024 := by dsimp [idx]; split_ifs <;> omega
      have hbase_eq : (if idx == 1024 then mhi1024 else mhiT.get 10 idx) = mHiVal idx := by
        by_cases h1024' : idx = 1024
        · simp [h1024', h1024]
        · have hf' : (idx == 1024) = false := beq_false_of_ne h1024'
          rw [hf']; simp only [Bool.false_eq_true, ↓reduceIte]
          exact hT idx (by omega)
      rw [hbase_eq, Nat.cast_add, add_div]
      have hmhi := log_le_mHiVal idx
      have hn_le_m : n ≤ (1024 + idx) * 2 ^ s := by
        have hdiv_le : q * 2 ^ s ≤ n := by rw [hq_eq]; exact Nat.div_mul_le_self n (2 ^ s)
        have hlt_succ : n < (q + 1) * 2 ^ s := by
          rw [hq_eq, add_mul, one_mul]
          have h1 : (n / 2 ^ s) * 2 ^ s + n % 2 ^ s = n := by rw [mul_comm]; exact Nat.div_add_mod n (2 ^ s)
          have h2 := Nat.mod_lt n (by positivity : 0 < 2 ^ s)
          omega
        dsimp only [idx]
        by_cases hrem : fastLt (q * 2 ^ s) n = true
        · rw [ite_eq_left hrem]
          have heq : 1024 + (q - 1024 + 1) = q + 1 := by omega
          rw [heq]; omega
        · rw [ite_eq_right hrem]
          have hge : n ≤ q * 2 ^ s := by
            by_contra hlt; exact hrem (fastLt_iff.mpr (by omega))
          have heq : 1024 + (q - 1024 + 0) = q := by omega
          rw [heq]; exact hge
      have hlog_le := Real.log_le_log hn_pos (by exact_mod_cast hn_le_m : (n : ℝ) ≤ ((1024 + idx : ℕ) : ℝ) * (2 : ℝ) ^ s)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
      have hl2 := log2_bounds.2
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hmul : (s : ℝ) * Real.log 2 ≤ ((s * L2_HI : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
        rw [Nat.cast_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hl2 hs_nn
      linarith

/-! ## 2. Exact Fast Primality up to `90,000` (`isPrimeFast90000_iff`) & `cop210` -/

def cop210 (r : ℕ) : Bool :=
  (r % 2 != 0) && (r % 3 != 0) && (r % 5 != 0) && (r % 7 != 0)

theorem cop210_iff (r : ℕ) : cop210 r = true ↔ Nat.Coprime r 210 := by
  have hfac : (210 : ℕ) = 2 * (3 * (5 * 7)) := by decide
  rw [hfac, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  have h2 : Nat.Coprime r 2 ↔ r % 2 ≠ 0 := by
    rw [Nat.coprime_comm, (by decide : Nat.Prime 2).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  have h3 : Nat.Coprime r 3 ↔ r % 3 ≠ 0 := by
    rw [Nat.coprime_comm, (by decide : Nat.Prime 3).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  have h5 : Nat.Coprime r 5 ↔ r % 5 ≠ 0 := by
    rw [Nat.coprime_comm, (by decide : Nat.Prime 5).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  have h7 : Nat.Coprime r 7 ↔ r % 7 ≠ 0 := by
    rw [Nat.coprime_comm, (by decide : Nat.Prime 7).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  rw [h2, h3, h5, h7]
  simp [cop210, and_assoc]

/-- Early-exit tail-recursive trial division over pre-squared prime pairs `(p, p * p)`. -/
def noDivSq : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (p, p2) :: ps =>
    if fastLt n p2 then true
    else if n % p == 0 then false
    else noDivSq n ps

private theorem noDivSq_eq_true_iff (n : ℕ) :
    ∀ {ps : List (ℕ × ℕ)},
      (∀ x ∈ ps, x.2 = x.1 * x.1) →
      ps.Pairwise (fun a b => a.2 ≤ b.2) →
      (noDivSq n ps = true ↔ ∀ x ∈ ps, n < x.1 * x.1 ∨ n % x.1 ≠ 0)
  | [], _, _ => by simp [noDivSq]
  | (p, p2) :: ps, hsq, hsort => by
    have hp2 : p2 = p * p := hsq (p, p2) (List.mem_cons_self ..)
    have hps_sq : ∀ x ∈ ps, x.2 = x.1 * x.1 := fun x hx => hsq x (List.mem_cons_of_mem _ hx)
    have hle_all : ∀ x ∈ ps, p2 ≤ x.2 := (List.pairwise_cons.mp hsort).1
    have hps_sort : ps.Pairwise (fun a b => a.2 ≤ b.2) := (List.pairwise_cons.mp hsort).2
    unfold noDivSq
    by_cases hlt : n < p2
    · rw [ite_eq_left (fastLt_iff.mpr hlt)]
      simp only [true_iff]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxm
      · exact Or.inl (hp2 ▸ hlt)
      · left; have h1 := hle_all x hxm; have h2 := hps_sq x hxm; omega
    · have hflt : fastLt n p2 = false := by
        cases h : fastLt n p2
        · rfl
        · exact absurd (fastLt_iff.mp h) hlt
      rw [hflt]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hmod : n % p = 0
      · rw [beq_iff_eq.mpr hmod]; simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨(p, p2), List.mem_cons_self .., by intro h; rcases h with h1 | h2; exact hlt (hp2 ▸ h1); exact h2 hmod⟩
      · rw [beq_false_of_ne hmod]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [noDivSq_eq_true_iff n hps_sq hps_sort]
        constructor
        · intro hall x hx
          rcases List.mem_cons.mp hx with rfl | hxm
          · exact Or.inr hmod
          · exact hall x hxm
        · intro hall x hx
          exact hall x (List.mem_cons_of_mem _ hx)

def smallPrimes136Sq : List (ℕ × ℕ) :=
  [(2, 4), (3, 9), (5, 25), (7, 49), (11, 121), (13, 169), (17, 289), (19, 361),
   (23, 529), (29, 841), (31, 961), (37, 1369), (41, 1681), (43, 1849), (47, 2209), (53, 2809),
   (59, 3481), (61, 3721), (67, 4489), (71, 5041), (73, 5329), (79, 6241), (83, 6889), (89, 7921),
   (97, 9409), (101, 10201), (103, 10609), (107, 11449), (109, 11881), (113, 12769), (127, 16129), (131, 17161)]

def isPrimeFast18500Sq (n : ℕ) : Bool :=
  fastLe 2 n && noDivSq n smallPrimes136Sq

private theorem isPrimeFast18500Sq_eq {n : ℕ} (hn : n ≤ 18500) :
    isPrimeFast18500Sq n = isPrimeFast18500 n := by
  have hsq : ∀ x ∈ smallPrimes136Sq, x.2 = x.1 * x.1 := by decide
  have hsort : smallPrimes136Sq.Pairwise (fun a b => a.2 ≤ b.2) := by decide
  have hmap : smallPrimes136Sq.map Prod.fst = smallPrimes136 := by decide
  apply Bool.eq_iff_iff.mpr
  unfold isPrimeFast18500Sq isPrimeFast18500
  simp only [Bool.and_eq_true, fastLe_iff, noDivSq_eq_true_iff n hsq hsort, List.all_eq_true,
    Bool.or_eq_true, fastLt_iff, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun p hp => ?_⟩
    rw [← hmap, List.mem_map] at hp
    rcases hp with ⟨x, hx, rfl⟩
    exact hall x hx
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun x hx => hall x.1 (hmap ▸ List.mem_map_of_mem hx)⟩

def smallPrimes293 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

def smallPrimes293Sq : List (ℕ × ℕ) :=
  [(2, 4), (3, 9), (5, 25), (7, 49), (11, 121), (13, 169), (17, 289), (19, 361),
   (23, 529), (29, 841), (31, 961), (37, 1369), (41, 1681), (43, 1849), (47, 2209), (53, 2809),
   (59, 3481), (61, 3721), (67, 4489), (71, 5041), (73, 5329), (79, 6241), (83, 6889), (89, 7921),
   (97, 9409), (101, 10201), (103, 10609), (107, 11449), (109, 11881), (113, 12769), (127, 16129), (131, 17161),
   (137, 18769), (139, 19321), (149, 22201), (151, 22801), (157, 24649), (163, 26569), (167, 27889), (173, 29929),
   (179, 32041), (181, 32761), (191, 36481), (193, 37249), (197, 38809), (199, 39601), (211, 44521), (223, 49729),
   (227, 51529), (229, 52441), (233, 54289), (239, 57121), (241, 58081), (251, 63001), (257, 66049), (263, 69169),
   (269, 72361), (271, 73441), (277, 76729), (281, 78961), (283, 80089), (293, 85849)]

def isPrimeFast90000 (n : ℕ) : Bool :=
  fastLe 2 n && noDivSq n smallPrimes293Sq

set_option maxRecDepth 4096 in
private theorem smallPrimes293_all_prime : ∀ p ∈ smallPrimes293, Nat.Prime p := by
  have hchk : smallPrimes293.all (fun p => decide (Nat.Prime p)) = true := by decide
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)

set_option maxRecDepth 4096 in
private theorem smallPrimes293_complete :
    ∀ p ≤ 300, Nat.Prime p → p ∈ smallPrimes293 := by
  have hchk : (List.range 301).all (fun p => !decide (Nat.Prime p) || smallPrimes293.contains p) = true := by
    decide
  intro p hp hpr
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.contains_eq_mem,
    decide_eq_true_eq] at h1
  rcases h1 with hnp | hmem
  · exact absurd hpr hnp
  · exact hmem

theorem isPrimeFast90000_iff {n : ℕ} (hn : n ≤ 90000) :
    isPrimeFast90000 n = true ↔ Nat.Prime n := by
  have hsq : ∀ x ∈ smallPrimes293Sq, x.2 = x.1 * x.1 := by decide
  have hsort : smallPrimes293Sq.Pairwise (fun a b => a.2 ≤ b.2) := by decide
  have hmap : smallPrimes293Sq.map Prod.fst = smallPrimes293 := by decide
  constructor
  · intro h
    unfold isPrimeFast90000 at h
    simp only [Bool.and_eq_true, fastLe_iff, noDivSq_eq_true_iff n hsq hsort] at h
    rcases h with ⟨hn2, hall⟩
    by_contra hnp
    have hmf_pr : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hmf_le300 : n.minFac ≤ 300 := by nlinarith
    have hmf_mem : n.minFac ∈ smallPrimes293 := smallPrimes293_complete n.minFac hmf_le300 hmf_pr
    rw [← hmap, List.mem_map] at hmf_mem
    rcases hmf_mem with ⟨x, hx, hxf⟩
    rcases hall x hx with hlt | hmod
    · rw [hxf] at hlt; omega
    · rw [hxf] at hmod; exact hmod (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · intro hpr
    unfold isPrimeFast90000
    simp only [Bool.and_eq_true, fastLe_iff, noDivSq_eq_true_iff n hsq hsort]
    refine ⟨hpr.two_le, fun x hx => ?_⟩
    by_cases hlt : n < x.1 * x.1
    · exact Or.inl hlt
    · right
      have hp_pr := smallPrimes293_all_prime x.1 (hmap ▸ List.mem_map_of_mem hx)
      intro hmod
      have hdvd : x.1 ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hpr).mp hdvd with h1 | h2
      · exact absurd (h1 ▸ hp_pr.two_le) (by decide)
      · have := hp_pr.two_le; nlinarith

/-! ## 3. Prime-Power Log Upper Bound `omegaLogHi` & Soundness -/

/-- Prime-factor log-sum upper bound for all prime factors `> cut` (for `n ≤ 18,500`). -/
def omegaLogHiAux (lhi : ℕ → ℕ) (cut : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, m, [] => if fastLt cut m then lhi m else 0
  | fuel + 1, m, p :: ps =>
    if fastLt m (p * p) then
      if fastLt cut m then lhi m else 0
    else if m % p == 0 then
      (if fastLt cut p then lhi p else 0) + omegaLogHiAux lhi cut fuel (m / p) (p :: ps)
    else
      omegaLogHiAux lhi cut fuel m ps

def omegaLogHi (lhi : ℕ → ℕ) (cut n : ℕ) : ℕ :=
  if fastLe n 1 then 0 else omegaLogHiAux lhi cut 60 n smallPrimes136

/-- Exact prime-power log sum over prime factors `> cut`. -/
noncomputable def sumLogCut (cut m : ℕ) : ℝ :=
  ∑ q ∈ m.primeFactors.filter (fun q => cut < q), (m.factorization q : ℝ) * Real.log (q : ℝ)

private theorem sumLogCut_one (cut : ℕ) : sumLogCut cut 1 = 0 := by
  simp [sumLogCut]

private theorem sumLogCut_prime {cut p : ℕ} (hp : Nat.Prime p) :
    sumLogCut cut p = if cut < p then Real.log (p : ℝ) else 0 := by
  unfold sumLogCut
  rw [hp.primeFactors]
  by_cases h : cut < p
  · simp [Finset.filter_singleton, h, hp.factorization_self]
  · simp [Finset.filter_singleton, h]

private theorem sumLogCut_mul {cut a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sumLogCut cut (a * b) = sumLogCut cut a + sumLogCut cut b := by
  unfold sumLogCut
  have h1 : ∑ q ∈ (a * b).primeFactors.filter (fun q => cut < q),
      ((a * b).factorization q : ℝ) * Real.log (q : ℝ) =
      ∑ q ∈ (a * b).primeFactors.filter (fun q => cut < q),
        ((a.factorization q : ℝ) * Real.log (q : ℝ) + (b.factorization q : ℝ) * Real.log (q : ℝ)) := by
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.cast_add, add_mul]
  rw [h1, Finset.sum_add_distrib]
  have hsubA : a.primeFactors.filter (fun q => cut < q) ⊆ (a * b).primeFactors.filter (fun q => cut < q) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqa, hcut⟩
    rw [Nat.mem_primeFactors] at hqa
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqa.1, dvd_mul_of_dvd_left hqa.2.1 b, mul_ne_zero ha hb⟩, hcut⟩
  have hsubB : b.primeFactors.filter (fun q => cut < q) ⊆ (a * b).primeFactors.filter (fun q => cut < q) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqb, hcut⟩
    rw [Nat.mem_primeFactors] at hqb
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqb.1, dvd_mul_of_dvd_right hqb.2.1 a, mul_ne_zero ha hb⟩, hcut⟩
  have heqA : ∑ q ∈ (a * b).primeFactors.filter (fun q => cut < q), (a.factorization q : ℝ) * Real.log (q : ℝ) =
      ∑ q ∈ a.primeFactors.filter (fun q => cut < q), (a.factorization q : ℝ) * Real.log (q : ℝ) := by
    symm; refine Finset.sum_subset hsubA (fun q hq hnot => ?_)
    rcases Finset.mem_filter.mp hq with ⟨hqab, hcut⟩
    have hnd : ¬ q ∣ a := fun hd =>
      hnot (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hqab).1, hd, ha⟩, hcut⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]; simp
  have heqB : ∑ q ∈ (a * b).primeFactors.filter (fun q => cut < q), (b.factorization q : ℝ) * Real.log (q : ℝ) =
      ∑ q ∈ b.primeFactors.filter (fun q => cut < q), (b.factorization q : ℝ) * Real.log (q : ℝ) := by
    symm; refine Finset.sum_subset hsubB (fun q hq hnot => ?_)
    rcases Finset.mem_filter.mp hq with ⟨hqab, hcut⟩
    have hnd : ¬ q ∣ b := fun hd =>
      hnot (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hqab).1, hd, hb⟩, hcut⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]; simp
  rw [heqA, heqB]

private theorem smallPrimes136_sorted_and_prime :
    smallPrimes136.Pairwise (· ≤ ·) ∧ ∀ p ∈ smallPrimes136, Nat.Prime p := by
  have h1 : smallPrimes136.Pairwise (· ≤ ·) := by decide
  have h2 : smallPrimes136.all (fun p => decide (Nat.Prime p)) = true := by decide
  exact ⟨h1, fun p hp => of_decide_eq_true (List.all_eq_true.mp h2 p hp)⟩

set_option maxRecDepth 4096 in
private theorem smallPrimes136_has_prime {q : ℕ} (hq : Nat.Prime q) (hq136 : q ≤ 136) :
    q ∈ smallPrimes136 := by
  have hchk : (List.range 137).all (fun p => !decide (Nat.Prime p) || smallPrimes136.contains p) = true := by
    decide
  have h1 := List.all_eq_true.mp hchk q (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.contains_eq_mem,
    decide_eq_true_eq] at h1
  rcases h1 with hbad | hmem
  · exact absurd hq hbad
  · exact hmem

private theorem omegaLogHiAux_sound {lhi : ℕ → ℕ} {cut : ℕ}
    (hlhi : ∀ n : ℕ, 1 ≤ n → n ≤ 18500 → Real.log (n : ℝ) ≤ (lhi n : ℝ) / (LOG_SCALE : ℝ))
    (hcut : 1 ≤ cut) :
    ∀ (fuel m : ℕ) (ps : List ℕ),
      1 ≤ m → m ≤ 18500 →
      ps.Pairwise (· ≤ ·) →
      (∀ p ∈ ps, Nat.Prime p) →
      (∀ q, Nat.Prime q → q ∣ m → q * q ≤ m → q ∈ ps) →
      Nat.log 2 m + ps.length + 1 ≤ fuel →
      sumLogCut cut m ≤ (omegaLogHiAux lhi cut fuel m ps : ℝ) / (LOG_SCALE : ℝ)
  | 0, _, _, _, _, _, _, _, hfuel => by omega
  | fuel + 1, m, [], hm1, hm18500, _, _, hcov, _ => by
    unfold omegaLogHiAux
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      rw [sumLogCut_one]
      have hf : fastLt cut 1 = false := by
        cases h : fastLt cut 1
        · rfl
        · have := fastLt_iff.mp h; omega
      rw [hf]; simp
    · have hpr : Nat.Prime m := by
        by_contra hnp
        have hmf_pr := Nat.minFac_prime (by omega : m ≠ 1)
        have hmf_sq : m.minFac * m.minFac ≤ m := by
          simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
        exact List.not_mem_nil (hcov m.minFac hmf_pr (Nat.minFac_dvd m) hmf_sq)
      rw [sumLogCut_prime hpr]
      by_cases hc : cut < m
      · rw [ite_eq_left hc, ite_eq_left (fastLt_iff.mpr hc)]
        exact hlhi m hm1 hm18500
      · have hf : fastLt cut m = false := by
          cases h : fastLt cut m
          · rfl
          · exact absurd (fastLt_iff.mp h) hc
        rw [ite_eq_right hc, hf]; simp
  | fuel + 1, m, p :: ps, hm1, hm18500, hsort, hpr_ps, hcov, hfuel => by
    unfold omegaLogHiAux
    have hp_pr : Nat.Prime p := hpr_ps p (List.mem_cons_self ..)
    have hps_sort : ps.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have hp_le_all : ∀ q ∈ ps, p ≤ q := (List.pairwise_cons.mp hsort).1
    by_cases hlt : m < p * p
    · rw [ite_eq_left (fastLt_iff.mpr hlt)]
      by_cases hm_eq1 : m = 1
      · subst hm_eq1
        rw [sumLogCut_one]
        have hf : fastLt cut 1 = false := by
          cases h : fastLt cut 1
          · rfl
          · have := fastLt_iff.mp h; omega
        rw [hf]; simp
      · have hpr : Nat.Prime m := by
          by_contra hnp
          have hmf_pr := Nat.minFac_prime (by omega : m ≠ 1)
          have hmf_sq : m.minFac * m.minFac ≤ m := by
            simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
          have hmem := hcov m.minFac hmf_pr (Nat.minFac_dvd m) hmf_sq
          have hp_le_mf : p ≤ m.minFac := by
            rcases List.mem_cons.mp hmem with rfl | hm'
            · exact le_rfl
            · exact hp_le_all _ hm'
          nlinarith
        rw [sumLogCut_prime hpr]
        by_cases hc : cut < m
        · rw [ite_eq_left hc, ite_eq_left (fastLt_iff.mpr hc)]
          exact hlhi m hm1 hm18500
        · have hf : fastLt cut m = false := by
            cases h : fastLt cut m
            · rfl
            · exact absurd (fastLt_iff.mp h) hc
          rw [ite_eq_right hc, hf]; simp
    · have hflt : fastLt m (p * p) = false := by
        cases h : fastLt m (p * p)
        · rfl
        · exact absurd (fastLt_iff.mp h) hlt
      rw [hflt]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hdvd : m % p = 0
      · have hbeq : (m % p == 0) = true := beq_iff_eq.mpr hdvd
        rw [hbeq]; simp only [↓reduceIte]
        have hp_dvd : p ∣ m := Nat.dvd_of_mod_eq_zero hdvd
        have hdiv_pos : 1 ≤ m / p := by
          have := hp_pr.two_le; have : p ≤ m := by nlinarith
          exact Nat.div_pos this hp_pr.pos
        have hmul_eq : m = p * (m / p) := (Nat.mul_div_cancel' hp_dvd).symm
        have hlog_drop : Nat.log 2 (m / p) + 1 ≤ Nat.log 2 m := by
          have h2le : 2 * (m / p) ≤ m := by
            have := hp_pr.two_le
            calc
              2 * (m / p) ≤ p * (m / p) := Nat.mul_le_mul_right _ this
              _ = m := hmul_eq.symm
          have hlog_mono := Nat.log_mono_right (b := 2) h2le
          have hlog2 : Nat.log 2 (2 * (m / p)) = Nat.log 2 (m / p) + 1 := by
            rw [mul_comm, Nat.log_mul_base (by decide) (by omega)]
          omega
        have ih := omegaLogHiAux_sound hlhi hcut fuel (m / p) (p :: ps) hdiv_pos
          (le_trans (Nat.div_le_self m p) hm18500) hsort hpr_ps
          (fun q hq hqd hqsq => hcov q hq (dvd_trans hqd (Nat.div_dvd_of_dvd hp_dvd))
            (le_trans hqsq (Nat.div_le_self m p)))
          (by omega)
        conv_lhs => rw [hmul_eq]
        rw [sumLogCut_mul hp_pr.ne_zero (by omega), sumLogCut_prime hp_pr, Nat.cast_add, add_div]
        have hp_le18500 : p ≤ 18500 := by have := hp_pr.two_le; nlinarith
        have hp_term : (if cut < p then Real.log (p : ℝ) else 0) ≤
            ((if fastLt cut p then lhi p else 0 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
          by_cases hc : cut < p
          · rw [ite_eq_left hc, ite_eq_left (fastLt_iff.mpr hc)]
            exact hlhi p hp_pr.pos hp_le18500
          · have hf : fastLt cut p = false := by
              cases h : fastLt cut p
              · rfl
              · exact absurd (fastLt_iff.mp h) hc
            rw [ite_eq_right hc, hf]; simp
        linarith
      · have hbeq : (m % p == 0) = false := beq_false_of_ne hdvd
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hnp_dvd : ¬ p ∣ m := fun h => hdvd (Nat.mod_eq_zero_of_dvd h)
        exact omegaLogHiAux_sound hlhi hcut fuel m ps hm1 hm18500 hps_sort
          (fun q hq => hpr_ps q (List.mem_cons_of_mem _ hq))
          (fun q hq hqd hqsq => by
            rcases List.mem_cons.mp (hcov q hq hqd hqsq) with rfl | hmem
            · exact absurd hqd hnp_dvd
            · exact hmem)
          (by simp only [List.length_cons] at hfuel; omega)

theorem omegaLogHi_sound {lhi : ℕ → ℕ} {cut n : ℕ}
    (hlhi : ∀ m : ℕ, 1 ≤ m → m ≤ 18500 → Real.log (m : ℝ) ≤ (lhi m : ℝ) / (LOG_SCALE : ℝ))
    (hcut : 1 ≤ cut) (hn1 : 1 ≤ n) (hn2 : n ≤ 18500) :
    sumLogCut cut n ≤ (omegaLogHi lhi cut n : ℝ) / (LOG_SCALE : ℝ) := by
  unfold omegaLogHi
  by_cases hle1 : n ≤ 1
  · have hn_eq1 : n = 1 := by omega
    subst hn_eq1; rw [sumLogCut_one]; simp [fastLe]
  · have hf : fastLe n 1 = false := by
      cases h : fastLe n 1
      · rfl
      · exact absurd (fastLe_iff.mp h) hle1
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hlog15 : Nat.log 2 n ≤ 15 := by
      have hlt : n < 2 ^ 16 := by omega
      have := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt
      omega
    have hlen : smallPrimes136.length = 32 := by decide
    refine omegaLogHiAux_sound hlhi hcut 60 n smallPrimes136 hn1 hn2
      smallPrimes136_sorted_and_prime.1 smallPrimes136_sorted_and_prime.2 ?_ (by omega)
    intro q hq _hqd hqsq
    exact smallPrimes136_has_prime hq (by nlinarith)

/-! ## 4. Pass-A Prime/Factorial Walker & Pass-B Rough-Composite Walker -/

/-- Exact mathematical Pass-A prefix sums up to `n` (inclusive). -/
def primeSpecPi (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun m => isPrimeFast18500 m = true)).card

def primeSpecTh (llo : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ m ∈ (Finset.Icc 1 n).filter (fun m => isPrimeFast18500 m = true), llo m

def primeSpecW (lhi : ℕ → ℕ) (cut n : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 n, omegaLogHi lhi cut m

private theorem primeSpec_succ (llo lhi : ℕ → ℕ) (n : ℕ) :
    primeSpecPi (n + 1) = primeSpecPi n + (if isPrimeFast18500 (n + 1) then 1 else 0) ∧
    primeSpecTh llo (n + 1) = primeSpecTh llo n + (if isPrimeFast18500 (n + 1) then llo (n + 1) else 0) ∧
    primeSpecW lhi 7 (n + 1) = primeSpecW lhi 7 n + omegaLogHi lhi 7 (n + 1) ∧
    primeSpecW lhi 11 (n + 1) = primeSpecW lhi 11 n + omegaLogHi lhi 11 (n + 1) := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold primeSpecPi; rw [hIcc, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => hnot (Finset.mem_filter.mp hm).1)]
    · omega
  · unfold primeSpecTh; rw [hIcc, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.sum_insert (fun hm => hnot (Finset.mem_filter.mp hm).1)]; omega
    · omega
  · unfold primeSpecW; rw [hIcc, Finset.sum_insert hnot]; omega
  · unfold primeSpecW; rw [hIcc, Finset.sum_insert hnot]; omega

/-- Chunked Pass-A walker checking an ordered list of checkpoints `(n, pi, th, w4, w5)`.
Uses strict `match` destructuring + early-exit `isPrimeFast18500Sq` to avoid kernel thunking. -/
def walkPrimeChunk (llo lhi : ℕ → ℕ) :
    ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) →
    Bool × (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | _, 0, st, cks => (true, st, cks)
  | n, steps + 1, (pi, th, w4, w5), cks =>
    match (if isPrimeFast18500Sq n then
             (pi + 1, th + llo n, w4 + omegaLogHi lhi 7 n, w5 + omegaLogHi lhi 11 n)
           else
             (pi, th, w4 + omegaLogHi lhi 7 n, w5 + omegaLogHi lhi 11 n)) with
    | (pi', th', w4', w5') =>
      match cks with
      | (cn, cpi, cth, cw4, cw5) :: rest =>
        if cn == n then
          if pi' == cpi && th' == cth && w4' == cw4 && w5' == cw5 then
            walkPrimeChunk llo lhi (n + 1) steps (pi', th', w4', w5') rest
          else (false, (pi', th', w4', w5'), cks)
        else
          walkPrimeChunk llo lhi (n + 1) steps (pi', th', w4', w5') cks
      | [] => walkPrimeChunk llo lhi (n + 1) steps (pi', th', w4', w5') []

theorem walkPrimeChunk_sound (llo lhi : ℕ → ℕ) :
    ∀ (steps n : ℕ) (st : ℕ × ℕ × ℕ × ℕ) (cks : List (ℕ × ℕ × ℕ × ℕ × ℕ)),
      1 ≤ n → n + steps - 1 ≤ 18500 →
      st = (primeSpecPi (n - 1), primeSpecTh llo (n - 1),
            primeSpecW lhi 7 (n - 1), primeSpecW lhi 11 (n - 1)) →
      (walkPrimeChunk llo lhi n steps st cks).1 = true →
      (walkPrimeChunk llo lhi n steps st cks).2.2 = [] →
      (walkPrimeChunk llo lhi n steps st cks).2.1 =
        (primeSpecPi (n + steps - 1), primeSpecTh llo (n + steps - 1),
         primeSpecW lhi 7 (n + steps - 1), primeSpecW lhi 11 (n + steps - 1)) ∧
      ∀ ck ∈ cks,
        ck.2 = (primeSpecPi ck.1, primeSpecTh llo ck.1,
                primeSpecW lhi 7 ck.1, primeSpecW lhi 11 ck.1)
  | 0, n, st, cks, _, _, hst, _, hemp => by
    unfold walkPrimeChunk at hemp ⊢
    dsimp only at hemp ⊢
    subst hemp
    exact ⟨by simpa using hst, fun _ h => absurd h (List.not_mem_nil)⟩
  | steps + 1, n, (pi, th, w4, w5), cks, hn1, hnub, hst, hok, hemp => by
    unfold walkPrimeChunk at hok hemp ⊢
    have hsucc := primeSpec_succ llo lhi (n - 1)
    have hn_eq : n - 1 + 1 = n := by omega
    rw [hn_eq] at hsucc
    rcases Prod.mk.inj hst with ⟨hpi, hrest1⟩
    rcases Prod.mk.inj hrest1 with ⟨hth, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨hw4, hw5⟩
    have hpr_eq : isPrimeFast18500Sq n = isPrimeFast18500 n := isPrimeFast18500Sq_eq (by omega)
    rw [hpr_eq] at hok hemp ⊢
    set st' : ℕ × ℕ × ℕ × ℕ :=
      if isPrimeFast18500 n then
        (pi + 1, th + llo n, w4 + omegaLogHi lhi 7 n, w5 + omegaLogHi lhi 11 n)
      else
        (pi, th, w4 + omegaLogHi lhi 7 n, w5 + omegaLogHi lhi 11 n)
    have hst' : st' = (primeSpecPi n, primeSpecTh llo n, primeSpecW lhi 7 n, primeSpecW lhi 11 n) := by
      dsimp only [st']
      rw [hsucc.1, hsucc.2.1, hsucc.2.2.1, hsucc.2.2.2, hpi, hth, hw4, hw5]
      by_cases hp : isPrimeFast18500 n = true <;> simp [hp]
    have hn1_sub : n + 1 - 1 = n := by omega
    have hsteps_eq : n + 1 + steps - 1 = n + (steps + 1) - 1 := by omega
    cases cks with
    | nil =>
      dsimp only at hok hemp ⊢
      have ih := walkPrimeChunk_sound llo lhi steps (n + 1) st' [] (by omega) (by omega)
        (by rw [hn1_sub]; exact hst') hok hemp
      exact ⟨by rw [← hsteps_eq]; exact ih.1, fun _ h => absurd h List.not_mem_nil⟩
    | cons ck rest =>
      rcases ck with ⟨cn, cpi, cth, cw4, cw5⟩
      dsimp only at hok hemp ⊢
      by_cases hcn : cn = n
      · have hbeq : (cn == n) = true := beq_iff_eq.mpr hcn
        rw [hbeq] at hok hemp ⊢; simp only [↓reduceIte] at hok hemp ⊢
        by_cases hmatch : (st'.1 == cpi && st'.2.1 == cth && st'.2.2.1 == cw4 && st'.2.2.2 == cw5) = true
        · rw [ite_eq_left hmatch] at hok hemp ⊢
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          have ih := walkPrimeChunk_sound llo lhi steps (n + 1) st' rest (by omega) (by omega)
            (by rw [hn1_sub]; exact hst') hok hemp
          refine ⟨by rw [← hsteps_eq]; exact ih.1, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · subst hcn
            rcases Prod.mk.inj hst' with ⟨e1, e2⟩
            rcases Prod.mk.inj e2 with ⟨e3, e4⟩
            rcases Prod.mk.inj e4 with ⟨e5, e6⟩
            exact Prod.ext (hmatch.1.1.1.symm.trans e1)
              (Prod.ext (hmatch.1.1.2.symm.trans e3)
                (Prod.ext (hmatch.1.2.symm.trans e5) (hmatch.2.symm.trans e6)))
          · exact ih.2 x hmem
        · rw [ite_eq_right hmatch] at hok; simp at hok
      · have hbeq : (cn == n) = false := beq_false_of_ne hcn
        rw [hbeq] at hok hemp ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hok hemp ⊢
        have ih := walkPrimeChunk_sound llo lhi steps (n + 1) st' ((cn, cpi, cth, cw4, cw5) :: rest)
          (by omega) (by omega) (by rw [hn1_sub]; exact hst') hok hemp
        exact ⟨by rw [← hsteps_eq]; exact ih.1, ih.2⟩

/-- Exact mathematical Pass-B rough-composite prefix counts and `llo`-sums on `[4, n]`. -/
def compSpecSet (copFn : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 4 n).filter (fun m => copFn m = true ∧ isPrimeFast90000 m = false)

def compSpecCnt (copFn : ℕ → Bool) (n : ℕ) : ℕ :=
  (compSpecSet copFn n).card

def compSpecSum (copFn : ℕ → Bool) (llo : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ m ∈ compSpecSet copFn n, llo m

private theorem compSpec_succ (copFn : ℕ → Bool) (llo : ℕ → ℕ) {n : ℕ} (hn : 3 ≤ n) :
    compSpecCnt copFn (n + 1) =
      compSpecCnt copFn n + (if copFn (n + 1) && !isPrimeFast90000 (n + 1) then 1 else 0) ∧
    compSpecSum copFn llo (n + 1) =
      compSpecSum copFn llo n + (if copFn (n + 1) && !isPrimeFast90000 (n + 1) then llo (n + 1) else 0) := by
  have hIcc : Finset.Icc 4 (n + 1) = insert (n + 1) (Finset.Icc 4 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n + 1 ∉ Finset.Icc 4 n := by simp
  have hpred : (copFn (n + 1) = true ∧ isPrimeFast90000 (n + 1) = false) ↔
      (copFn (n + 1) && !isPrimeFast90000 (n + 1)) = true := by
    simp [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · unfold compSpecCnt compSpecSet; rw [hIcc, Finset.filter_insert]
    by_cases h : copFn (n + 1) = true ∧ isPrimeFast90000 (n + 1) = false
    · rw [ite_eq_left h, ite_eq_left (hpred.mp h),
        Finset.card_insert_of_notMem (fun hm => hnot (Finset.mem_filter.mp hm).1)]
    · have hf : (copFn (n + 1) && !isPrimeFast90000 (n + 1)) = false := by
        cases hb : copFn (n + 1) && !isPrimeFast90000 (n + 1)
        · rfl
        · exact absurd (hpred.mpr hb) h
      rw [ite_eq_right h, hf]; simp
  · unfold compSpecSum compSpecSet; rw [hIcc, Finset.filter_insert]
    by_cases h : copFn (n + 1) = true ∧ isPrimeFast90000 (n + 1) = false
    · rw [ite_eq_left h, ite_eq_left (hpred.mp h),
        Finset.sum_insert (fun hm => hnot (Finset.mem_filter.mp hm).1)]; omega
    · have hf : (copFn (n + 1) && !isPrimeFast90000 (n + 1)) = false := by
        cases hb : copFn (n + 1) && !isPrimeFast90000 (n + 1)
        · rfl
        · exact absurd (hpred.mpr hb) h
      rw [ite_eq_right h, hf]; simp

/-- Chunked Pass-B rough-composite walker checking ordered checkpoints `(c_b, cnt, sumLo)`.
Uses strict `match` destructuring on `copFn n && !isPrimeFast90000 n` so `isPrimeFast90000` is
evaluated AT MOST ONCE per step with ZERO kernel call-by-name duplication. -/
def walkCompChunk (copFn : ℕ → Bool) (llo : ℕ → ℕ) :
    ℕ → ℕ → (ℕ × ℕ) → List (ℕ × ℕ × ℕ) →
    Bool × (ℕ × ℕ) × List (ℕ × ℕ × ℕ)
  | _, 0, st, cks => (true, st, cks)
  | n, steps + 1, (cnt, slo), cks =>
    match (if copFn n && !isPrimeFast90000 n then (cnt + 1, slo + llo n) else (cnt, slo)) with
    | (cnt', slo') =>
      match cks with
      | (cn, ccnt, cslo) :: rest =>
        if cn == n then
          if cnt' == ccnt && slo' == cslo then
            walkCompChunk copFn llo (n + 1) steps (cnt', slo') rest
          else (false, (cnt', slo'), cks)
        else
          walkCompChunk copFn llo (n + 1) steps (cnt', slo') cks
      | [] => walkCompChunk copFn llo (n + 1) steps (cnt', slo') []

theorem walkCompChunk_sound (copFn : ℕ → Bool) (llo : ℕ → ℕ) :
    ∀ (steps n : ℕ) (st : ℕ × ℕ) (cks : List (ℕ × ℕ × ℕ)),
      4 ≤ n →
      st = (compSpecCnt copFn (n - 1), compSpecSum copFn llo (n - 1)) →
      (walkCompChunk copFn llo n steps st cks).1 = true →
      (walkCompChunk copFn llo n steps st cks).2.2 = [] →
      (walkCompChunk copFn llo n steps st cks).2.1 =
        (compSpecCnt copFn (n + steps - 1), compSpecSum copFn llo (n + steps - 1)) ∧
      ∀ ck ∈ cks, ck.2 = (compSpecCnt copFn ck.1, compSpecSum copFn llo ck.1)
  | 0, n, st, cks, _, hst, _, hemp => by
    unfold walkCompChunk at hemp ⊢; dsimp only at hemp ⊢; subst hemp
    exact ⟨by simpa using hst, fun _ h => absurd h List.not_mem_nil⟩
  | steps + 1, n, (cnt, slo), cks, hn4, hst, hok, hemp => by
    unfold walkCompChunk at hok hemp ⊢
    have hsucc := compSpec_succ copFn llo (n := n - 1) (by omega)
    have hn_eq : n - 1 + 1 = n := by omega
    rw [hn_eq] at hsucc
    rcases Prod.mk.inj hst with ⟨hcnt, hslo⟩
    set st' : ℕ × ℕ :=
      if copFn n && !isPrimeFast90000 n then (cnt + 1, slo + llo n) else (cnt, slo)
    have hst' : st' = (compSpecCnt copFn n, compSpecSum copFn llo n) := by
      dsimp only [st']; rw [hsucc.1, hsucc.2, hcnt, hslo]
      by_cases hc : (copFn n && !isPrimeFast90000 n) = true <;> simp [hc]
    have hn1_sub : n + 1 - 1 = n := by omega
    have hsteps_eq : n + 1 + steps - 1 = n + (steps + 1) - 1 := by omega
    cases cks with
    | nil =>
      dsimp only at hok hemp ⊢
      have ih := walkCompChunk_sound copFn llo steps (n + 1) st' [] (by omega)
        (by rw [hn1_sub]; exact hst') hok hemp
      exact ⟨by rw [← hsteps_eq]; exact ih.1, fun _ h => absurd h List.not_mem_nil⟩
    | cons ck rest =>
      rcases ck with ⟨cn, ccnt, cslo⟩
      dsimp only at hok hemp ⊢
      by_cases hcn : cn = n
      · have hbeq : (cn == n) = true := beq_iff_eq.mpr hcn
        rw [hbeq] at hok hemp ⊢; simp only [↓reduceIte] at hok hemp ⊢
        by_cases hmatch : (st'.1 == ccnt && st'.2 == cslo) = true
        · rw [ite_eq_left hmatch] at hok hemp ⊢
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          have ih := walkCompChunk_sound copFn llo steps (n + 1) st' rest (by omega)
            (by rw [hn1_sub]; exact hst') hok hemp
          refine ⟨by rw [← hsteps_eq]; exact ih.1, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · subst hcn
            rcases Prod.mk.inj hst' with ⟨e1, e2⟩
            exact Prod.ext (hmatch.1.symm.trans e1) (hmatch.2.symm.trans e2)
          · exact ih.2 x hmem
        · rw [ite_eq_right hmatch] at hok; simp at hok
      · have hbeq : (cn == n) = false := beq_false_of_ne hcn
        rw [hbeq] at hok hemp ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hok hemp ⊢
        have ih := walkCompChunk_sound copFn llo steps (n + 1) st' ((cn, ccnt, cslo) :: rest)
          (by omega) (by rw [hn1_sub]; exact hst') hok hemp
        exact ⟨by rw [← hsteps_eq]; exact ih.1, ih.2⟩

/-! ## 5. Inner-Prime Sieve Bounds (`P7`, `P8`) & 10-Line Exchange Soundness -/

theorem inner_primes_le_sieve7 {a b k : ℕ} (hk : 4 ≤ k) (hk_eq : k = b - a + 1) (ha : 20 < a) :
    ((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card ≤ (3072 * (k - 2) + 128 * 17017) / 17017 := by
  let P7 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17}
  have hcard : P7.card = 7 := by decide
  have hpr : ∀ p ∈ P7, Nat.Prime p := by
    intro p hp; simp only [P7, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlt : ∀ p ∈ P7, p < a := by
    intro p hp; simp only [P7, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hs := inner_primes_le_sieve hk hk_eq (by rw [hcard]; decide) hpr hlt
  have hprod : ∏ p ∈ P7, (1 - (1 : ℝ) / (p : ℝ)) = 3072 / 17017 := by dsimp [P7]; norm_num
  rw [hprod, hcard] at hs
  have hmul : (((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card : ℝ) * 17017 ≤
      ((3072 * (k - 2) + 128 * 17017 : ℕ) : ℝ) := by
    push_cast; linarith
  have hnat : ((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card * 17017 ≤
      3072 * (k - 2) + 128 * 17017 := by exact_mod_cast hmul
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 17017)).mpr hnat

theorem inner_primes_le_sieve8 {a b k : ℕ} (hk : 4 ≤ k) (hk_eq : k = b - a + 1) (ha : 20 < a) :
    ((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card ≤ (55296 * (k - 2) + 256 * 323323) / 323323 := by
  let P8 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19}
  have hcard : P8.card = 8 := by decide
  have hpr : ∀ p ∈ P8, Nat.Prime p := by
    intro p hp; simp only [P8, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlt : ∀ p ∈ P8, p < a := by
    intro p hp; simp only [P8, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hs := inner_primes_le_sieve hk hk_eq (by rw [hcard]; decide) hpr hlt
  have hprod : ∏ p ∈ P8, (1 - (1 : ℝ) / (p : ℝ)) = 55296 / 323323 := by dsimp [P8]; norm_num
  rw [hprod, hcard] at hs
  have hmul : (((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card : ℝ) * 323323 ≤
      ((55296 * (k - 2) + 256 * 323323 : ℕ) : ℝ) := by
    push_cast; linarith
  have hnat : ((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card * 323323 ≤
      55296 * (k - 2) + 256 * 323323 := by exact_mod_cast hmul
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 323323)).mpr hnat

/-- Core exchange lemma: if `|A| ≤ |U|`, every `x ∈ A \ U` satisfies `1 ≤ x ≤ c_b`, and
every `u ∈ U \ A` satisfies `c_b < u`, then `∑_{x ∈ A} log x ≤ ∑_{u ∈ U} log u`. -/
theorem sum_log_exchange {A U : Finset ℕ} {c_b : ℕ}
    (hc : 1 ≤ c_b) (hcard : A.card ≤ U.card)
    (hA_pos : ∀ x ∈ A, 1 ≤ x)
    (hAU_le : ∀ x ∈ A \ U, x ≤ c_b)
    (hUA_gt : ∀ u ∈ U \ A, c_b < u) :
    ∑ x ∈ A, Real.log (x : ℝ) ≤ ∑ u ∈ U, Real.log (u : ℝ) := by
  have hA_split : ∑ x ∈ A, Real.log (x : ℝ) =
      ∑ x ∈ A ∩ U, Real.log (x : ℝ) + ∑ x ∈ A \ U, Real.log (x : ℝ) := by
    have h1 : A = (A ∩ U) ∪ (A \ U) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (A ∩ U) (A \ U) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    conv_lhs => rw [h1, Finset.sum_union hdisj]
  have hU_split : ∑ u ∈ U, Real.log (u : ℝ) =
      ∑ u ∈ A ∩ U, Real.log (u : ℝ) + ∑ u ∈ U \ A, Real.log (u : ℝ) := by
    have h1 : U = (A ∩ U) ∪ (U \ A) := by
      ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (A ∩ U) (U \ A) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    conv_lhs => rw [h1, Finset.sum_union hdisj]
  have hcard_diff : (A \ U).card ≤ (U \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A U
    have h2 := Finset.card_sdiff_add_card_inter U A
    rw [Finset.inter_comm] at h2
    omega
  have hc_pos : (0 : ℝ) < (c_b : ℝ) := Nat.cast_pos.mpr hc
  have hlogc_nn : 0 ≤ Real.log (c_b : ℝ) := Real.log_nonneg (by exact_mod_cast hc)
  have hleft_le : ∑ x ∈ A \ U, Real.log (x : ℝ) ≤ ((A \ U).card : ℝ) * Real.log (c_b : ℝ) := by
    calc
      ∑ x ∈ A \ U, Real.log (x : ℝ) ≤ ∑ _x ∈ A \ U, Real.log (c_b : ℝ) :=
        Finset.sum_le_sum (fun x hx => Real.log_le_log
          (Nat.cast_pos.mpr (hA_pos x (Finset.mem_sdiff.mp hx).1)) (by exact_mod_cast hAU_le x hx))
      _ = ((A \ U).card : ℝ) * Real.log (c_b : ℝ) := by simp
  have hright_ge : ((U \ A).card : ℝ) * Real.log (c_b : ℝ) ≤ ∑ u ∈ U \ A, Real.log (u : ℝ) := by
    calc
      ((U \ A).card : ℝ) * Real.log (c_b : ℝ) = ∑ _u ∈ U \ A, Real.log (c_b : ℝ) := by simp
      _ ≤ ∑ u ∈ U \ A, Real.log (u : ℝ) :=
        Finset.sum_le_sum (fun u hu => Real.log_le_log hc_pos
          (by exact_mod_cast le_of_lt (hUA_gt u hu)))
  have hmid : ((A \ U).card : ℝ) * Real.log (c_b : ℝ) ≤ ((U \ A).card : ℝ) * Real.log (c_b : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_diff) hlogc_nn
  linarith

/-- Helper: `m1 ∈ {4, 5}` bridge between `firstPrimesFinset m1` and `cop210` / `cop2310`. -/
private theorem copFn_of_not_dvd_S {m1 : ℕ} {copFn : ℕ → Bool}
    (hm1 : (m1 = 4 ∧ copFn = cop210) ∨ (m1 = 5 ∧ copFn = cop2310))
    {u : ℕ} (hnd : ∀ p ∈ firstPrimesFinset m1, ¬ p ∣ u) :
    copFn u = true := by
  rcases hm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [cop210_iff]
    have hfac : (210 : ℕ) = 2 * (3 * (5 * 7)) := by decide
    rw [hfac, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [Nat.coprime_comm, (by decide : Nat.Prime _).coprime_iff_not_dvd]; exact hnd _ (by decide))
  · rw [cop2310_iff]
    have hfac : (2310 : ℕ) = 2 * (3 * (5 * (7 * 11))) := by decide
    rw [hfac, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [Nat.coprime_comm, (by decide : Nat.Prime _).coprime_iff_not_dvd]; exact hnd _ (by decide))

/-- **Master Pure-Kernel `SizeBound` Interval Soundness (`sizeBound_interval_sound`)**:
Eliminates ALL composite `l`-th power blocks with `k ∈ [k1, k2]` and `a > k ^ l` from a single
verified interval record! ZERO external compute certificates! -/
theorem sizeBound_interval_sound
    {llo lhi : ℕ → ℕ}
    (hllo : ∀ n : ℕ, 1 ≤ n → n ≤ 90000 → (llo n : ℝ) / (LOG_SCALE : ℝ) ≤ Real.log (n : ℝ))
    (hlhi : ∀ n : ℕ, 1 ≤ n → n ≤ 18500 → Real.log (n : ℝ) ≤ (lhi n : ℝ) / (LOG_SCALE : ℝ))
    {a b l k k1 k2 m1 D_ub R O_ub C_cnt c_b O_lo C_lo W_hi : ℕ}
    {copFn : ℕ → Bool}
    (hl : 3 ≤ l) [NeZero l] (hblk : IsCompositeBlock a b) (hk_eq : k = b - a + 1)
    (hk1_ge : 20 ≤ k1) (hk1 : k1 ≤ k) (hk2 : k ≤ k2) (hk2_le : k2 ≤ 18500)
    (ha : k ^ l < a)
    (hm1 : (m1 = 4 ∧ copFn = cop210) ∨ (m1 = 5 ∧ copFn = cop2310))
    (hD : ((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card ≤ D_ub)
    (hR : ∀ M : Finset ℕ,
      (∀ x ∈ M, a ≤ x ∧ x ≤ a + k - 1) →
      (∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p) →
      collisionCount l M (primesBelowFinset k \ firstPrimesFinset m1) ≤ R)
    (hO_ub : primeSpecPi (k2 - 1) - m1 = O_ub)
    (hO_lo : primeSpecTh llo (k1 - 1) - primeSpecTh llo (if m1 = 4 then 7 else 11) = O_lo)
    (hW_hi : primeSpecW lhi (if m1 = 4 then 7 else 11) (k2 - 1) = W_hi)
    (hC_cnt : compSpecCnt copFn c_b = C_cnt)
    (hC_lo : compSpecSum copFn llo c_b = C_lo)
    (hcb_ge : k2 ≤ c_b) (hcb_le : c_b ≤ 90000)
    (hcard_ok : 1 + O_ub + C_cnt ≤ k1 - D_ub - O_ub - R)
    (hlog_ok : W_hi < O_lo + C_lo) :
    ¬ IsPerfectPower l (compositeProd a b) := by
  intro hpow
  let S := firstPrimesFinset m1
  let cut := if m1 = 4 then 7 else 11
  have hm1_le5 : m1 ≤ 5 := by rcases hm1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hcut_ge1 : 1 ≤ cut := by dsimp [cut]; split_ifs <;> omega
  have hS_card : S.card = m1 := by rcases hm1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hS_sub_k1 : S ⊆ primesBelowFinset k1 := by
    intro p hp
    rcases hm1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have : p ∈ ({2, 3, 5, 7} : Finset ℕ) := by simpa [S, firstPrimesFinset] using hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> exact mem_primesBelowFinset.mpr ⟨by omega, by decide⟩
    · have : p ∈ ({2, 3, 5, 7, 11} : Finset ℕ) := by simpa [S, firstPrimesFinset] using hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl <;> exact mem_primesBelowFinset.mpr ⟨by omega, by decide⟩
  have hS_eq_Icc : S = (Finset.Icc 1 cut).filter (fun m => isPrimeFast18500 m = true) := by
    rcases hm1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hprimes_eq : ∀ n ≤ 18500,
      primesBelowFinset (n + 1) = (Finset.Icc 1 n).filter (fun m => isPrimeFast18500 m = true) := by
    intro n hn
    ext p
    simp only [mem_primesBelowFinset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hlt, hpr⟩
      exact ⟨⟨hpr.pos, by omega⟩, (isPrimeFast18500_iff (by omega)).mpr hpr⟩
    · rintro ⟨⟨_, hle⟩, hchk⟩
      exact ⟨by omega, (isPrimeFast18500_iff (by omega)).mp hchk⟩
  have hS_mem_cut : ∀ p, Nat.Prime p → (p ∈ S ↔ p ≤ cut) := by
    intro p hpr
    rw [hS_eq_Icc, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hle⟩, _⟩; exact hle
    · intro hle
      have hle18500 : p ≤ 18500 := by dsimp only [cut] at hle; split_ifs at hle <;> omega
      exact ⟨⟨hpr.pos, hle⟩, (isPrimeFast18500_iff hle18500).mpr hpr⟩
  -- Step 1: Extract U from lemmaW_mult
  have hT_win := compositeBlock_to_roughDeletedWindow hblk hk_eq
    (by have : k ≤ k ^ l := Nat.le_self_pow (by omega) k; omega) hpow
  let T := (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime
  let M := Finset.Icc a (a + k - 1) \ T
  have hm1_a : 1 ≤ a := by have := pow_pos (by omega : 0 < k) l; omega
  have hM_win : ∀ x ∈ M, a ≤ x ∧ x ≤ a + k - 1 :=
    fun x hx => Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
  have hM_rough : ∀ x ∈ M, ∀ p, Nat.Prime p → k ≤ p → l ∣ x.factorization p :=
    roughDeleted_rough_dvd hm1_a hT_win
  have hT_sub : T ⊆ Finset.Icc a (a + k - 1) := by
    intro p hp; have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1; rw [Finset.mem_Icc]; omega
  have hM_card : M.card = k - T.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, Nat.card_Icc]; omega
  let O := primesBelowFinset k \ S
  obtain ⟨U, hU_card, hU_pos, hU_smooth, hU_dvd⟩ :=
    lemmaW_mult hl (by omega) ha hM_win (hR M hM_win hM_rough)
  -- Step 2: Cardinality bounds on O and A = {1} ∪ O ∪ C_b
  have hO_sub_k2 : O ⊆ primesBelowFinset k2 \ S :=
    Finset.sdiff_subset_sdiff (fun p hp => by
      rcases mem_primesBelowFinset.mp hp with ⟨h1, h2⟩
      exact mem_primesBelowFinset.mpr ⟨by omega, h2⟩) Finset.Subset.rfl
  have hS_sub_k2 : S ⊆ primesBelowFinset k2 := Finset.Subset.trans hS_sub_k1 (fun p hp => by
    rcases mem_primesBelowFinset.mp hp with ⟨h1, h2⟩
    exact mem_primesBelowFinset.mpr ⟨by omega, h2⟩)
  have hO_card_le : O.card ≤ O_ub := by
    have h1 := Finset.card_le_card hO_sub_k2
    have hcard2 : (primesBelowFinset k2 \ S).card = (primesBelowFinset k2).card - m1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub_k2, hS_card]
    have h2 : primesBelowFinset k2 = (Finset.Icc 1 (k2 - 1)).filter (fun m => isPrimeFast18500 m = true) := by
      have := hprimes_eq (k2 - 1) (by omega)
      rwa [show k2 - 1 + 1 = k2 by omega] at this
    rw [hcard2, h2] at h1
    change O.card ≤ primeSpecPi (k2 - 1) - m1 at h1
    omega
  let Cb := compSpecSet copFn c_b
  let A : Finset ℕ := ({1} : Finset ℕ) ∪ O ∪ Cb
  have hCb_mem : ∀ c ∈ Cb, 4 ≤ c ∧ c ≤ c_b ∧ copFn c = true ∧ ¬ Nat.Prime c := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hIcc, hcop, hnp⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨h4, hle⟩
    refine ⟨h4, hle, hcop, fun hpr => ?_⟩
    have := (isPrimeFast90000_iff (by omega)).mpr hpr
    rw [this] at hnp; simp at hnp
  have hdisj_1_O : Disjoint ({1} : Finset ℕ) O := by
    rw [Finset.disjoint_left]; intro x h1 hO
    rw [Finset.mem_singleton] at h1; subst h1
    exact (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hO).1).2.ne_one rfl
  have hdisj_1O_Cb : Disjoint (({1} : Finset ℕ) ∪ O) Cb := by
    rw [Finset.disjoint_left]; intro x hx hCb
    have hc := hCb_mem x hCb
    rcases Finset.mem_union.mp hx with h1 | hO
    · rw [Finset.mem_singleton] at h1; omega
    · exact hc.2.2.2 (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hO).1).2
  have hA_card : A.card = 1 + O.card + C_cnt := by
    dsimp only [A]
    rw [Finset.card_union_of_disjoint hdisj_1O_Cb, Finset.card_union_of_disjoint hdisj_1_O,
      Finset.card_singleton, ← hC_cnt]; rfl
  have hA_le_U : A.card ≤ U.card := by
    change T.card ≤ D_ub at hD
    change M.card - O.card - R ≤ U.card at hU_card
    omega
  have hA_pos : ∀ x ∈ A, 1 ≤ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1O | hCb
    · rcases Finset.mem_union.mp h1O with h1 | hO
      · rw [Finset.mem_singleton] at h1; omega
      · exact (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hO).1).2.pos
    · exact le_trans (by decide : 1 ≤ 4) (hCb_mem x hCb).1
  have hAU_le : ∀ x ∈ A \ U, x ≤ c_b := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1 with h1O | hCb
    · rcases Finset.mem_union.mp h1O with h1 | hO
      · rw [Finset.mem_singleton] at h1; omega
      · have := (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hO).1).1; omega
    · exact (hCb_mem x hCb).2.1
  have hUA_gt : ∀ u ∈ U \ A, c_b < u := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huU, huNotA⟩
    by_contra hle
    have hu_le : u ≤ c_b := by omega
    have hu_pos := hU_pos u huU
    by_cases hu1 : u = 1
    · exact huNotA (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hu1)))
    · by_cases hu_pr : Nat.Prime u
      · have huO : u ∈ O := by
          by_contra hnotO
          exact hU_smooth u huU u hu_pr hnotO dvd_rfl
        exact huNotA (Finset.mem_union_left _ (Finset.mem_union_right _ huO))
      · have hu4 : 4 ≤ u := by
          have : u ≠ 0 := by omega
          have : u ≠ 2 := fun h => hu_pr (h ▸ (by decide : Nat.Prime 2))
          have : u ≠ 3 := fun h => hu_pr (h ▸ (by decide : Nat.Prime 3))
          omega
        have hnd_S : ∀ p ∈ S, ¬ p ∣ u := by
          intro p hp
          have hp_pr : Nat.Prime p := (mem_primesBelowFinset.mp (hS_sub_k1 hp)).2
          have hp_notO : p ∉ O := fun h => (Finset.mem_sdiff.mp h).2 hp
          exact hU_smooth u huU p hp_pr hp_notO
        have hcop : copFn u = true := copFn_of_not_dvd_S hm1 hnd_S
        have hnf : isPrimeFast90000 u = false := by
          cases hf : isPrimeFast90000 u
          · rfl
          · exact absurd ((isPrimeFast90000_iff (by omega)).mp hf) hu_pr
        have huCb : u ∈ Cb := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu4, hu_le⟩, hcop, hnf⟩
        exact huNotA (Finset.mem_union_right _ huCb)
  -- Step 3: Apply the 10-line exchange lemma
  have hexch := sum_log_exchange (by omega) hA_le_U hA_pos hAU_le hUA_gt
  -- Step 4: Lower bound ∑_{x ∈ A} log x ≥ (O_lo + C_lo) / LOG_SCALE
  have hA_sum : ∑ x ∈ A, Real.log (x : ℝ) = ∑ p ∈ O, Real.log (p : ℝ) + ∑ c ∈ Cb, Real.log (c : ℝ) := by
    dsimp only [A]
    rw [Finset.sum_union hdisj_1O_Cb, Finset.sum_union hdisj_1_O, Finset.sum_singleton]
    simp
  have hO1_sub : primesBelowFinset k1 \ S ⊆ O :=
    Finset.sdiff_subset_sdiff (fun p hp => by
      rcases mem_primesBelowFinset.mp hp with ⟨h1, h2⟩
      exact mem_primesBelowFinset.mpr ⟨by omega, h2⟩) Finset.Subset.rfl
  have hO_sum_lb : (O_lo : ℝ) / (LOG_SCALE : ℝ) ≤ ∑ p ∈ O, Real.log (p : ℝ) := by
    have h1 : ∑ p ∈ primesBelowFinset k1 \ S, Real.log (p : ℝ) ≤ ∑ p ∈ O, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hO1_sub (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1).2.pos))
    have hS_sub_k1_f : (Finset.Icc 1 cut).filter (fun m => isPrimeFast18500 m = true) ⊆
        (Finset.Icc 1 (k1 - 1)).filter (fun m => isPrimeFast18500 m = true) := by
      have hk1_eq := hprimes_eq (k1 - 1) (by omega)
      rw [show k1 - 1 + 1 = k1 by omega] at hk1_eq
      rw [← hS_eq_Icc, ← hk1_eq]; exact hS_sub_k1
    have hO1_eq : primesBelowFinset k1 \ S =
        (Finset.Icc 1 (k1 - 1)).filter (fun m => isPrimeFast18500 m = true) \
        (Finset.Icc 1 cut).filter (fun m => isPrimeFast18500 m = true) := by
      have hk1_eq := hprimes_eq (k1 - 1) (by omega)
      rw [show k1 - 1 + 1 = k1 by omega] at hk1_eq
      rw [hk1_eq, hS_eq_Icc]
    have hOlo_eq : O_lo = ∑ p ∈ primesBelowFinset k1 \ S, llo p := by
      rw [← hO_lo, hO1_eq]
      change (∑ m ∈ (Finset.Icc 1 (k1 - 1)).filter (fun m => isPrimeFast18500 m = true), llo m) -
        (∑ m ∈ (Finset.Icc 1 cut).filter (fun m => isPrimeFast18500 m = true), llo m) = _
      have hadd := Finset.sum_sdiff (f := llo) hS_sub_k1_f
      omega
    have h2 : (O_lo : ℝ) / (LOG_SCALE : ℝ) ≤ ∑ p ∈ primesBelowFinset k1 \ S, Real.log (p : ℝ) := by
      rw [hOlo_eq, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum (fun p hp => ?_)
      rcases mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1 with ⟨hlt, hpr⟩
      exact hllo p hpr.pos (by omega)
    linarith
  have hC_sum_lb : (C_lo : ℝ) / (LOG_SCALE : ℝ) ≤ ∑ c ∈ Cb, Real.log (c : ℝ) := by
    rw [← hC_lo]
    change ((∑ c ∈ Cb, llo c : ℕ) : ℝ) / (LOG_SCALE : ℝ) ≤ _
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum (fun c hc => ?_)
    have hcm := hCb_mem c hc
    exact hllo c (by omega) (by omega)
  -- Step 5: Upper bound ∑_{u ∈ U} log u ≤ W_hi / LOG_SCALE
  have hU_sum_ub : ∑ u ∈ U, Real.log (u : ℝ) ≤ (W_hi : ℝ) / (LOG_SCALE : ℝ) := by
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
    have hfac_eq : (k - 1).factorial = ∏ m ∈ Finset.Icc 1 (k - 1), m := by
      clear * -; induction (k - 1) with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [Nat.factorial_succ, hIcc, Finset.prod_insert (by simp), ih]
    have hfac_sum : ∀ p, ((k - 1).factorial.factorization p : ℝ) =
        ∑ m ∈ Finset.Icc 1 (k - 1), (m.factorization p : ℝ) := by
      intro p
      rw [hfac_eq, Nat.factorization_prod (fun m hm => by have := (Finset.mem_Icc.mp hm).1; omega),
        Finsupp.finsetSum_apply, Nat.cast_sum]
    have hswap : ∑ p ∈ O, (((k - 1).factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) =
        ∑ m ∈ Finset.Icc 1 (k - 1), ∑ p ∈ O, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      simp_rw [hfac_sum, Finset.sum_mul]
      exact Finset.sum_comm
    have hterm_le : ∀ m ∈ Finset.Icc 1 (k - 1),
        ∑ p ∈ O, (m.factorization p : ℝ) * Real.log (p : ℝ) ≤ sumLogCut cut m := by
      intro m hm
      have hm_ne0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
      have hsub : O.filter (fun p => p ∣ m) ⊆ m.primeFactors.filter (fun p => cut < p) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpO, hpm⟩
        rcases Finset.mem_sdiff.mp hpO with ⟨hp_lt, hp_notS⟩
        have hpr := (mem_primesBelowFinset.mp hp_lt).2
        have hgt : cut < p := by
          by_contra hle; exact hp_notS ((hS_mem_cut p hpr).mpr (by omega))
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpm, hm_ne0⟩, hgt⟩
      have heq_f : ∑ p ∈ O, (m.factorization p : ℝ) * Real.log (p : ℝ) =
          ∑ p ∈ O.filter (fun p => p ∣ m), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun p _ hnot => ?_)
        have hnd : ¬ p ∣ m := fun hd => hnot (Finset.mem_filter.mpr ⟨‹_›, hd⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hnd]; simp
      rw [heq_f]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ =>
        mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1.pos)))
    have hsum_le_W : ∑ m ∈ Finset.Icc 1 (k - 1), sumLogCut cut m ≤ (W_hi : ℝ) / (LOG_SCALE : ℝ) := by
      have hIcc_sub : Finset.Icc 1 (k - 1) ⊆ Finset.Icc 1 (k2 - 1) :=
        Finset.Icc_subset_Icc_right (by omega)
      calc
        ∑ m ∈ Finset.Icc 1 (k - 1), sumLogCut cut m
            ≤ ∑ m ∈ Finset.Icc 1 (k - 1), (omegaLogHi lhi cut m : ℝ) / (LOG_SCALE : ℝ) :=
          Finset.sum_le_sum (fun m hm => omegaLogHi_sound hlhi hcut_ge1
            (Finset.mem_Icc.mp hm).1 (by have := (Finset.mem_Icc.mp hm).2; omega))
        _ ≤ ∑ m ∈ Finset.Icc 1 (k2 - 1), (omegaLogHi lhi cut m : ℝ) / (LOG_SCALE : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub (fun _ _ _ => by positivity)
        _ = (W_hi : ℝ) / (LOG_SCALE : ℝ) := by
          rw [← Finset.sum_div, ← Nat.cast_sum, ← hW_hi]; rfl
    have hsum1 := Finset.sum_le_sum hterm_le
    linarith
  -- Step 6: Contradiction from W_hi < O_lo + C_lo!
  have hlt_r : (W_hi : ℝ) / (LOG_SCALE : ℝ) < ((O_lo + C_lo : ℕ) : ℝ) / (LOG_SCALE : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hlog_ok) log_scale_pos
  rw [Nat.cast_add, add_div] at hlt_r
  linarith

/-! ## 6. Fast Step-by-2 `cop30030` Sliding Window for Even `w` -/

/-- Step-by-2 sliding checker on odd `r = 2q + 1` for even `w`: skips even `r` where both endpoints are even! -/
def checkSlideEven30030 (w B : ℕ) : ℕ → ℕ → ℕ → Bool × ℕ
  | _, 0, cur => (true, cur)
  | r, steps + 1, cur =>
    if fastLe cur B then
      let cur' := cur + (if cop30030 (r + w) then 1 else 0) - (if cop30030 r then 1 else 0)
      checkSlideEven30030 w B (r + 2) steps cur'
    else (false, cur)

private theorem cop30030_even {n : ℕ} (he : n % 2 = 0) : cop30030 n = false := by
  unfold cop30030; simp [he]

private theorem windowCard_step_even30030 {r w : ℕ} (hro : r % 2 = 1) (hwe : w % 2 = 0) :
    ((Finset.range w).filter (fun i => cop30030 (r + i) = true)).card =
      ((Finset.range w).filter (fun i => cop30030 (r - 1 + i) = true)).card ∧
    ((Finset.range w).filter (fun i => cop30030 (r + 2 + i) = true)).card =
      ((Finset.range w).filter (fun i => cop30030 (r + i) = true)).card +
        (if cop30030 (r + w) then 1 else 0) - (if cop30030 r then 1 else 0) := by
  have hrm : (r - 1) % 2 = 0 := by omega
  have hrmw : (r - 1 + w) % 2 = 0 := by omega
  have h1 : ((Finset.range w).filter (fun i => cop30030 (r - 1 + 1 + i) = true)).card =
      ((Finset.range w).filter (fun i => cop30030 (r - 1 + i) = true)).card := by
    have hs := checkSlidingChunk_sound cop30030 w (w + 1) 1 (r - 1)
      ((Finset.range w).filter (fun i => cop30030 (r - 1 + i) = true)).card rfl
      (by
        unfold checkSlidingChunk
        have hle : ((Finset.range w).filter (fun i => cop30030 (r - 1 + i) = true)).card ≤ w + 1 :=
          le_trans (Finset.card_filter_le _ _) (by simp)
        rw [ite_eq_left (fastLe_iff.mpr hle)]; rfl)
    unfold checkSlidingChunk at hs
    have hle : ((Finset.range w).filter (fun i => cop30030 (r - 1 + i) = true)).card ≤ w + 1 :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    rw [ite_eq_left (fastLe_iff.mpr hle)] at hs
    have heq := hs.1
    simp only [checkSlidingChunk, cop30030_even hrm, cop30030_even hrmw, Bool.false_eq_true, ↓reduceIte] at heq
    simpa [Nat.add_zero, Nat.sub_zero] using heq.symm
  rw [show r - 1 + 1 = r by omega] at h1
  have hr1e : (r + 1) % 2 = 0 := by omega
  have hr1we : (r + 1 + w) % 2 = 0 := by omega
  have h2a : ((Finset.range w).filter (fun i => cop30030 (r + 1 + i) = true)).card =
      ((Finset.range w).filter (fun i => cop30030 (r + i) = true)).card +
        (if cop30030 (r + w) then 1 else 0) - (if cop30030 r then 1 else 0) := by
    have hs := checkSlidingChunk_sound cop30030 w (w + 1) 1 r
      ((Finset.range w).filter (fun i => cop30030 (r + i) = true)).card rfl
      (by
        unfold checkSlidingChunk
        have hle : ((Finset.range w).filter (fun i => cop30030 (r + i) = true)).card ≤ w + 1 :=
          le_trans (Finset.card_filter_le _ _) (by simp)
        rw [ite_eq_left (fastLe_iff.mpr hle)]; rfl)
    unfold checkSlidingChunk at hs
    have hle : ((Finset.range w).filter (fun i => cop30030 (r + i) = true)).card ≤ w + 1 :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    rw [ite_eq_left (fastLe_iff.mpr hle)] at hs
    simpa [checkSlidingChunk] using hs.1.symm
  have h2b : ((Finset.range w).filter (fun i => cop30030 (r + 2 + i) = true)).card =
      ((Finset.range w).filter (fun i => cop30030 (r + 1 + i) = true)).card := by
    have hs := checkSlidingChunk_sound cop30030 w (w + 1) 1 (r + 1)
      ((Finset.range w).filter (fun i => cop30030 (r + 1 + i) = true)).card rfl
      (by
        unfold checkSlidingChunk
        have hle : ((Finset.range w).filter (fun i => cop30030 (r + 1 + i) = true)).card ≤ w + 1 :=
          le_trans (Finset.card_filter_le _ _) (by simp)
        rw [ite_eq_left (fastLe_iff.mpr hle)]; rfl)
    unfold checkSlidingChunk at hs
    have hle : ((Finset.range w).filter (fun i => cop30030 (r + 1 + i) = true)).card ≤ w + 1 :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    rw [ite_eq_left (fastLe_iff.mpr hle)] at hs
    have heq := hs.1
    simp only [checkSlidingChunk, cop30030_even hr1e, cop30030_even hr1we, Bool.false_eq_true, ↓reduceIte] at heq
    simpa [show r + 1 + 1 = r + 2 by omega, Nat.add_zero, Nat.sub_zero] using heq.symm
  exact ⟨h1, by rw [h2b, h2a]⟩

theorem checkSlideEven30030_sound {w B : ℕ} (hwe : w % 2 = 0) :
    ∀ (steps r cur : ℕ), r % 2 = 1 →
      cur = ((Finset.range w).filter (fun i => cop30030 (r + i) = true)).card →
      (checkSlideEven30030 w B r steps cur).1 = true →
      (checkSlideEven30030 w B r steps cur).2 =
        ((Finset.range w).filter (fun i => cop30030 (r + 2 * steps + i) = true)).card ∧
      ∀ t < 2 * steps,
        ((Finset.range w).filter (fun i => cop30030 (r - 1 + t + i) = true)).card ≤ B
  | 0, r, cur, _, hcur, _ => by simp [checkSlideEven30030, hcur]
  | steps + 1, r, cur, hro, hcur, hchk => by
    unfold checkSlideEven30030 at hchk ⊢
    by_cases hle : fastLe cur B = true
    · rw [ite_eq_left hle] at hchk ⊢
      have hcur_le : cur ≤ B := fastLe_iff.mp hle
      have hstep := windowCard_step_even30030 hro hwe
      have hcur' : cur + (if cop30030 (r + w) then 1 else 0) - (if cop30030 r then 1 else 0) =
          ((Finset.range w).filter (fun i => cop30030 (r + 2 + i) = true)).card := by
        rw [hcur, ← hstep.2]
      have ih := checkSlideEven30030_sound hwe steps (r + 2) _ (by omega) hcur' hchk
      refine ⟨?_, fun t ht => ?_⟩
      · simpa [show r + 2 + 2 * steps = r + 2 * (steps + 1) by omega] using ih.1
      · by_cases ht0 : t = 0
        · subst ht0; simpa [hcur, hstep.1] using hcur_le
        · by_cases ht1 : t = 1
          · subst ht1; simpa [show r - 1 + 1 = r by omega, hcur] using hcur_le
          · have h1 := ih.2 (t - 2) (by omega)
            have heq : r + 2 - 1 + (t - 2) = r - 1 + t := by omega
            rwa [heq] at h1
    · rw [ite_eq_right hle] at hchk; simp at hchk

theorem dmaxMod_succ_le (mod k : ℕ) (hk : 2 ≤ k) :
    dmaxMod mod (k + 1) ≤ dmaxMod mod k + 1 := by
  unfold dmaxMod
  refine Finset.sup_le (fun r hr => ?_)
  have h1 : (Finset.range (k + 1 - 2)).filter (fun i => Nat.Coprime (r + i) mod) ⊆
      insert (k - 2) ((Finset.range (k - 2)).filter (fun i => Nat.Coprime (r + i) mod)) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hir, hc⟩
    rw [Finset.mem_range] at hir
    by_cases heq : i = k - 2
    · exact Finset.mem_insert.mpr (Or.inl heq)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩))
  have hcard : ((Finset.range (k + 1 - 2)).filter (fun i => Nat.Coprime (r + i) mod)).card ≤
      ((Finset.range (k - 2)).filter (fun i => Nat.Coprime (r + i) mod)).card + 1 :=
    le_trans (Finset.card_le_card h1) (Finset.card_insert_le _ _)
  have hsup := Finset.le_sup (f := fun r => ((Finset.range (k - 2)).filter (fun i => Nat.Coprime (r + i) mod)).card) hr
  omega

end ConsecutiveComposites
