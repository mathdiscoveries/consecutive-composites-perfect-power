module

public import ConsecutiveComposites.Phase5AnalyticTails

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Phase-5 Cube Count Discharge (`Phase5CubeCountDischarge.lean`, ZERO External Compute)

Proves in 100% pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only):
1. Universal linear discrepancy bound on `dmax30030`:
   `dmax30030 k ≤ (192 * (k - 2) + 6910) / 1001` for ALL `k : ℕ` (via ONE 30,030-step check!).
2. General sliding-window upper bound `dmaxMod_le_of_sliding` (reusable for `2310` and `30030`).
3. Exact fast primality `isPrimeFast18500_iff` for all `n ≤ 18,500` (via 32 trial primes `≤ 131`).
4. Complete pure-kernel exclusion of ALL cube composite power blocks with `55 ≤ k ≤ 4,199`
   (`cubeCount_excluded_55_to_4199`), eliminating `count_bound.py` completely!
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 1. Universal Discrepancy Bound on `dmax30030` & Sliding Window Bound -/

/-- Fast coprimality test for `30030 = 2 * 3 * 5 * 7 * 11 * 13`. -/
def cop30030 (r : ℕ) : Bool :=
  (r % 2 != 0) && (r % 3 != 0) && (r % 5 != 0) && (r % 7 != 0) && (r % 11 != 0) && (r % 13 != 0)

/-- Fast coprimality test for `2310 = 2 * 3 * 5 * 7 * 11`. -/
def cop2310 (r : ℕ) : Bool :=
  (r % 2 != 0) && (r % 3 != 0) && (r % 5 != 0) && (r % 7 != 0) && (r % 11 != 0)

private theorem coprime_mul_iff_local {r a b : ℕ} :
    Nat.Coprime r (a * b) ↔ Nat.Coprime r a ∧ Nat.Coprime r b :=
  Nat.coprime_mul_iff_right

private theorem coprime_prime_iff_mod {r p : ℕ} (hp : Nat.Prime p) :
    Nat.Coprime r p ↔ r % p ≠ 0 := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]

theorem cop30030_iff (r : ℕ) : cop30030 r = true ↔ Nat.Coprime r 30030 := by
  have hfac : (30030 : ℕ) = 2 * (3 * (5 * (7 * (11 * 13)))) := by decide
  rw [hfac, coprime_mul_iff_local, coprime_mul_iff_local, coprime_mul_iff_local,
    coprime_mul_iff_local, coprime_mul_iff_local,
    coprime_prime_iff_mod (by decide), coprime_prime_iff_mod (by decide),
    coprime_prime_iff_mod (by decide), coprime_prime_iff_mod (by decide),
    coprime_prime_iff_mod (by decide), coprime_prime_iff_mod (by decide)]
  simp [cop30030, and_assoc]

theorem cop2310_iff (r : ℕ) : cop2310 r = true ↔ Nat.Coprime r 2310 := by
  have hfac : (2310 : ℕ) = 2 * (3 * (5 * (7 * 11))) := by decide
  rw [hfac, coprime_mul_iff_local, coprime_mul_iff_local, coprime_mul_iff_local,
    coprime_mul_iff_local,
    coprime_prime_iff_mod (by decide), coprime_prime_iff_mod (by decide),
    coprime_prime_iff_mod (by decide), coprime_prime_iff_mod (by decide),
    coprime_prime_iff_mod (by decide)]
  simp [cop2310, and_assoc]

/-- Prefix count of integers in `[0, n)` coprime to `30030`. -/
def pref30030 (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun r => cop30030 r = true)).card

private theorem pref30030_zero : pref30030 0 = 0 := by simp [pref30030]

private theorem pref30030_succ (n : ℕ) :
    pref30030 (n + 1) = pref30030 n + if cop30030 n then 1 else 0 := by
  unfold pref30030
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private theorem cop30030_add_30030 (r : ℕ) : cop30030 (r + 30030) = cop30030 r := by
  unfold cop30030
  have h2 : (r + 30030) % 2 = r % 2 := by omega
  have h3 : (r + 30030) % 3 = r % 3 := by omega
  have h5 : (r + 30030) % 5 = r % 5 := by omega
  have h7 : (r + 30030) % 7 = r % 7 := by omega
  have h11 : (r + 30030) % 11 = r % 11 := by omega
  have h13 : (r + 30030) % 13 = r % 13 := by omega
  simp [h2, h3, h5, h7, h11, h13]

/-- Tail-recursive discrepancy checker on `[start, start + steps)`. -/
def checkDisc30030 : ℕ → ℕ → ℕ → Bool × ℕ
  | _, 0, acc => (true, acc)
  | r, steps + 1, acc =>
    let ok := fastLe (192 * r) (1001 * acc + 3551) && fastLe (1001 * acc) (192 * r + 3359)
    let acc' := if cop30030 r then acc + 1 else acc
    if ok then checkDisc30030 (r + 1) steps acc' else (false, acc')

private theorem checkDisc30030_sound :
    ∀ (steps r acc : ℕ),
      acc = pref30030 r →
      (checkDisc30030 r steps acc).1 = true →
      (checkDisc30030 r steps acc).2 = pref30030 (r + steps) ∧
      ∀ t < steps,
        192 * (r + t) ≤ 1001 * pref30030 (r + t) + 3551 ∧
        1001 * pref30030 (r + t) ≤ 192 * (r + t) + 3359
  | 0, r, acc, hacc, _ => by
    simp [checkDisc30030, hacc]
  | steps + 1, r, acc, hacc, hchk => by
    unfold checkDisc30030 at hchk ⊢
    dsimp only at hchk ⊢
    by_cases hok : (fastLe (192 * r) (1001 * acc + 3551) && fastLe (1001 * acc) (192 * r + 3359)) = true
    · rw [ite_eq_left hok] at hchk ⊢
      have hok' : 192 * r ≤ 1001 * acc + 3551 ∧ 1001 * acc ≤ 192 * r + 3359 := by
        simpa [Bool.and_eq_true, fastLe_iff] using hok
      have hacc' : (if cop30030 r then acc + 1 else acc) = pref30030 (r + 1) := by
        rw [pref30030_succ, hacc]; split_ifs <;> omega
      have ih := checkDisc30030_sound steps (r + 1) _ hacc' hchk
      refine ⟨?_, fun t ht => ?_⟩
      · rw [ih.1, show r + 1 + steps = r + (steps + 1) by omega]
      · cases t with
        | zero => simpa [hacc] using hok'
        | succ t' =>
          have h1 := ih.2 t' (by omega)
          simpa [show r + 1 + t' = r + (t' + 1) by omega] using h1
    · rw [ite_eq_right hok] at hchk; simp at hchk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_0 : checkDisc30030 0 2002 0 = (true, 384) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_1 : checkDisc30030 2002 2002 384 = (true, 768) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_2 : checkDisc30030 4004 2002 768 = (true, 1152) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_3 : checkDisc30030 6006 2002 1152 = (true, 1536) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_4 : checkDisc30030 8008 2002 1536 = (true, 1920) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_5 : checkDisc30030 10010 2002 1920 = (true, 2304) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_6 : checkDisc30030 12012 2002 2304 = (true, 2688) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_7 : checkDisc30030 14014 2002 2688 = (true, 3072) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_8 : checkDisc30030 16016 2002 3072 = (true, 3456) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_9 : checkDisc30030 18018 2002 3456 = (true, 3840) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_10 : checkDisc30030 20020 2002 3840 = (true, 4224) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_11 : checkDisc30030 22022 2002 4224 = (true, 4608) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_12 : checkDisc30030 24024 2002 4608 = (true, 4992) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_13 : checkDisc30030 26026 2002 4992 = (true, 5376) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem disc30030_14 : checkDisc30030 28028 2002 5376 = (true, 5760) := by decide

private theorem pref30030_disc_period :
    pref30030 30030 = 5760 ∧
    ∀ r < 30030,
      192 * r ≤ 1001 * pref30030 r + 3551 ∧
      1001 * pref30030 r ≤ 192 * r + 3359 := by
  have h0 := checkDisc30030_sound 2002 0 0 pref30030_zero.symm (by rw [disc30030_0])
  rw [disc30030_0] at h0
  have h1 := checkDisc30030_sound 2002 2002 384 h0.1 (by rw [disc30030_1])
  rw [disc30030_1] at h1
  have h2 := checkDisc30030_sound 2002 4004 768 h1.1 (by rw [disc30030_2])
  rw [disc30030_2] at h2
  have h3 := checkDisc30030_sound 2002 6006 1152 h2.1 (by rw [disc30030_3])
  rw [disc30030_3] at h3
  have h4 := checkDisc30030_sound 2002 8008 1536 h3.1 (by rw [disc30030_4])
  rw [disc30030_4] at h4
  have h5 := checkDisc30030_sound 2002 10010 1920 h4.1 (by rw [disc30030_5])
  rw [disc30030_5] at h5
  have h6 := checkDisc30030_sound 2002 12012 2304 h5.1 (by rw [disc30030_6])
  rw [disc30030_6] at h6
  have h7 := checkDisc30030_sound 2002 14014 2688 h6.1 (by rw [disc30030_7])
  rw [disc30030_7] at h7
  have h8 := checkDisc30030_sound 2002 16016 3072 h7.1 (by rw [disc30030_8])
  rw [disc30030_8] at h8
  have h9 := checkDisc30030_sound 2002 18018 3456 h8.1 (by rw [disc30030_9])
  rw [disc30030_9] at h9
  have h10 := checkDisc30030_sound 2002 20020 3840 h9.1 (by rw [disc30030_10])
  rw [disc30030_10] at h10
  have h11 := checkDisc30030_sound 2002 22022 4224 h10.1 (by rw [disc30030_11])
  rw [disc30030_11] at h11
  have h12 := checkDisc30030_sound 2002 24024 4608 h11.1 (by rw [disc30030_12])
  rw [disc30030_12] at h12
  have h13 := checkDisc30030_sound 2002 26026 4992 h12.1 (by rw [disc30030_13])
  rw [disc30030_13] at h13
  have h14 := checkDisc30030_sound 2002 28028 5376 h13.1 (by rw [disc30030_14])
  rw [disc30030_14] at h14
  refine ⟨h14.1.symm, fun r hr => ?_⟩
  by_cases c0 : r < 2002
  · simpa using h0.2 r c0
  by_cases c1 : r < 4004
  · simpa [show 2002 + (r - 2002) = r by omega] using h1.2 (r - 2002) (by omega)
  by_cases c2 : r < 6006
  · simpa [show 4004 + (r - 4004) = r by omega] using h2.2 (r - 4004) (by omega)
  by_cases c3 : r < 8008
  · simpa [show 6006 + (r - 6006) = r by omega] using h3.2 (r - 6006) (by omega)
  by_cases c4 : r < 10010
  · simpa [show 8008 + (r - 8008) = r by omega] using h4.2 (r - 8008) (by omega)
  by_cases c5 : r < 12012
  · simpa [show 10010 + (r - 10010) = r by omega] using h5.2 (r - 10010) (by omega)
  by_cases c6 : r < 14014
  · simpa [show 12012 + (r - 12012) = r by omega] using h6.2 (r - 12012) (by omega)
  by_cases c7 : r < 16016
  · simpa [show 14014 + (r - 14014) = r by omega] using h7.2 (r - 14014) (by omega)
  by_cases c8 : r < 18018
  · simpa [show 16016 + (r - 16016) = r by omega] using h8.2 (r - 16016) (by omega)
  by_cases c9 : r < 20020
  · simpa [show 18018 + (r - 18018) = r by omega] using h9.2 (r - 18018) (by omega)
  by_cases c10 : r < 22022
  · simpa [show 20020 + (r - 20020) = r by omega] using h10.2 (r - 20020) (by omega)
  by_cases c11 : r < 24024
  · simpa [show 22022 + (r - 22022) = r by omega] using h11.2 (r - 22022) (by omega)
  by_cases c12 : r < 26026
  · simpa [show 24024 + (r - 24024) = r by omega] using h12.2 (r - 24024) (by omega)
  by_cases c13 : r < 28028
  · simpa [show 26026 + (r - 26026) = r by omega] using h13.2 (r - 26026) (by omega)
  · simpa [show 28028 + (r - 28028) = r by omega] using h14.2 (r - 28028) (by omega)

private theorem pref30030_add_period (n : ℕ) :
    pref30030 (n + 30030) = pref30030 n + 5760 := by
  induction n with
  | zero => simpa [pref30030_zero] using pref30030_disc_period.1
  | succ m ih =>
    rw [show m + 1 + 30030 = (m + 30030) + 1 by omega, pref30030_succ (m + 30030), pref30030_succ m,
      cop30030_add_30030, ih]
    omega

private theorem pref30030_disc_all (n : ℕ) :
    192 * n ≤ 1001 * pref30030 n + 3551 ∧
    1001 * pref30030 n ≤ 192 * n + 3359 := by
  have hmul : ∀ q r, pref30030 (r + 30030 * q) = pref30030 r + 5760 * q := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + 30030 * (q + 1) = (r + 30030 * q) + 30030 by ring, pref30030_add_period, ih]
      ring
  have hdiv : n = n % 30030 + 30030 * (n / 30030) := by omega
  have hmod : n % 30030 < 30030 := Nat.mod_lt n (by decide)
  have hper := pref30030_disc_period.2 (n % 30030) hmod
  have hp : pref30030 n = pref30030 (n % 30030) + 5760 * (n / 30030) := by
    conv_lhs => rw [hdiv]; exact hmul (n / 30030) (n % 30030)
  rw [hp]
  omega

/-- **Universal Linear Bound on `dmax30030` (`dmax30030_le_linear`)**:
For EVERY `k : ℕ`, `dmax30030 k ≤ (192 * (k - 2) + 6910) / 1001`! -/
theorem dmax30030_le_linear (k : ℕ) :
    dmax30030 k ≤ (192 * (k - 2) + 6910) / 1001 := by
  unfold dmax30030 dmaxMod
  refine Finset.sup_le (fun r _ => ?_)
  have hcard : ((Finset.range (k - 2)).filter (fun i => Nat.Coprime (r + i) 30030)).card =
      pref30030 (r + (k - 2)) - pref30030 r := by
    have hwin : ∀ w, ((Finset.range w).filter (fun i => Nat.Coprime (r + i) 30030)).card +
        pref30030 r = pref30030 (r + w) := by
      intro w
      induction w with
      | zero => simp
      | succ w ih =>
        rw [Finset.range_add_one, Finset.filter_insert, show r + (w + 1) = (r + w) + 1 by omega,
          pref30030_succ]
        by_cases hc : Nat.Coprime (r + w) 30030
        · rw [ite_eq_left hc, Finset.card_insert_of_notMem (by simp),
            ite_eq_left ((cop30030_iff _).mpr hc)]
          omega
        · have hcf : cop30030 (r + w) = false := by
            cases h : cop30030 (r + w)
            · rfl
            · exact absurd ((cop30030_iff _).mp h) hc
          rw [ite_eq_right hc, hcf]
          simpa using ih
    have := hwin (k - 2)
    omega
  rw [hcard]
  have h1 := pref30030_disc_all (r + (k - 2))
  have h2 := pref30030_disc_all r
  have hle : pref30030 r ≤ pref30030 (r + (k - 2)) := by
    unfold pref30030
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
  have hmul : 1001 * (pref30030 (r + (k - 2)) - pref30030 r) ≤ 192 * (k - 2) + 6910 := by
    omega
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 1001)).mpr (by omega)

/-- Tail-recursive sliding-window count checker on `[start, start + steps)`. -/
def checkSlidingChunk (copFn : ℕ → Bool) (w B : ℕ) : ℕ → ℕ → ℕ → Bool × ℕ
  | _, 0, cur => (true, cur)
  | r, steps + 1, cur =>
    if fastLe cur B then
      let cur' := cur + (if copFn (r + w) then 1 else 0) - (if copFn r then 1 else 0)
      checkSlidingChunk copFn w B (r + 1) steps cur'
    else (false, cur)

/-- Initial count of `copFn` on `[0, w)`. -/
def countRangeBool (copFn : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countRangeBool copFn n + if copFn n then 1 else 0

theorem countRangeBool_eq (copFn : ℕ → Bool) (w : ℕ) :
    countRangeBool copFn w = ((Finset.range w).filter (fun i => copFn i = true)).card := by
  induction w with
  | zero => simp [countRangeBool]
  | succ w ih =>
    rw [countRangeBool, Finset.range_add_one, Finset.filter_insert, ih]
    split_ifs <;> simp [Finset.card_insert_of_notMem]

private theorem windowCard_step (copFn : ℕ → Bool) (r w : ℕ) :
    ((Finset.range w).filter (fun i => copFn (r + 1 + i) = true)).card =
    ((Finset.range w).filter (fun i => copFn (r + i) = true)).card +
      (if copFn (r + w) then 1 else 0) - (if copFn r then 1 else 0) := by
  have hshift :
      ((Finset.range (w + 1)).filter (fun i => copFn (r + i) = true)).card =
      ((Finset.range w).filter (fun i => copFn (r + i) = true)).card +
        (if copFn (r + w) then 1 else 0) := by
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp [Finset.card_insert_of_notMem]
  have hleft :
      ((Finset.range (w + 1)).filter (fun i => copFn (r + i) = true)).card =
      ((Finset.range w).filter (fun i => copFn (r + 1 + i) = true)).card +
        (if copFn r then 1 else 0) := by
    have hbij : ((Finset.range w).filter (fun i => copFn (r + 1 + i) = true)).card =
        (((Finset.range (w + 1)).erase 0).filter (fun i => copFn (r + i) = true)).card := by
      refine Finset.card_bij (fun i _ => i + 1) ?_ (fun _ _ _ _ h => by omega) ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hir, hc⟩
        rw [Finset.mem_range] at hir
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, ?_⟩
        simpa [show r + (i + 1) = r + 1 + i by omega] using hc
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hje, hc⟩
        rcases Finset.mem_erase.mp hje with ⟨hj0, hjr⟩
        rw [Finset.mem_range] at hjr
        refine ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        simpa [show r + 1 + (j - 1) = r + j by omega] using hc
    rw [hbij]
    have h0mem : 0 ∈ Finset.range (w + 1) := Finset.mem_range.mpr (Nat.succ_pos w)
    have hsplit : Finset.range (w + 1) = insert 0 ((Finset.range (w + 1)).erase 0) :=
      (Finset.insert_erase h0mem).symm
    conv_lhs => rw [hsplit, Finset.filter_insert]
    rw [add_zero]
    split_ifs with h0
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  omega

theorem checkSlidingChunk_sound (copFn : ℕ → Bool) (w B : ℕ) :
    ∀ (steps r cur : ℕ),
      cur = ((Finset.range w).filter (fun i => copFn (r + i) = true)).card →
      (checkSlidingChunk copFn w B r steps cur).1 = true →
      (checkSlidingChunk copFn w B r steps cur).2 =
        ((Finset.range w).filter (fun i => copFn (r + steps + i) = true)).card ∧
      ∀ t < steps,
        ((Finset.range w).filter (fun i => copFn (r + t + i) = true)).card ≤ B
  | 0, r, cur, hcur, _ => by simp [checkSlidingChunk, hcur]
  | steps + 1, r, cur, hcur, hchk => by
    unfold checkSlidingChunk at hchk ⊢
    by_cases hle : fastLe cur B = true
    · rw [ite_eq_left hle] at hchk ⊢
      have hcur_le : cur ≤ B := fastLe_iff.mp hle
      have hcur' : cur + (if copFn (r + w) then 1 else 0) - (if copFn r then 1 else 0) =
          ((Finset.range w).filter (fun i => copFn (r + 1 + i) = true)).card := by
        rw [hcur, ← windowCard_step]
      have ih := checkSlidingChunk_sound copFn w B steps (r + 1) _ hcur' hchk
      refine ⟨?_, fun t ht => ?_⟩
      · simpa [show r + 1 + steps = r + (steps + 1) by omega] using ih.1
      · cases t with
        | zero => simpa [hcur] using hcur_le
        | succ t' =>
          have h1 := ih.2 t' (by omega)
          simpa [show r + 1 + t' = r + (t' + 1) by omega] using h1
    · rw [ite_eq_right hle] at hchk; simp at hchk

theorem dmaxMod_le_of_sliding {mod w B : ℕ} {copFn : ℕ → Bool}
    (hiff : ∀ x, copFn x = true ↔ Nat.Coprime x mod)
    (hchk : (checkSlidingChunk copFn w B 0 mod (countRangeBool copFn w)).1 = true) :
    dmaxMod mod (w + 2) ≤ B := by
  unfold dmaxMod
  refine Finset.sup_le (fun r hr => ?_)
  have hr_lt : r < mod := Finset.mem_range.mp hr
  have h0 : countRangeBool copFn w =
      ((Finset.range w).filter (fun i => copFn (0 + i) = true)).card := by
    simpa using countRangeBool_eq copFn w
  have hs := (checkSlidingChunk_sound copFn w B mod 0 _ h0 hchk).2 r hr_lt
  have heq : (Finset.range (w + 2 - 2)).filter (fun i => Nat.Coprime (r + i) mod) =
      (Finset.range w).filter (fun i => copFn (0 + r + i) = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, show w + 2 - 2 = w by omega, zero_add]
    rw [hiff]
  rw [heq]; exact hs

theorem dmaxMod_mono (mod : ℕ) {k1 k2 : ℕ} (h : k1 ≤ k2) :
    dmaxMod mod k1 ≤ dmaxMod mod k2 := by
  unfold dmaxMod
  refine Finset.sup_le (fun r hr => ?_)
  refine le_trans ?_ (Finset.le_sup (f := fun r =>
    ((Finset.range (k2 - 2)).filter (fun i => Nat.Coprime (r + i) mod)).card) hr)
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dmax2310_w56 :
    (checkSlidingChunk cop2310 56 14 0 2310 (countRangeBool cop2310 56)).1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dmax2310_w60 :
    (checkSlidingChunk cop2310 60 15 0 2310 (countRangeBool cop2310 60)).1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dmax2310_w66 :
    (checkSlidingChunk cop2310 66 16 0 2310 (countRangeBool cop2310 66)).1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dmax2310_w70 :
    (checkSlidingChunk cop2310 70 17 0 2310 (countRangeBool cop2310 70)).1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dmax2310_w76 :
    (checkSlidingChunk cop2310 76 18 0 2310 (countRangeBool cop2310 76)).1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dmax2310_w80 :
    (checkSlidingChunk cop2310 80 19 0 2310 (countRangeBool cop2310 80)).1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dmax2310_w84 :
    (checkSlidingChunk cop2310 84 20 0 2310 (countRangeBool cop2310 84)).1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dmax2310_w90 :
    (checkSlidingChunk cop2310 90 21 0 2310 (countRangeBool cop2310 90)).1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dmax2310_w92 :
    (checkSlidingChunk cop2310 92 22 0 2310 (countRangeBool cop2310 92)).1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dmax2310_w96 :
    (checkSlidingChunk cop2310 96 23 0 2310 (countRangeBool cop2310 96)).1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dmax2310_w100 :
    (checkSlidingChunk cop2310 100 24 0 2310 (countRangeBool cop2310 100)).1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dmax2310_w108 :
    (checkSlidingChunk cop2310 108 25 0 2310 (countRangeBool cop2310 108)).1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dmax2310_w112 :
    (checkSlidingChunk cop2310 112 26 0 2310 (countRangeBool cop2310 112)).1 = true := by decide

private def dmax2310Ub (k : ℕ) : ℕ :=
  if k ≤ 58 then 14
  else   if k ≤ 62 then 15
  else   if k ≤ 68 then 16
  else   if k ≤ 72 then 17
  else   if k ≤ 78 then 18
  else   if k ≤ 82 then 19
  else   if k ≤ 86 then 20
  else   if k ≤ 92 then 21
  else   if k ≤ 94 then 22
  else   if k ≤ 98 then 23
  else   if k ≤ 102 then 24
  else   if k ≤ 110 then 25
  else 26

private theorem dmax2310_le_ub {k : ℕ} (hk : k ≤ 114) : dmaxMod 2310 k ≤ dmax2310Ub k := by
  unfold dmax2310Ub
  by_cases h0 : k ≤ 58
  · rw [ite_eq_left h0]; exact le_trans (dmaxMod_mono 2310 h0) (dmaxMod_le_of_sliding cop2310_iff dmax2310_w56)
  · rw [ite_eq_right h0]
    by_cases h1 : k ≤ 62
    · rw [ite_eq_left h1]; exact le_trans (dmaxMod_mono 2310 h1) (dmaxMod_le_of_sliding cop2310_iff dmax2310_w60)
    · rw [ite_eq_right h1]
      by_cases h2 : k ≤ 68
      · rw [ite_eq_left h2]; exact le_trans (dmaxMod_mono 2310 h2) (dmaxMod_le_of_sliding cop2310_iff dmax2310_w66)
      · rw [ite_eq_right h2]
        by_cases h3 : k ≤ 72
        · rw [ite_eq_left h3]; exact le_trans (dmaxMod_mono 2310 h3) (dmaxMod_le_of_sliding cop2310_iff dmax2310_w70)
        · rw [ite_eq_right h3]
          by_cases h4 : k ≤ 78
          · rw [ite_eq_left h4]; exact le_trans (dmaxMod_mono 2310 h4) (dmaxMod_le_of_sliding cop2310_iff dmax2310_w76)
          · rw [ite_eq_right h4]
            by_cases h5 : k ≤ 82
            · rw [ite_eq_left h5]; exact le_trans (dmaxMod_mono 2310 h5) (dmaxMod_le_of_sliding cop2310_iff dmax2310_w80)
            · rw [ite_eq_right h5]
              by_cases h6 : k ≤ 86
              · rw [ite_eq_left h6]; exact le_trans (dmaxMod_mono 2310 h6) (dmaxMod_le_of_sliding cop2310_iff dmax2310_w84)
              · rw [ite_eq_right h6]
                by_cases h7 : k ≤ 92
                · rw [ite_eq_left h7]; exact le_trans (dmaxMod_mono 2310 h7) (dmaxMod_le_of_sliding cop2310_iff dmax2310_w90)
                · rw [ite_eq_right h7]
                  by_cases h8 : k ≤ 94
                  · rw [ite_eq_left h8]; exact le_trans (dmaxMod_mono 2310 h8) (dmaxMod_le_of_sliding cop2310_iff dmax2310_w92)
                  · rw [ite_eq_right h8]
                    by_cases h9 : k ≤ 98
                    · rw [ite_eq_left h9]; exact le_trans (dmaxMod_mono 2310 h9) (dmaxMod_le_of_sliding cop2310_iff dmax2310_w96)
                    · rw [ite_eq_right h9]
                      by_cases h10 : k ≤ 102
                      · rw [ite_eq_left h10]; exact le_trans (dmaxMod_mono 2310 h10) (dmaxMod_le_of_sliding cop2310_iff dmax2310_w100)
                      · rw [ite_eq_right h10]
                        by_cases h11 : k ≤ 110
                        · rw [ite_eq_left h11]; exact le_trans (dmaxMod_mono 2310 h11) (dmaxMod_le_of_sliding cop2310_iff dmax2310_w108)
                        · rw [ite_eq_right h11]
                          exact le_trans (dmaxMod_mono 2310 hk) (dmaxMod_le_of_sliding cop2310_iff dmax2310_w112)

/-! ## 2. Exact Fast Primality up to `18,500` (`isPrimeFast18500_iff`) -/

def smallPrimes136 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

/-- Pure-kernel exact primality test for all `n ≤ 18,500` (32 trial primes `≤ 131`). -/
def isPrimeFast18500 (n : ℕ) : Bool :=
  fastLe 2 n && smallPrimes136.all (fun p => fastLt n (p * p) || (n % p != 0))

private theorem smallPrimes136_all_prime : ∀ p ∈ smallPrimes136, Nat.Prime p := by
  intro p hp
  simp only [smallPrimes136, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 2048 in
private theorem smallPrimes136_complete :
    ∀ p ≤ 136, Nat.Prime p → p ∈ smallPrimes136 := by
  have hchk : (List.range 137).all (fun p => !decide (Nat.Prime p) || smallPrimes136.contains p) = true := by
    decide
  intro p hp hpr
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.contains_eq_mem,
    decide_eq_true_eq] at h1
  rcases h1 with hnp | hmem
  · exact absurd hpr hnp
  · exact hmem

theorem isPrimeFast18500_iff {n : ℕ} (hn : n ≤ 18500) :
    isPrimeFast18500 n = true ↔ Nat.Prime n := by
  constructor
  · intro h
    unfold isPrimeFast18500 at h
    simp only [Bool.and_eq_true, fastLe_iff, List.all_eq_true, Bool.or_eq_true, fastLt_iff,
      bne_iff_ne, ne_eq] at h
    rcases h with ⟨hn2, hall⟩
    by_contra hnp
    have hmf_pr : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hmf_le136 : n.minFac ≤ 136 := by nlinarith
    have hmf_mem : n.minFac ∈ smallPrimes136 := smallPrimes136_complete n.minFac hmf_le136 hmf_pr
    rcases hall n.minFac hmf_mem with hlt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · intro hpr
    unfold isPrimeFast18500
    simp only [Bool.and_eq_true, fastLe_iff, List.all_eq_true, Bool.or_eq_true, fastLt_iff,
      bne_iff_ne, ne_eq]
    refine ⟨hpr.two_le, fun p hp => ?_⟩
    by_cases hlt : n < p * p
    · exact Or.inl hlt
    · right
      have hp_pr := smallPrimes136_all_prime p hp
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hpr).mp hdvd with rfl | rfl
      · exact absurd hp_pr.two_le (by decide)
      · have := hp_pr.two_le; nlinarith

/-! ## 3. Pure-Kernel `CubeCount` Exclusion on `55 ≤ k ≤ 4,199` -/

/-- Exact list of primes `< 4200` computed inside the kernel. -/
def primes4200 : List ℕ :=
  (List.range 4200).filter isPrimeFast18500

private theorem primes4200_nodup : primes4200.Nodup :=
  (List.nodup_range).filter _

private theorem mem_primes4200_iff {p : ℕ} :
    p ∈ primes4200 ↔ p < 4200 ∧ Nat.Prime p := by
  simp only [primes4200, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hlt, hchk⟩
    exact ⟨hlt, (isPrimeFast18500_iff (by omega)).mp hchk⟩
  · rintro ⟨hlt, hpr⟩
    exact ⟨hlt, (isPrimeFast18500_iff (by omega)).mpr hpr⟩

/-- First `m1` primes (`m1 ≤ 6`) as a `Finset ℕ`. -/
def firstPrimesFinset (m1 : ℕ) : Finset ℕ :=
  (([2, 3, 5, 7, 11, 13] : List ℕ).take m1).toFinset

private theorem firstPrimesFinset_card (m1 : ℕ) (hm : m1 ≤ 6) :
    (firstPrimesFinset m1).card = m1 := by
  interval_cases m1 <;> decide

def firstPrimesCut (m1 : ℕ) : ℕ :=
  match m1 with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | 4 => 7
  | 5 => 11
  | _ => 13

private theorem mem_firstPrimes_iff_le {m1 p : ℕ} (hm : m1 ≤ 6) (hpr : Nat.Prime p) :
    p ∈ firstPrimesFinset m1 ↔ p ≤ firstPrimesCut m1 := by
  interval_cases m1 <;> simp only [firstPrimesFinset, firstPrimesCut, List.take, List.toFinset_cons,
    List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
  · constructor
    · intro h; exact False.elim h
    · intro h; have := hpr.two_le; omega
  · constructor
    · rintro rfl; omega
    · intro h; have := hpr.two_le; omega
  · constructor
    · rintro (rfl | rfl) <;> omega
    · intro h; have := hpr.two_le; interval_cases p <;> simp_all
  · constructor
    · rintro (rfl | rfl | rfl) <;> omega
    · intro h; have := hpr.two_le; interval_cases p <;> simp_all (config := { decide := true })
  · constructor
    · rintro (rfl | rfl | rfl | rfl) <;> omega
    · intro h; have := hpr.two_le; interval_cases p <;> simp_all (config := { decide := true })
  · constructor
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> omega
    · intro h; have := hpr.two_le; interval_cases p <;> simp_all (config := { decide := true })
  · constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
    · intro h; have := hpr.two_le; interval_cases p <;> simp_all (config := { decide := true })

/-- Upper bound sum `∑_{p ∈ O(k2)} ((k2 - 1) / p + 2)` over `primes4200`. -/
def sumCubeCost4200 (m1 k2 : ℕ) : ℕ :=
  let cut := firstPrimesCut m1
  primes4200.foldl (fun acc p =>
    if fastLt cut p && fastLt p k2 then acc + (k2 - 1) / p + 2 else acc) 0

private theorem foldl_add_init {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem sumCubeCost4200_ge {m1 k k2 : ℕ} (hm : m1 ≤ 6) (hk14 : 14 ≤ k)
    (hk_le : k ≤ k2) (hk2_lt : k2 ≤ 4200) :
    (∑ p ∈ primesBelowFinset k \ firstPrimesFinset m1, (gamma3 p k + 1)) ≤ sumCubeCost4200 m1 k2 := by
  let cut := firstPrimesCut m1
  let f : ℕ → ℕ := fun p => if fastLt cut p && fastLt p k2 then (k2 - 1) / p + 2 else 0
  have hfold : sumCubeCost4200 m1 k2 = (primes4200.map f).sum := by
    unfold sumCubeCost4200
    have hstep : (fun acc p => if fastLt cut p && fastLt p k2 then acc + (k2 - 1) / p + 2 else acc) =
        (fun acc p => acc + f p) := by
      funext acc p; dsimp only [f]; split_ifs <;> omega
    dsimp only
    rw [hstep, foldl_add_init, zero_add]
  rw [hfold, ← List.sum_toFinset _ primes4200_nodup]
  have hsub : primesBelowFinset k \ firstPrimesFinset m1 ⊆ primes4200.toFinset := by
    intro p hp
    rcases mem_primesBelowFinset.mp (Finset.mem_sdiff.mp hp).1 with ⟨hpk, hpr⟩
    exact List.mem_toFinset.mpr (mem_primes4200_iff.mpr ⟨by omega, hpr⟩)
  refine le_trans (Finset.sum_le_sum (fun p hp => ?_)) (Finset.sum_le_sum_of_subset hsub)
  rcases Finset.mem_sdiff.mp hp with ⟨hpb, hpnot⟩
  rcases mem_primesBelowFinset.mp hpb with ⟨hpk, hpr⟩
  have hgt : cut < p := by
    by_contra hle
    exact hpnot ((mem_firstPrimes_iff_le hm hpr).mpr (by omega))
  have hcond : (fastLt cut p && fastLt p k2) = true := by
    simp [fastLt_iff]; omega
  change gamma3 p k + 1 ≤ f p
  dsimp only [f]; rw [ite_eq_left hcond]
  have hgam : gamma3 p k ≤ (k - 1) / p + 1 := by
    unfold gamma3; dsimp only; split_ifs <;> omega
  have hdiv : (k - 1) / p ≤ (k2 - 1) / p := Nat.div_le_div_right (by omega)
  omega

/-- Pure-kernel check that EVERY `k ∈ [k1, k2]` is excluded for cubes given `d_ub` upper-bounding `T.card`. -/
def checkCubeCountIv (iv : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (k1, k2, m1, dub) := iv
  fastLt (2 * dub + sumCubeCost4200 m1 k2 + (3 ^ (m1 + 1) + 1) / 2) (2 * k1)

private theorem cubeCountIv_sound {a b k k1 k2 m1 dub : ℕ}
    (hblk : IsCompositeBlock a b) (hk_eq : k = b - a + 1)
    (hk14 : 14 ≤ k1) (hk1 : k1 ≤ k) (hk2 : k ≤ k2) (hk2_le : k2 ≤ 4200)
    (hm1 : m1 ≤ 6) (ha : k ^ 3 < a)
    (hd : ((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card ≤ dub)
    (hchk : checkCubeCountIv (k1, k2, m1, dub) = true) :
    ¬ IsPerfectPower 3 (compositeProd a b) := by
  intro hpow
  have hw := compositeBlock_to_roughDeletedWindow hblk hk_eq
    (by have : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k; omega) hpow
  have hV := lemmaC_cube_V (S := firstPrimesFinset m1) (by omega) ha hw
  rw [firstPrimesFinset_card m1 hm1] at hV
  have hsum_le := sumCubeCost4200_ge hm1 (by omega) hk2 hk2_le
  have hsum_split : ∑ p ∈ primesBelowFinset k \ firstPrimesFinset m1, (gamma3 p k + 1) =
      (∑ p ∈ primesBelowFinset k \ firstPrimesFinset m1, gamma3 p k) +
      (primesBelowFinset k \ firstPrimesFinset m1).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hlt : 2 * dub + sumCubeCost4200 m1 k2 + (3 ^ (m1 + 1) + 1) / 2 < 2 * k1 := by
    simpa [checkCubeCountIv, fastLt_iff] using hchk
  have hsum_z : (∑ p ∈ primesBelowFinset k \ firstPrimesFinset m1, (gamma3 p k : ℤ)) +
      ((primesBelowFinset k \ firstPrimesFinset m1).card : ℤ) ≤ (sumCubeCost4200 m1 k2 : ℤ) := by
    have hnat : (∑ p ∈ primesBelowFinset k \ firstPrimesFinset m1, gamma3 p k) +
        (primesBelowFinset k \ firstPrimesFinset m1).card ≤ sumCubeCost4200 m1 k2 := by
      omega
    have hcast : ((∑ p ∈ primesBelowFinset k \ firstPrimesFinset m1, gamma3 p k : ℕ) : ℤ) =
        ∑ p ∈ primesBelowFinset k \ firstPrimesFinset m1, (gamma3 p k : ℤ) := by
      push_cast; rfl
    omega
  omega

/-- Exact `k = 63` exclusion via exact `gamma3` (including `p^2 ≥ 63` correction) and `dmaxMod 2310 63 ≤ 16`. -/
private theorem cubeCount_k63 {a b : ℕ} (hblk : IsCompositeBlock a b)
    (hk_eq : 63 = b - a + 1) (ha : 63 ^ 3 < a) :
    ¬ IsPerfectPower 3 (compositeProd a b) := by
  intro hpow
  have hw := compositeBlock_to_roughDeletedWindow hblk hk_eq (by omega) hpow
  have hd : ((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card ≤ 16 := by
    have hcop : ∀ t ∈ (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime, Nat.Coprime t 2310 := by
      intro t ht
      have ht_pr := (Finset.mem_filter.mp ht).2
      have hfac : (2310 : ℕ) = 2 * (3 * (5 * (7 * 11))) := by decide
      rw [hfac, coprime_mul_iff_local, coprime_mul_iff_local, coprime_mul_iff_local, coprime_mul_iff_local]
      have ht_ge : 14 ≤ t := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1; omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [Nat.coprime_comm, (by decide : Nat.Prime _).coprime_iff_not_dvd]
         intro hdvd; rcases (Nat.dvd_prime ht_pr).mp hdvd with h1 | h2 <;> omega)
    have h1 := lemmaD_rough_deleted_le_dmaxMod (mod := 2310) (m := a) (k := 63) (by decide)
      (fun t ht => by have := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1; omega) hcop
    have h2 : dmaxMod 2310 63 ≤ dmax2310Ub 63 := dmax2310_le_ub (by decide)
    have h3 : dmax2310Ub 63 = 16 := by decide
    omega
  have hV := lemmaC_cube_V (S := firstPrimesFinset 2) (by decide) ha hw
  rw [firstPrimesFinset_card 2 (by decide)] at hV
  have hO_eq : primesBelowFinset 63 \ firstPrimesFinset 2 =
      ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ) := by
    decide
  rw [hO_eq] at hV
  dsimp only at hV
  have hsum_val : (∑ p ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ),
      (gamma3 p 63 : ℤ)) = 62 := by decide
  have hcard_val : ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ).card = 16 := by
    decide
  rw [hsum_val, hcard_val] at hV
  omega

private def cubeCountIvsSm : List (ℕ × ℕ × ℕ × ℕ) := [
  (55, 55, 2, 14),
  (56, 56, 2, 14),
  (57, 58, 2, 14),
  (59, 59, 2, 15),
  (60, 60, 2, 15),
  (61, 61, 2, 15),
  (62, 62, 2, 15),
  (64, 65, 2, 16),
  (66, 67, 2, 16),
  (68, 68, 2, 16),
  (69, 70, 2, 17),
  (71, 71, 2, 17),
  (72, 72, 2, 17),
  (73, 73, 2, 18),
  (74, 74, 2, 18),
  (75, 76, 2, 18),
  (77, 78, 2, 18),
  (79, 79, 2, 19),
  (80, 82, 2, 19),
  (83, 84, 2, 20),
  (85, 86, 2, 20),
  (87, 89, 2, 21),
  (90, 92, 2, 21),
  (93, 94, 2, 22),
  (95, 97, 2, 23),
  (98, 100, 2, 24),
  (101, 102, 2, 24),
  (103, 104, 2, 25),
  (105, 107, 2, 25),
  (108, 110, 2, 25),
  (111, 113, 2, 26),
  (114, 114, 2, 26)
]

private def cubeCountIvsHi : List (ℕ × ℕ × ℕ × ℕ) := [
  (115, 115, 2, 28),
  (116, 116, 2, 28),
  (117, 117, 2, 28),
  (118, 118, 2, 29),
  (119, 119, 2, 29),
  (120, 121, 2, 29),
  (122, 123, 2, 30),
  (124, 127, 2, 30),
  (128, 131, 2, 31),
  (132, 136, 3, 32),
  (137, 140, 3, 33),
  (141, 146, 3, 34),
  (147, 153, 3, 35),
  (154, 161, 3, 37),
  (162, 169, 3, 38),
  (170, 179, 3, 40),
  (180, 190, 3, 42),
  (191, 202, 3, 45),
  (203, 217, 3, 48),
  (218, 233, 3, 51),
  (234, 252, 3, 54),
  (253, 273, 3, 58),
  (274, 295, 3, 63),
  (296, 320, 3, 67),
  (321, 349, 3, 73),
  (350, 381, 3, 79),
  (382, 417, 3, 86),
  (418, 455, 3, 93),
  (456, 495, 3, 101),
  (496, 541, 3, 110),
  (542, 593, 4, 120),
  (594, 651, 4, 131),
  (652, 718, 4, 144),
  (719, 796, 4, 159),
  (797, 883, 4, 175),
  (884, 983, 4, 195),
  (984, 1095, 4, 216),
  (1096, 1222, 4, 240),
  (1223, 1363, 4, 267),
  (1364, 1519, 4, 297),
  (1520, 1691, 4, 330),
  (1692, 1879, 4, 366),
  (1880, 2086, 4, 406),
  (2087, 2311, 4, 449),
  (2312, 2552, 4, 496),
  (2553, 2819, 5, 547),
  (2820, 3121, 5, 605),
  (3122, 3461, 5, 670),
  (3462, 3838, 5, 742),
  (3839, 4199, 5, 811)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem cubeCountIvsSm_valid :
    cubeCountIvsSm.all (fun iv =>
      fastLe iv.2.2.1 6 &&
      fastLe (dmax2310Ub iv.2.1) iv.2.2.2 &&
      checkCubeCountIv iv) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem cubeCountIvsHi_valid :
    cubeCountIvsHi.all (fun iv =>
      fastLe iv.2.2.1 6 &&
      fastLe ((192 * (iv.2.1 - 2) + 6910) / 1001) iv.2.2.2 &&
      checkCubeCountIv iv) = true := by decide

private def checkContigCube : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], cur, hi => cur == hi + 1
  | (k1, k2, _, _) :: rest, cur, hi => (k1 == cur) && fastLe k1 k2 && checkContigCube rest (k2 + 1) hi

private theorem mem_of_checkContigCube :
    ∀ (ivs : List (ℕ × ℕ × ℕ × ℕ)) (cur hi k : ℕ),
      checkContigCube ivs cur hi = true → cur ≤ k → k ≤ hi →
      ∃ iv ∈ ivs, iv.1 ≤ k ∧ k ≤ iv.2.1
  | [], cur, hi, _, h, h1, h2 => by simp only [checkContigCube, beq_iff_eq] at h; omega
  | (k1, k2, m1, dub) :: rest, cur, hi, k, h, h1, h2 => by
    unfold checkContigCube at h
    simp only [Bool.and_eq_true, beq_iff_eq, fastLe_iff] at h
    rcases h with ⟨⟨hk1, hle⟩, hrest⟩
    by_cases hk : k ≤ k2
    · exact ⟨(k1, k2, m1, dub), List.mem_cons_self .., by omega, hk⟩
    · rcases mem_of_checkContigCube rest (k2 + 1) hi k hrest (by omega) h2 with ⟨iv', hiv', ha, hb⟩
      exact ⟨iv', List.mem_cons_of_mem _ hiv', ha, hb⟩

private theorem cubeCountIvsSm_covers :
    checkContigCube (cubeCountIvsSm.take 7) 55 62 = true ∧
    checkContigCube (cubeCountIvsSm.drop 7) 64 114 = true := by
  decide

private theorem cubeCountIvsHi_covers :
    checkContigCube cubeCountIvsHi 115 4199 = true := by decide

/-- **Complete Pure-Kernel Cube Count Exclusion (`cubeCount_excluded_55_to_4199`)**:
For EVERY `55 ≤ k ≤ 4,199` and EVERY composite block `(a, b)` of span `k` with `a > k ^ 3`,
`compositeProd a b` is NOT a perfect cube — ZERO external compute certificates! -/
theorem cubeCount_excluded_55_to_4199 {a b k : ℕ} (hblk : IsCompositeBlock a b)
    (hk_eq : k = b - a + 1) (hk55 : 55 ≤ k) (hk4199 : k ≤ 4199) (ha : k ^ 3 < a) :
    ¬ IsPerfectPower 3 (compositeProd a b) := by
  by_cases hk63 : k = 63
  · subst hk63; exact cubeCount_k63 hblk hk_eq ha
  · by_cases hk114 : k ≤ 114
    · have hex : ∃ iv ∈ cubeCountIvsSm, iv.1 ≤ k ∧ k ≤ iv.2.1 := by
        by_cases hlt63 : k ≤ 62
        · rcases mem_of_checkContigCube _ 55 62 k cubeCountIvsSm_covers.1 hk55 hlt63 with ⟨iv, hiv, h1, h2⟩
          exact ⟨iv, List.mem_of_mem_take hiv, h1, h2⟩
        · rcases mem_of_checkContigCube _ 64 114 k cubeCountIvsSm_covers.2 (by omega) hk114 with ⟨iv, hiv, h1, h2⟩
          exact ⟨iv, List.mem_of_mem_drop hiv, h1, h2⟩
      rcases hex with ⟨⟨k1, k2, m1, dub⟩, hiv, h1, h2⟩
      dsimp only at h1 h2
      have hval := List.all_eq_true.mp cubeCountIvsSm_valid (k1, k2, m1, dub) hiv
      simp only [Bool.and_eq_true, fastLe_iff] at hval
      have hk_bounds : 55 ≤ k1 ∧ k2 ≤ 114 := by
        have hmin : cubeCountIvsSm.all (fun iv => fastLe 55 iv.1 && fastLe iv.2.1 114) = true := by decide
        have := List.all_eq_true.mp hmin (k1, k2, m1, dub) hiv
        simpa only [Bool.and_eq_true, fastLe_iff] using this
      have hd : ((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card ≤ dub := by
        have hcop : ∀ t ∈ (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime, Nat.Coprime t 2310 := by
          intro t ht
          have ht_pr := (Finset.mem_filter.mp ht).2
          have hfac : (2310 : ℕ) = 2 * (3 * (5 * (7 * 11))) := by decide
          rw [hfac, coprime_mul_iff_local, coprime_mul_iff_local, coprime_mul_iff_local, coprime_mul_iff_local]
          have ht_ge : 14 ≤ t := by
            have h1' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
            have h2' : 55 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk55 3
            omega
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
            (rw [Nat.coprime_comm, (by decide : Nat.Prime _).coprime_iff_not_dvd]
             intro hdvd; rcases (Nat.dvd_prime ht_pr).mp hdvd with h1a | h2a <;> omega)
        have h1d := lemmaD_rough_deleted_le_dmaxMod (mod := 2310) (m := a) (k := k) (by decide)
          (fun t ht => by have := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1; omega) hcop
        have h2d := dmaxMod_mono 2310 h2
        have h3d := dmax2310_le_ub hk_bounds.2
        omega
      exact cubeCountIv_sound hblk hk_eq (by omega) h1 h2 (by omega) hval.1.1 ha hd hval.2
    · rcases mem_of_checkContigCube cubeCountIvsHi 115 4199 k cubeCountIvsHi_covers (by omega) hk4199 with
        ⟨⟨k1, k2, m1, dub⟩, hiv, h1, h2⟩
      dsimp only at h1 h2
      have hval := List.all_eq_true.mp cubeCountIvsHi_valid (k1, k2, m1, dub) hiv
      simp only [Bool.and_eq_true, fastLe_iff] at hval
      have hbounds : 115 ≤ k1 ∧ k2 ≤ 4199 := by
        have hmin : cubeCountIvsHi.all (fun iv => fastLe 115 iv.1 && fastLe iv.2.1 4199) = true := by decide
        have := List.all_eq_true.mp hmin (k1, k2, m1, dub) hiv
        simpa only [Bool.and_eq_true, fastLe_iff] using this
      have hd : ((Finset.Icc (a + 1) (b - 1)).filter Nat.Prime).card ≤ dub := by
        have hcop : ∀ t ∈ (Finset.Icc (a + 1) (b - 1)).filter Nat.Prime, Nat.Coprime t 30030 := by
          intro t ht
          have ht_pr := (Finset.mem_filter.mp ht).2
          have hfac : (30030 : ℕ) = 2 * (3 * (5 * (7 * (11 * 13)))) := by decide
          rw [hfac, coprime_mul_iff_local, coprime_mul_iff_local, coprime_mul_iff_local,
            coprime_mul_iff_local, coprime_mul_iff_local]
          have ht_ge : 14 ≤ t := by
            have h1' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
            have h2' : 55 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk55 3
            omega
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (rw [Nat.coprime_comm, (by decide : Nat.Prime _).coprime_iff_not_dvd]
             intro hdvd; rcases (Nat.dvd_prime ht_pr).mp hdvd with h1a | h2a <;> omega)
        have h1d := lemmaD_rough_deleted_le_dmaxMod (mod := 30030) (m := a) (k := k) (by decide)
          (fun t ht => by have := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1; omega) hcop
        have h2d := dmaxMod_mono 30030 h2
        have h3d : dmaxMod 30030 k2 ≤ (192 * (k2 - 2) + 6910) / 1001 := dmax30030_le_linear k2
        omega
      exact cubeCountIv_sound hblk hk_eq (by omega) h1 h2 (by omega) hval.1.1 ha hd hval.2

/-- **Complete Cube Exclusion for ALL `k ≥ 55` (`cube_excluded_ge_55`)**:
Combines pure-kernel `cubeCount_excluded_55_to_4199` + pure-analytic `cube_analytic_ge_4200`!
ZERO external compute certificates! -/
theorem cube_excluded_ge_55 (hLit : AtomicLiteratureHyp)
    {a b k : ℕ} (hblk : IsCompositeBlock a b) (hk_eq : k = b - a + 1)
    (hk55 : 55 ≤ k) (ha : k ^ 3 < a) :
    ¬ IsPerfectPower 3 (compositeProd a b) := by
  by_cases hle : k ≤ 4199
  · exact cubeCount_excluded_55_to_4199 hblk hk_eq hk55 hle ha
  · exact cube_analytic_ge_4200 hLit hblk hk_eq (by omega) ha

end ConsecutiveComposites
