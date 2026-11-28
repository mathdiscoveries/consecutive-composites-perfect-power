module

public import ConsecutiveComposites.Phase5LogAndSizeSound

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Phase-5 Special `30030` Sliding Bounds (`Phase5SizeSp30.lean`)

Fast step-by-2 pure-kernel `rfl` bounds on `dmaxMod 30030 (w + 2)` for `w ∈ {320, 2184, 2190, 2212}`,
plus the 1-line `dmaxMod_succ_le` derivation for `w = 2191` (`424 + 1 = 425`).
-/

@[expose] public section

namespace ConsecutiveComposites

private theorem dmax30030_of_15even {w B c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : ℕ}
    (hwe : w % 2 = 0)
    (hinit : countRangeBool cop30030 w = c0)
    (h0 : checkSlideEven30030 w B 1 1001 c0 = (true, c1))
    (h1 : checkSlideEven30030 w B 2003 1001 c1 = (true, c2))
    (h2 : checkSlideEven30030 w B 4005 1001 c2 = (true, c3))
    (h3 : checkSlideEven30030 w B 6007 1001 c3 = (true, c4))
    (h4 : checkSlideEven30030 w B 8009 1001 c4 = (true, c5))
    (h5 : checkSlideEven30030 w B 10011 1001 c5 = (true, c6))
    (h6 : checkSlideEven30030 w B 12013 1001 c6 = (true, c7))
    (h7 : checkSlideEven30030 w B 14015 1001 c7 = (true, c8))
    (h8 : checkSlideEven30030 w B 16017 1001 c8 = (true, c9))
    (h9 : checkSlideEven30030 w B 18019 1001 c9 = (true, c10))
    (h10 : checkSlideEven30030 w B 20021 1001 c10 = (true, c11))
    (h11 : checkSlideEven30030 w B 22023 1001 c11 = (true, c12))
    (h12 : checkSlideEven30030 w B 24025 1001 c12 = (true, c13))
    (h13 : checkSlideEven30030 w B 26027 1001 c13 = (true, c14))
    (h14 : checkSlideEven30030 w B 28029 1001 c14 = (true, c15)) :
    dmaxMod 30030 (w + 2) ≤ B := by
  have hc0_0 : c0 = ((Finset.range w).filter (fun i => cop30030 (0 + i) = true)).card := by
    rw [← hinit]; simpa using countRangeBool_eq cop30030 w
  have hc0_1 : c0 = ((Finset.range w).filter (fun i => cop30030 (1 + i) = true)).card := by
    have heq : ((Finset.range w).filter (fun i => cop30030 (1 + i) = true)).card =
        ((Finset.range w).filter (fun i => cop30030 (0 + i) = true)).card := by
      have hs := checkSlidingChunk_sound cop30030 w (w + 1) 1 0
        ((Finset.range w).filter (fun i => cop30030 (0 + i) = true)).card rfl
        (by
          unfold checkSlidingChunk
          have hle : ((Finset.range w).filter (fun i => cop30030 (0 + i) = true)).card ≤ w + 1 :=
            le_trans (Finset.card_filter_le _ _) (by simp)
          rw [ite_eq_left (fastLe_iff.mpr hle)]; rfl)
      unfold checkSlidingChunk at hs
      have hle : ((Finset.range w).filter (fun i => cop30030 (0 + i) = true)).card ≤ w + 1 :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      rw [ite_eq_left (fastLe_iff.mpr hle)] at hs
      have h0e : cop30030 0 = false := by decide
      have hwe0 : cop30030 (0 + w) = false := by unfold cop30030; simp [hwe]
      have heq' := hs.1
      simp only [checkSlidingChunk, h0e, hwe0, Bool.false_eq_true, ↓reduceIte] at heq'
      simpa [Nat.add_zero, Nat.sub_zero] using heq'.symm
    omega
  have s0 := checkSlideEven30030_sound hwe 1001 1 c0 (by decide) hc0_1 (by rw [h0]); rw [h0] at s0
  have s1 := checkSlideEven30030_sound hwe 1001 2003 c1 (by decide) s0.1 (by rw [h1]); rw [h1] at s1
  have s2 := checkSlideEven30030_sound hwe 1001 4005 c2 (by decide) s1.1 (by rw [h2]); rw [h2] at s2
  have s3 := checkSlideEven30030_sound hwe 1001 6007 c3 (by decide) s2.1 (by rw [h3]); rw [h3] at s3
  have s4 := checkSlideEven30030_sound hwe 1001 8009 c4 (by decide) s3.1 (by rw [h4]); rw [h4] at s4
  have s5 := checkSlideEven30030_sound hwe 1001 10011 c5 (by decide) s4.1 (by rw [h5]); rw [h5] at s5
  have s6 := checkSlideEven30030_sound hwe 1001 12013 c6 (by decide) s5.1 (by rw [h6]); rw [h6] at s6
  have s7 := checkSlideEven30030_sound hwe 1001 14015 c7 (by decide) s6.1 (by rw [h7]); rw [h7] at s7
  have s8 := checkSlideEven30030_sound hwe 1001 16017 c8 (by decide) s7.1 (by rw [h8]); rw [h8] at s8
  have s9 := checkSlideEven30030_sound hwe 1001 18019 c9 (by decide) s8.1 (by rw [h9]); rw [h9] at s9
  have s10 := checkSlideEven30030_sound hwe 1001 20021 c10 (by decide) s9.1 (by rw [h10]); rw [h10] at s10
  have s11 := checkSlideEven30030_sound hwe 1001 22023 c11 (by decide) s10.1 (by rw [h11]); rw [h11] at s11
  have s12 := checkSlideEven30030_sound hwe 1001 24025 c12 (by decide) s11.1 (by rw [h12]); rw [h12] at s12
  have s13 := checkSlideEven30030_sound hwe 1001 26027 c13 (by decide) s12.1 (by rw [h13]); rw [h13] at s13
  have s14 := checkSlideEven30030_sound hwe 1001 28029 c14 (by decide) s13.1 (by rw [h14]); rw [h14] at s14
  unfold dmaxMod
  refine Finset.sup_le (fun r hr => ?_)
  have hr_lt : r < 30030 := Finset.mem_range.mp hr
  have heq : (Finset.range (w + 2 - 2)).filter (fun i => Nat.Coprime (r + i) 30030) =
      (Finset.range w).filter (fun i => cop30030 (r + i) = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, show w + 2 - 2 = w by omega]
    rw [cop30030_iff]
  rw [heq]
  by_cases b0 : r < 2002
  · simpa using s0.2 r b0
  by_cases b1 : r < 4004
  · simpa [show 2002 + (r - 2002) = r by omega] using s1.2 (r - 2002) (by omega)
  by_cases b2 : r < 6006
  · simpa [show 4004 + (r - 4004) = r by omega] using s2.2 (r - 4004) (by omega)
  by_cases b3 : r < 8008
  · simpa [show 6006 + (r - 6006) = r by omega] using s3.2 (r - 6006) (by omega)
  by_cases b4 : r < 10010
  · simpa [show 8008 + (r - 8008) = r by omega] using s4.2 (r - 8008) (by omega)
  by_cases b5 : r < 12012
  · simpa [show 10010 + (r - 10010) = r by omega] using s5.2 (r - 10010) (by omega)
  by_cases b6 : r < 14014
  · simpa [show 12012 + (r - 12012) = r by omega] using s6.2 (r - 12012) (by omega)
  by_cases b7 : r < 16016
  · simpa [show 14014 + (r - 14014) = r by omega] using s7.2 (r - 14014) (by omega)
  by_cases b8 : r < 18018
  · simpa [show 16016 + (r - 16016) = r by omega] using s8.2 (r - 16016) (by omega)
  by_cases b9 : r < 20020
  · simpa [show 18018 + (r - 18018) = r by omega] using s9.2 (r - 18018) (by omega)
  by_cases b10 : r < 22022
  · simpa [show 20020 + (r - 20020) = r by omega] using s10.2 (r - 20020) (by omega)
  by_cases b11 : r < 24024
  · simpa [show 22022 + (r - 22022) = r by omega] using s11.2 (r - 22022) (by omega)
  by_cases b12 : r < 26026
  · simpa [show 24024 + (r - 24024) = r by omega] using s12.2 (r - 24024) (by omega)
  by_cases b13 : r < 28028
  · simpa [show 26026 + (r - 26026) = r by omega] using s13.2 (r - 26026) (by omega)
  · simpa [show 28028 + (r - 28028) = r by omega] using s14.2 (r - 28028) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_init : countRangeBool cop30030 320 = 62 := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c0 : checkSlideEven30030 320 66 1 1001 62 = (true, 60) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c1 : checkSlideEven30030 320 66 2003 1001 60 = (true, 61) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c2 : checkSlideEven30030 320 66 4005 1001 61 = (true, 63) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c3 : checkSlideEven30030 320 66 6007 1001 63 = (true, 62) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c4 : checkSlideEven30030 320 66 8009 1001 62 = (true, 63) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c5 : checkSlideEven30030 320 66 10011 1001 63 = (true, 61) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c6 : checkSlideEven30030 320 66 12013 1001 61 = (true, 60) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c7 : checkSlideEven30030 320 66 14015 1001 60 = (true, 62) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c8 : checkSlideEven30030 320 66 16017 1001 62 = (true, 61) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c9 : checkSlideEven30030 320 66 18019 1001 61 = (true, 61) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c10 : checkSlideEven30030 320 66 20021 1001 61 = (true, 61) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c11 : checkSlideEven30030 320 66 22023 1001 61 = (true, 61) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c12 : checkSlideEven30030 320 66 24025 1001 61 = (true, 61) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c13 : checkSlideEven30030 320 66 26027 1001 61 = (true, 61) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_320_c14 : checkSlideEven30030 320 66 28029 1001 61 = (true, 62) := rfl

theorem dmax30030_sp_320 : dmaxMod 30030 322 ≤ 66 :=
  dmax30030_of_15even (by decide) sp30_320_init sp30_320_c0 sp30_320_c1 sp30_320_c2 sp30_320_c3 sp30_320_c4 sp30_320_c5 sp30_320_c6 sp30_320_c7 sp30_320_c8 sp30_320_c9 sp30_320_c10 sp30_320_c11 sp30_320_c12 sp30_320_c13 sp30_320_c14

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_init : countRangeBool cop30030 2184 = 419 := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c0 : checkSlideEven30030 2184 423 1 1001 419 = (true, 419) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c1 : checkSlideEven30030 2184 423 2003 1001 419 = (true, 420) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c2 : checkSlideEven30030 2184 423 4005 1001 420 = (true, 418) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c3 : checkSlideEven30030 2184 423 6007 1001 418 = (true, 420) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c4 : checkSlideEven30030 2184 423 8009 1001 420 = (true, 420) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c5 : checkSlideEven30030 2184 423 10011 1001 420 = (true, 417) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c6 : checkSlideEven30030 2184 423 12013 1001 417 = (true, 419) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c7 : checkSlideEven30030 2184 423 14015 1001 419 = (true, 419) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c8 : checkSlideEven30030 2184 423 16017 1001 419 = (true, 419) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c9 : checkSlideEven30030 2184 423 18019 1001 419 = (true, 419) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c10 : checkSlideEven30030 2184 423 20021 1001 419 = (true, 420) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c11 : checkSlideEven30030 2184 423 22023 1001 420 = (true, 419) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c12 : checkSlideEven30030 2184 423 24025 1001 419 = (true, 419) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c13 : checkSlideEven30030 2184 423 26027 1001 419 = (true, 421) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2184_c14 : checkSlideEven30030 2184 423 28029 1001 421 = (true, 419) := rfl

theorem dmax30030_sp_2184 : dmaxMod 30030 2186 ≤ 423 :=
  dmax30030_of_15even (by decide) sp30_2184_init sp30_2184_c0 sp30_2184_c1 sp30_2184_c2 sp30_2184_c3 sp30_2184_c4 sp30_2184_c5 sp30_2184_c6 sp30_2184_c7 sp30_2184_c8 sp30_2184_c9 sp30_2184_c10 sp30_2184_c11 sp30_2184_c12 sp30_2184_c13 sp30_2184_c14

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_init : countRangeBool cop30030 2190 = 419 := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c0 : checkSlideEven30030 2190 424 1 1001 419 = (true, 421) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c1 : checkSlideEven30030 2190 424 2003 1001 421 = (true, 421) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c2 : checkSlideEven30030 2190 424 4005 1001 421 = (true, 419) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c3 : checkSlideEven30030 2190 424 6007 1001 419 = (true, 421) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c4 : checkSlideEven30030 2190 424 8009 1001 421 = (true, 421) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c5 : checkSlideEven30030 2190 424 10011 1001 421 = (true, 418) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c6 : checkSlideEven30030 2190 424 12013 1001 418 = (true, 421) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c7 : checkSlideEven30030 2190 424 14015 1001 421 = (true, 420) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c8 : checkSlideEven30030 2190 424 16017 1001 420 = (true, 420) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c9 : checkSlideEven30030 2190 424 18019 1001 420 = (true, 420) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c10 : checkSlideEven30030 2190 424 20021 1001 420 = (true, 421) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c11 : checkSlideEven30030 2190 424 22023 1001 421 = (true, 420) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c12 : checkSlideEven30030 2190 424 24025 1001 420 = (true, 421) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c13 : checkSlideEven30030 2190 424 26027 1001 421 = (true, 421) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2190_c14 : checkSlideEven30030 2190 424 28029 1001 421 = (true, 419) := rfl

theorem dmax30030_sp_2190 : dmaxMod 30030 2192 ≤ 424 :=
  dmax30030_of_15even (by decide) sp30_2190_init sp30_2190_c0 sp30_2190_c1 sp30_2190_c2 sp30_2190_c3 sp30_2190_c4 sp30_2190_c5 sp30_2190_c6 sp30_2190_c7 sp30_2190_c8 sp30_2190_c9 sp30_2190_c10 sp30_2190_c11 sp30_2190_c12 sp30_2190_c13 sp30_2190_c14

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_init : countRangeBool cop30030 2212 = 423 := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c0 : checkSlideEven30030 2212 429 1 1001 423 = (true, 423) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c1 : checkSlideEven30030 2212 429 2003 1001 423 = (true, 425) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c2 : checkSlideEven30030 2212 429 4005 1001 425 = (true, 423) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c3 : checkSlideEven30030 2212 429 6007 1001 423 = (true, 425) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c4 : checkSlideEven30030 2212 429 8009 1001 425 = (true, 425) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c5 : checkSlideEven30030 2212 429 10011 1001 425 = (true, 422) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c6 : checkSlideEven30030 2212 429 12013 1001 422 = (true, 425) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c7 : checkSlideEven30030 2212 429 14015 1001 425 = (true, 424) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c8 : checkSlideEven30030 2212 429 16017 1001 424 = (true, 424) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c9 : checkSlideEven30030 2212 429 18019 1001 424 = (true, 424) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c10 : checkSlideEven30030 2212 429 20021 1001 424 = (true, 425) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c11 : checkSlideEven30030 2212 429 22023 1001 425 = (true, 424) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c12 : checkSlideEven30030 2212 429 24025 1001 424 = (true, 423) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c13 : checkSlideEven30030 2212 429 26027 1001 423 = (true, 425) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem sp30_2212_c14 : checkSlideEven30030 2212 429 28029 1001 425 = (true, 423) := rfl

theorem dmax30030_sp_2212 : dmaxMod 30030 2214 ≤ 429 :=
  dmax30030_of_15even (by decide) sp30_2212_init sp30_2212_c0 sp30_2212_c1 sp30_2212_c2 sp30_2212_c3 sp30_2212_c4 sp30_2212_c5 sp30_2212_c6 sp30_2212_c7 sp30_2212_c8 sp30_2212_c9 sp30_2212_c10 sp30_2212_c11 sp30_2212_c12 sp30_2212_c13 sp30_2212_c14

theorem dmax30030_sp_2191 : dmaxMod 30030 2193 ≤ 425 := by
  have h1 : dmaxMod 30030 2193 ≤ dmaxMod 30030 2192 + 1 := dmaxMod_succ_le 30030 2192 (by decide)
  have h2 := dmax30030_sp_2190
  omega

end ConsecutiveComposites
