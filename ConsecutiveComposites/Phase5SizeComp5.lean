module

public import ConsecutiveComposites.Phase5SizeLogAndPrimes

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Phase-5 Pure-Kernel Pass-B `cop2310` Rough-Composite Checkpoints (`Phase5SizeComp5.lean`)

100% pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only):
60 `cop2310` rough-composite chunks covering `4..88,877` and `comp5CkTree_sound`.
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 5. Pass B: 60 `cop2310` Rough-Composite Chunks (`4..88877`) -/

private def c5Ck_0 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_0 : walkCompChunk cop2310 lloFast 4 1500 (0, 0) c5Ck_0 = (true, (79, 35589385703), []) := rfl

private def c5Ck_1 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_1 : walkCompChunk cop2310 lloFast 1504 1500 (79, 35589385703) c5Ck_1 = (true, (197, 96632744973), []) := rfl

private def c5Ck_2 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_2 : walkCompChunk cop2310 lloFast 3004 1500 (197, 96632744973) c5Ck_2 = (true, (328, 168915132150), []) := rfl

private def c5Ck_3 : List (ℕ × ℕ × ℕ) := [
  (5723, 442, 234222212537), (5989, 467, 248783575808)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_3 : walkCompChunk cop2310 lloFast 4504 1500 (328, 168915132150) c5Ck_3 = (true, (469, 249951108267), []) := rfl

private def c5Ck_4 : List (ℕ × ℕ × ℕ) := [
  (6283, 493, 263999718342), (6593, 523, 281658968005), (6953, 557, 301786725496),
  (7291, 590, 321436321232)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_4 : walkCompChunk cop2310 lloFast 6004 1500 (469, 249951108267) c5Ck_4 = (true, (613, 335186432651), []) := rfl

private def c5Ck_5 : List (ℕ × ℕ × ℕ) := [
  (7661, 625, 342382279031), (7999, 660, 363445724634), (8401, 700, 387638429701),
  (8891, 746, 415618021075)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_5 : walkCompChunk cop2310 lloFast 7504 1500 (613, 335186432651) c5Ck_5 = (true, (757, 422334852404), []) := rfl

private def c5Ck_6 : List (ℕ × ℕ × ℕ) := [
  (9407, 796, 446223276284), (9959, 847, 477638472070), (10489, 901, 511092727278)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_6 : walkCompChunk cop2310 lloFast 9004 1500 (757, 422334852404) c5Ck_6 = (true, (901, 511092727278), []) := rfl

private def c5Ck_7 : List (ℕ × ℕ × ℕ) := [
  (11041, 962, 549098863710), (11639, 1025, 588577074437)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_7 : walkCompChunk cop2310 lloFast 10504 1500 (901, 511092727278) c5Ck_7 = (true, (1060, 610600822499), []) := rfl

private def c5Ck_8 : List (ℕ × ℕ × ℕ) := [
  (12319, 1093, 631431373637), (13117, 1170, 680269462604)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_8 : walkCompChunk cop2310 lloFast 12004 1500 (1060, 610600822499) c5Ck_8 = (true, (1211, 706398123319), []) := rfl

private def c5Ck_9 : List (ℕ × ℕ × ℕ) := [
  (13813, 1241, 725566547718), (14507, 1320, 776238353148)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_9 : walkCompChunk cop2310 lloFast 13504 1500 (1211, 706398123319) c5Ck_9 = (true, (1367, 806517287250), []) := rfl

private def c5Ck_10 : List (ℕ × ℕ × ℕ) := [
  (15457, 1411, 834951858805)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_10 : walkCompChunk cop2310 lloFast 15004 1500 (1367, 806517287250) c5Ck_10 = (true, (1521, 906402145276), []) := rfl

private def c5Ck_11 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_11 : walkCompChunk cop2310 lloFast 16504 1500 (1521, 906402145276) c5Ck_11 = (true, (1682, 1011791560165), []) := rfl

private def c5Ck_12 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_12 : walkCompChunk cop2310 lloFast 18004 1500 (1682, 1011791560165) c5Ck_12 = (true, (1844, 1118752913590), []) := rfl

private def c5Ck_13 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_13 : walkCompChunk cop2310 lloFast 19504 1500 (1844, 1118752913590) c5Ck_13 = (true, (2007, 1227214762471), []) := rfl

private def c5Ck_14 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_14 : walkCompChunk cop2310 lloFast 21004 1500 (2007, 1227214762471) c5Ck_14 = (true, (2165, 1333115626015), []) := rfl

private def c5Ck_15 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_15 : walkCompChunk cop2310 lloFast 22504 1500 (2165, 1333115626015) c5Ck_15 = (true, (2323, 1439715943906), []) := rfl

private def c5Ck_16 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_16 : walkCompChunk cop2310 lloFast 24004 1500 (2323, 1439715943906) c5Ck_16 = (true, (2494, 1555809596992), []) := rfl

private def c5Ck_17 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_17 : walkCompChunk cop2310 lloFast 25504 1500 (2494, 1555809596992) c5Ck_17 = (true, (2654, 1665061052661), []) := rfl

private def c5Ck_18 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_18 : walkCompChunk cop2310 lloFast 27004 1500 (2654, 1665061052661) c5Ck_18 = (true, (2826, 1783146469584), []) := rfl

private def c5Ck_19 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_19 : walkCompChunk cop2310 lloFast 28504 1500 (2826, 1783146469584) c5Ck_19 = (true, (2994, 1899101340104), []) := rfl

private def c5Ck_20 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_20 : walkCompChunk cop2310 lloFast 30004 1500 (2994, 1899101340104) c5Ck_20 = (true, (3162, 2015606725807), []) := rfl

private def c5Ck_21 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_21 : walkCompChunk cop2310 lloFast 31504 1500 (3162, 2015606725807) c5Ck_21 = (true, (3324, 2128460214311), []) := rfl

private def c5Ck_22 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_22 : walkCompChunk cop2310 lloFast 33004 1500 (3324, 2128460214311) c5Ck_22 = (true, (3488, 2243211106878), []) := rfl

private def c5Ck_23 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_23 : walkCompChunk cop2310 lloFast 34504 1500 (3488, 2243211106878) c5Ck_23 = (true, (3661, 2364766476901), []) := rfl

private def c5Ck_24 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_24 : walkCompChunk cop2310 lloFast 36004 1500 (3661, 2364766476901) c5Ck_24 = (true, (3827, 2481863322071), []) := rfl

private def c5Ck_25 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_25 : walkCompChunk cop2310 lloFast 37504 1500 (3827, 2481863322071) c5Ck_25 = (true, (4002, 2605780022621), []) := rfl

private def c5Ck_26 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_26 : walkCompChunk cop2310 lloFast 39004 1500 (4002, 2605780022621) c5Ck_26 = (true, (4174, 2728023315200), []) := rfl

private def c5Ck_27 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_27 : walkCompChunk cop2310 lloFast 40504 1500 (4174, 2728023315200) c5Ck_27 = (true, (4340, 2846403105912), []) := rfl

private def c5Ck_28 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_28 : walkCompChunk cop2310 lloFast 42004 1500 (4340, 2846403105912) c5Ck_28 = (true, (4510, 2968059213584), []) := rfl

private def c5Ck_29 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_29 : walkCompChunk cop2310 lloFast 43504 1500 (4510, 2968059213584) c5Ck_29 = (true, (4681, 3090815715238), []) := rfl

private def c5Ck_30 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_30 : walkCompChunk cop2310 lloFast 45004 1500 (4681, 3090815715238) c5Ck_30 = (true, (4861, 3220434817635), []) := rfl

private def c5Ck_31 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_31 : walkCompChunk cop2310 lloFast 46504 1500 (4861, 3220434817635) c5Ck_31 = (true, (5033, 3344665606196), []) := rfl

private def c5Ck_32 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_32 : walkCompChunk cop2310 lloFast 48004 1500 (5033, 3344665606196) c5Ck_32 = (true, (5204, 3468529890184), []) := rfl

private def c5Ck_33 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_33 : walkCompChunk cop2310 lloFast 49504 1500 (5204, 3468529890184) c5Ck_33 = (true, (5380, 3596381791588), []) := rfl

private def c5Ck_34 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_34 : walkCompChunk cop2310 lloFast 51004 1500 (5380, 3596381791588) c5Ck_34 = (true, (5554, 3723126554858), []) := rfl

private def c5Ck_35 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_35 : walkCompChunk cop2310 lloFast 52504 1500 (5554, 3723126554858) c5Ck_35 = (true, (5724, 3847279151987), []) := rfl

private def c5Ck_36 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_36 : walkCompChunk cop2310 lloFast 54004 1500 (5724, 3847279151987) c5Ck_36 = (true, (5905, 3979803282329), []) := rfl

private def c5Ck_37 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_37 : walkCompChunk cop2310 lloFast 55504 1500 (5905, 3979803282329) c5Ck_37 = (true, (6067, 4098706839911), []) := rfl

private def c5Ck_38 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_38 : walkCompChunk cop2310 lloFast 57004 1500 (6067, 4098706839911) c5Ck_38 = (true, (6238, 4224518825427), []) := rfl

private def c5Ck_39 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_39 : walkCompChunk cop2310 lloFast 58504 1500 (6238, 4224518825427) c5Ck_39 = (true, (6415, 4355051648584), []) := rfl

private def c5Ck_40 : List (ℕ × ℕ × ℕ) := [
  (61207, 6562, 4463685103637)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_40 : walkCompChunk cop2310 lloFast 60004 1500 (6415, 4355051648584) c5Ck_40 = (true, (6598, 4490318147050), []) := rfl

private def c5Ck_41 : List (ℕ × ℕ × ℕ) := [
  (61937, 6650, 4528810351783), (62747, 6745, 4599195660052)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_41 : walkCompChunk cop2310 lloFast 61504 1500 (6598, 4490318147050) c5Ck_41 = (true, (6776, 4622180616907), []) := rfl

private def c5Ck_42 : List (ℕ × ℕ × ℕ) := [
  (63529, 6839, 4668917680655), (64387, 6939, 4743181508726)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_42 : walkCompChunk cop2310 lloFast 63004 1500 (6776, 4622180616907) c5Ck_42 = (true, (6954, 4754328149984), []) := rfl

private def c5Ck_43 : List (ℕ × ℕ × ℕ) := [
  (65273, 7046, 4822735115307)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_43 : walkCompChunk cop2310 lloFast 64504 1500 (6954, 4754328149984) c5Ck_43 = (true, (7129, 4884515267308), []) := rfl

private def c5Ck_44 : List (ℕ × ℕ × ℕ) := [
  (66229, 7158, 4906115346364), (67237, 7276, 4994075405815)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_44 : walkCompChunk cop2310 lloFast 66004 1500 (7129, 4884515267308) c5Ck_44 = (true, (7305, 5015711278119), []) := rfl

private def c5Ck_45 : List (ℕ × ℕ × ℕ) := [
  (68249, 7392, 5080664363824)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_45 : walkCompChunk cop2310 lloFast 67504 1500 (7305, 5015711278119) c5Ck_45 = (true, (7487, 5151657949868), []) := rfl

private def c5Ck_46 : List (ℕ × ℕ × ℕ) := [
  (69331, 7529, 5183067896025), (70471, 7666, 5285618969071)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_46 : walkCompChunk cop2310 lloFast 69004 1500 (7487, 5151657949868) c5Ck_46 = (true, (7667, 5286368095004), []) := rfl

private def c5Ck_47 : List (ℕ × ℕ × ℕ) := [
  (71681, 7805, 5389825036559)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_47 : walkCompChunk cop2310 lloFast 70504 1500 (7667, 5286368095004) c5Ck_47 = (true, (7838, 5414588026906), []) := rfl

private def c5Ck_48 : List (ℕ × ℕ × ℕ) := [
  (73001, 7956, 5503207168101)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_48 : walkCompChunk cop2310 lloFast 72004 1500 (7838, 5414588026906) c5Ck_48 = (true, (8021, 5552068028229), []) := rfl

private def c5Ck_49 : List (ℕ × ℕ × ℕ) := [
  (74267, 8109, 5618268698875)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_49 : walkCompChunk cop2310 lloFast 73504 1500 (8021, 5552068028229) c5Ck_49 = (true, (8197, 5684529473314), []) := rfl

private def c5Ck_50 : List (ℕ × ℕ × ℕ) := [
  (75589, 8265, 5735770653192)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_50 : walkCompChunk cop2310 lloFast 75004 1500 (8197, 5684529473314) c5Ck_50 = (true, (8376, 5819489349586), []) := rfl

private def c5Ck_51 : List (ℕ × ℕ × ℕ) := [
  (76969, 8432, 5861759456388)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_51 : walkCompChunk cop2310 lloFast 76504 1500 (8376, 5819489349586) c5Ck_51 = (true, (8551, 5951660541891), []) := rfl

private def c5Ck_52 : List (ℕ × ℕ × ℕ) := [
  (78443, 8606, 5993246828101)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_52 : walkCompChunk cop2310 lloFast 78004 1500 (8551, 5951660541891) c5Ck_52 = (true, (8735, 6090867163976), []) := rfl

private def c5Ck_53 : List (ℕ × ℕ × ℕ) := [
  (80011, 8794, 6135554298349)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_53 : walkCompChunk cop2310 lloFast 79504 1500 (8735, 6090867163976) c5Ck_53 = (true, (8910, 6223486166450), []) := rfl

private def c5Ck_54 : List (ℕ × ℕ × ℕ) := [
  (81751, 8996, 6288740598934)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_54 : walkCompChunk cop2310 lloFast 81004 1500 (8910, 6223486166450) c5Ck_54 = (true, (9083, 6354806493034), []) := rfl

private def c5Ck_55 : List (ℕ × ℕ × ℕ) := [
  (83483, 9201, 6444495286030)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_55 : walkCompChunk cop2310 lloFast 82504 1500 (9083, 6354806493034) c5Ck_55 = (true, (9269, 6496222019056), []) := rfl

private def c5Ck_56 : List (ℕ × ℕ × ℕ) := [
  (85187, 9412, 6605098163225)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_56 : walkCompChunk cop2310 lloFast 84004 1500 (9269, 6496222019056) c5Ck_56 = (true, (9450, 6634052801145), []) := rfl

private def c5Ck_57 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_57 : walkCompChunk cop2310 lloFast 85504 1500 (9450, 6634052801145) c5Ck_57 = (true, (9633, 6773622764038), []) := rfl

private def c5Ck_58 : List (ℕ × ℕ × ℕ) := [
  (87007, 9634, 6774386016457)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_58 : walkCompChunk cop2310 lloFast 87004 1500 (9633, 6773622764038) c5Ck_58 = (true, (9817, 6914170571399), []) := rfl

private def c5Ck_59 : List (ℕ × ℕ × ℕ) := [
  (88877, 9864, 6950103198521)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c5Chunk_59 : walkCompChunk cop2310 lloFast 88504 374 (9817, 6914170571399) c5Ck_59 = (true, (9864, 6950103198521), []) := rfl

def comp5CkSub_0 : KvTree (ℕ × ℕ) :=
  (.node 61937 (6650, 4528810351783) (.node 9407 (796, 446223276284) (.node 7291 (590, 321436321232) (.node 6283 (493, 263999718342) (.node 5989 (467, 248783575808) (.node 5723 (442, 234222212537) .nil .nil) .nil) (.node 6953 (557, 301786725496) (.node 6593 (523, 281658968005) .nil .nil) .nil)) (.node 8401 (700, 387638429701) (.node 7999 (660, 363445724634) (.node 7661 (625, 342382279031) .nil .nil) .nil) (.node 8891 (746, 415618021075) .nil .nil))) (.node 13117 (1170, 680269462604) (.node 11041 (962, 549098863710) (.node 10489 (901, 511092727278) (.node 9959 (847, 477638472070) .nil .nil) .nil) (.node 12319 (1093, 631431373637) (.node 11639 (1025, 588577074437) .nil .nil) .nil)) (.node 15457 (1411, 834951858805) (.node 14507 (1320, 776238353148) (.node 13813 (1241, 725566547718) .nil .nil) .nil) (.node 61207 (6562, 4463685103637) .nil .nil)))) (.node 73001 (7956, 5503207168101) (.node 67237 (7276, 4994075405815) (.node 64387 (6939, 4743181508726) (.node 63529 (6839, 4668917680655) (.node 62747 (6745, 4599195660052) .nil .nil) .nil) (.node 66229 (7158, 4906115346364) (.node 65273 (7046, 4822735115307) .nil .nil) .nil)) (.node 70471 (7666, 5285618969071) (.node 69331 (7529, 5183067896025) (.node 68249 (7392, 5080664363824) .nil .nil) .nil) (.node 71681 (7805, 5389825036559) .nil .nil))) (.node 81751 (8996, 6288740598934) (.node 76969 (8432, 5861759456388) (.node 75589 (8265, 5735770653192) (.node 74267 (8109, 5618268698875) .nil .nil) .nil) (.node 80011 (8794, 6135554298349) (.node 78443 (8606, 5993246828101) .nil .nil) .nil)) (.node 87007 (9634, 6774386016457) (.node 85187 (9412, 6605098163225) (.node 83483 (9201, 6444495286030) .nil .nil) .nil) (.node 88877 (9864, 6950103198521) .nil .nil)))))

def comp5CkTree : KvTree (ℕ × ℕ) :=
  comp5CkSub_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem comp5CkTree_toList : comp5CkTree.toList = c5Ck_0 ++ c5Ck_1 ++ c5Ck_2 ++ c5Ck_3 ++ c5Ck_4 ++ c5Ck_5 ++ c5Ck_6 ++ c5Ck_7 ++ c5Ck_8 ++ c5Ck_9 ++ c5Ck_10 ++ c5Ck_11 ++ c5Ck_12 ++ c5Ck_13 ++ c5Ck_14 ++ c5Ck_15 ++ c5Ck_16 ++ c5Ck_17 ++ c5Ck_18 ++ c5Ck_19 ++ c5Ck_20 ++ c5Ck_21 ++ c5Ck_22 ++ c5Ck_23 ++ c5Ck_24 ++ c5Ck_25 ++ c5Ck_26 ++ c5Ck_27 ++ c5Ck_28 ++ c5Ck_29 ++ c5Ck_30 ++ c5Ck_31 ++ c5Ck_32 ++ c5Ck_33 ++ c5Ck_34 ++ c5Ck_35 ++ c5Ck_36 ++ c5Ck_37 ++ c5Ck_38 ++ c5Ck_39 ++ c5Ck_40 ++ c5Ck_41 ++ c5Ck_42 ++ c5Ck_43 ++ c5Ck_44 ++ c5Ck_45 ++ c5Ck_46 ++ c5Ck_47 ++ c5Ck_48 ++ c5Ck_49 ++ c5Ck_50 ++ c5Ck_51 ++ c5Ck_52 ++ c5Ck_53 ++ c5Ck_54 ++ c5Ck_55 ++ c5Ck_56 ++ c5Ck_57 ++ c5Ck_58 ++ c5Ck_59 := rfl

private theorem comp5Spec_three :
    (0, 0) = (compSpecCnt cop2310 3, compSpecSum cop2310 lloFast 3) := by
  simp [compSpecCnt, compSpecSum, compSpecSet]

set_option maxHeartbeats 1600000 in
theorem comp5CkTree_sound {n cnt slo : ℕ}
    (h : comp5CkTree.find n = some (cnt, slo)) :
    (cnt, slo) = (compSpecCnt cop2310 n, compSpecSum cop2310 lloFast n) := by
  have hmem := KvTree.mem_toList_of_find h
  rw [comp5CkTree_toList] at hmem

  have h0 := walkCompChunk_sound cop2310 lloFast 1500 4 (0, 0) c5Ck_0 (by decide) comp5Spec_three (by rw [c5Chunk_0]) (by rw [c5Chunk_0])
  rw [c5Chunk_0] at h0
  have h1 := walkCompChunk_sound cop2310 lloFast 1500 1504 (79, 35589385703) c5Ck_1 (by decide) h0.1 (by rw [c5Chunk_1]) (by rw [c5Chunk_1])
  rw [c5Chunk_1] at h1
  have h2 := walkCompChunk_sound cop2310 lloFast 1500 3004 (197, 96632744973) c5Ck_2 (by decide) h1.1 (by rw [c5Chunk_2]) (by rw [c5Chunk_2])
  rw [c5Chunk_2] at h2
  have h3 := walkCompChunk_sound cop2310 lloFast 1500 4504 (328, 168915132150) c5Ck_3 (by decide) h2.1 (by rw [c5Chunk_3]) (by rw [c5Chunk_3])
  rw [c5Chunk_3] at h3
  have h4 := walkCompChunk_sound cop2310 lloFast 1500 6004 (469, 249951108267) c5Ck_4 (by decide) h3.1 (by rw [c5Chunk_4]) (by rw [c5Chunk_4])
  rw [c5Chunk_4] at h4
  have h5 := walkCompChunk_sound cop2310 lloFast 1500 7504 (613, 335186432651) c5Ck_5 (by decide) h4.1 (by rw [c5Chunk_5]) (by rw [c5Chunk_5])
  rw [c5Chunk_5] at h5
  have h6 := walkCompChunk_sound cop2310 lloFast 1500 9004 (757, 422334852404) c5Ck_6 (by decide) h5.1 (by rw [c5Chunk_6]) (by rw [c5Chunk_6])
  rw [c5Chunk_6] at h6
  have h7 := walkCompChunk_sound cop2310 lloFast 1500 10504 (901, 511092727278) c5Ck_7 (by decide) h6.1 (by rw [c5Chunk_7]) (by rw [c5Chunk_7])
  rw [c5Chunk_7] at h7
  have h8 := walkCompChunk_sound cop2310 lloFast 1500 12004 (1060, 610600822499) c5Ck_8 (by decide) h7.1 (by rw [c5Chunk_8]) (by rw [c5Chunk_8])
  rw [c5Chunk_8] at h8
  have h9 := walkCompChunk_sound cop2310 lloFast 1500 13504 (1211, 706398123319) c5Ck_9 (by decide) h8.1 (by rw [c5Chunk_9]) (by rw [c5Chunk_9])
  rw [c5Chunk_9] at h9
  have h10 := walkCompChunk_sound cop2310 lloFast 1500 15004 (1367, 806517287250) c5Ck_10 (by decide) h9.1 (by rw [c5Chunk_10]) (by rw [c5Chunk_10])
  rw [c5Chunk_10] at h10
  have h11 := walkCompChunk_sound cop2310 lloFast 1500 16504 (1521, 906402145276) c5Ck_11 (by decide) h10.1 (by rw [c5Chunk_11]) (by rw [c5Chunk_11])
  rw [c5Chunk_11] at h11
  have h12 := walkCompChunk_sound cop2310 lloFast 1500 18004 (1682, 1011791560165) c5Ck_12 (by decide) h11.1 (by rw [c5Chunk_12]) (by rw [c5Chunk_12])
  rw [c5Chunk_12] at h12
  have h13 := walkCompChunk_sound cop2310 lloFast 1500 19504 (1844, 1118752913590) c5Ck_13 (by decide) h12.1 (by rw [c5Chunk_13]) (by rw [c5Chunk_13])
  rw [c5Chunk_13] at h13
  have h14 := walkCompChunk_sound cop2310 lloFast 1500 21004 (2007, 1227214762471) c5Ck_14 (by decide) h13.1 (by rw [c5Chunk_14]) (by rw [c5Chunk_14])
  rw [c5Chunk_14] at h14
  have h15 := walkCompChunk_sound cop2310 lloFast 1500 22504 (2165, 1333115626015) c5Ck_15 (by decide) h14.1 (by rw [c5Chunk_15]) (by rw [c5Chunk_15])
  rw [c5Chunk_15] at h15
  have h16 := walkCompChunk_sound cop2310 lloFast 1500 24004 (2323, 1439715943906) c5Ck_16 (by decide) h15.1 (by rw [c5Chunk_16]) (by rw [c5Chunk_16])
  rw [c5Chunk_16] at h16
  have h17 := walkCompChunk_sound cop2310 lloFast 1500 25504 (2494, 1555809596992) c5Ck_17 (by decide) h16.1 (by rw [c5Chunk_17]) (by rw [c5Chunk_17])
  rw [c5Chunk_17] at h17
  have h18 := walkCompChunk_sound cop2310 lloFast 1500 27004 (2654, 1665061052661) c5Ck_18 (by decide) h17.1 (by rw [c5Chunk_18]) (by rw [c5Chunk_18])
  rw [c5Chunk_18] at h18
  have h19 := walkCompChunk_sound cop2310 lloFast 1500 28504 (2826, 1783146469584) c5Ck_19 (by decide) h18.1 (by rw [c5Chunk_19]) (by rw [c5Chunk_19])
  rw [c5Chunk_19] at h19
  have h20 := walkCompChunk_sound cop2310 lloFast 1500 30004 (2994, 1899101340104) c5Ck_20 (by decide) h19.1 (by rw [c5Chunk_20]) (by rw [c5Chunk_20])
  rw [c5Chunk_20] at h20
  have h21 := walkCompChunk_sound cop2310 lloFast 1500 31504 (3162, 2015606725807) c5Ck_21 (by decide) h20.1 (by rw [c5Chunk_21]) (by rw [c5Chunk_21])
  rw [c5Chunk_21] at h21
  have h22 := walkCompChunk_sound cop2310 lloFast 1500 33004 (3324, 2128460214311) c5Ck_22 (by decide) h21.1 (by rw [c5Chunk_22]) (by rw [c5Chunk_22])
  rw [c5Chunk_22] at h22
  have h23 := walkCompChunk_sound cop2310 lloFast 1500 34504 (3488, 2243211106878) c5Ck_23 (by decide) h22.1 (by rw [c5Chunk_23]) (by rw [c5Chunk_23])
  rw [c5Chunk_23] at h23
  have h24 := walkCompChunk_sound cop2310 lloFast 1500 36004 (3661, 2364766476901) c5Ck_24 (by decide) h23.1 (by rw [c5Chunk_24]) (by rw [c5Chunk_24])
  rw [c5Chunk_24] at h24
  have h25 := walkCompChunk_sound cop2310 lloFast 1500 37504 (3827, 2481863322071) c5Ck_25 (by decide) h24.1 (by rw [c5Chunk_25]) (by rw [c5Chunk_25])
  rw [c5Chunk_25] at h25
  have h26 := walkCompChunk_sound cop2310 lloFast 1500 39004 (4002, 2605780022621) c5Ck_26 (by decide) h25.1 (by rw [c5Chunk_26]) (by rw [c5Chunk_26])
  rw [c5Chunk_26] at h26
  have h27 := walkCompChunk_sound cop2310 lloFast 1500 40504 (4174, 2728023315200) c5Ck_27 (by decide) h26.1 (by rw [c5Chunk_27]) (by rw [c5Chunk_27])
  rw [c5Chunk_27] at h27
  have h28 := walkCompChunk_sound cop2310 lloFast 1500 42004 (4340, 2846403105912) c5Ck_28 (by decide) h27.1 (by rw [c5Chunk_28]) (by rw [c5Chunk_28])
  rw [c5Chunk_28] at h28
  have h29 := walkCompChunk_sound cop2310 lloFast 1500 43504 (4510, 2968059213584) c5Ck_29 (by decide) h28.1 (by rw [c5Chunk_29]) (by rw [c5Chunk_29])
  rw [c5Chunk_29] at h29
  have h30 := walkCompChunk_sound cop2310 lloFast 1500 45004 (4681, 3090815715238) c5Ck_30 (by decide) h29.1 (by rw [c5Chunk_30]) (by rw [c5Chunk_30])
  rw [c5Chunk_30] at h30
  have h31 := walkCompChunk_sound cop2310 lloFast 1500 46504 (4861, 3220434817635) c5Ck_31 (by decide) h30.1 (by rw [c5Chunk_31]) (by rw [c5Chunk_31])
  rw [c5Chunk_31] at h31
  have h32 := walkCompChunk_sound cop2310 lloFast 1500 48004 (5033, 3344665606196) c5Ck_32 (by decide) h31.1 (by rw [c5Chunk_32]) (by rw [c5Chunk_32])
  rw [c5Chunk_32] at h32
  have h33 := walkCompChunk_sound cop2310 lloFast 1500 49504 (5204, 3468529890184) c5Ck_33 (by decide) h32.1 (by rw [c5Chunk_33]) (by rw [c5Chunk_33])
  rw [c5Chunk_33] at h33
  have h34 := walkCompChunk_sound cop2310 lloFast 1500 51004 (5380, 3596381791588) c5Ck_34 (by decide) h33.1 (by rw [c5Chunk_34]) (by rw [c5Chunk_34])
  rw [c5Chunk_34] at h34
  have h35 := walkCompChunk_sound cop2310 lloFast 1500 52504 (5554, 3723126554858) c5Ck_35 (by decide) h34.1 (by rw [c5Chunk_35]) (by rw [c5Chunk_35])
  rw [c5Chunk_35] at h35
  have h36 := walkCompChunk_sound cop2310 lloFast 1500 54004 (5724, 3847279151987) c5Ck_36 (by decide) h35.1 (by rw [c5Chunk_36]) (by rw [c5Chunk_36])
  rw [c5Chunk_36] at h36
  have h37 := walkCompChunk_sound cop2310 lloFast 1500 55504 (5905, 3979803282329) c5Ck_37 (by decide) h36.1 (by rw [c5Chunk_37]) (by rw [c5Chunk_37])
  rw [c5Chunk_37] at h37
  have h38 := walkCompChunk_sound cop2310 lloFast 1500 57004 (6067, 4098706839911) c5Ck_38 (by decide) h37.1 (by rw [c5Chunk_38]) (by rw [c5Chunk_38])
  rw [c5Chunk_38] at h38
  have h39 := walkCompChunk_sound cop2310 lloFast 1500 58504 (6238, 4224518825427) c5Ck_39 (by decide) h38.1 (by rw [c5Chunk_39]) (by rw [c5Chunk_39])
  rw [c5Chunk_39] at h39
  have h40 := walkCompChunk_sound cop2310 lloFast 1500 60004 (6415, 4355051648584) c5Ck_40 (by decide) h39.1 (by rw [c5Chunk_40]) (by rw [c5Chunk_40])
  rw [c5Chunk_40] at h40
  have h41 := walkCompChunk_sound cop2310 lloFast 1500 61504 (6598, 4490318147050) c5Ck_41 (by decide) h40.1 (by rw [c5Chunk_41]) (by rw [c5Chunk_41])
  rw [c5Chunk_41] at h41
  have h42 := walkCompChunk_sound cop2310 lloFast 1500 63004 (6776, 4622180616907) c5Ck_42 (by decide) h41.1 (by rw [c5Chunk_42]) (by rw [c5Chunk_42])
  rw [c5Chunk_42] at h42
  have h43 := walkCompChunk_sound cop2310 lloFast 1500 64504 (6954, 4754328149984) c5Ck_43 (by decide) h42.1 (by rw [c5Chunk_43]) (by rw [c5Chunk_43])
  rw [c5Chunk_43] at h43
  have h44 := walkCompChunk_sound cop2310 lloFast 1500 66004 (7129, 4884515267308) c5Ck_44 (by decide) h43.1 (by rw [c5Chunk_44]) (by rw [c5Chunk_44])
  rw [c5Chunk_44] at h44
  have h45 := walkCompChunk_sound cop2310 lloFast 1500 67504 (7305, 5015711278119) c5Ck_45 (by decide) h44.1 (by rw [c5Chunk_45]) (by rw [c5Chunk_45])
  rw [c5Chunk_45] at h45
  have h46 := walkCompChunk_sound cop2310 lloFast 1500 69004 (7487, 5151657949868) c5Ck_46 (by decide) h45.1 (by rw [c5Chunk_46]) (by rw [c5Chunk_46])
  rw [c5Chunk_46] at h46
  have h47 := walkCompChunk_sound cop2310 lloFast 1500 70504 (7667, 5286368095004) c5Ck_47 (by decide) h46.1 (by rw [c5Chunk_47]) (by rw [c5Chunk_47])
  rw [c5Chunk_47] at h47
  have h48 := walkCompChunk_sound cop2310 lloFast 1500 72004 (7838, 5414588026906) c5Ck_48 (by decide) h47.1 (by rw [c5Chunk_48]) (by rw [c5Chunk_48])
  rw [c5Chunk_48] at h48
  have h49 := walkCompChunk_sound cop2310 lloFast 1500 73504 (8021, 5552068028229) c5Ck_49 (by decide) h48.1 (by rw [c5Chunk_49]) (by rw [c5Chunk_49])
  rw [c5Chunk_49] at h49
  have h50 := walkCompChunk_sound cop2310 lloFast 1500 75004 (8197, 5684529473314) c5Ck_50 (by decide) h49.1 (by rw [c5Chunk_50]) (by rw [c5Chunk_50])
  rw [c5Chunk_50] at h50
  have h51 := walkCompChunk_sound cop2310 lloFast 1500 76504 (8376, 5819489349586) c5Ck_51 (by decide) h50.1 (by rw [c5Chunk_51]) (by rw [c5Chunk_51])
  rw [c5Chunk_51] at h51
  have h52 := walkCompChunk_sound cop2310 lloFast 1500 78004 (8551, 5951660541891) c5Ck_52 (by decide) h51.1 (by rw [c5Chunk_52]) (by rw [c5Chunk_52])
  rw [c5Chunk_52] at h52
  have h53 := walkCompChunk_sound cop2310 lloFast 1500 79504 (8735, 6090867163976) c5Ck_53 (by decide) h52.1 (by rw [c5Chunk_53]) (by rw [c5Chunk_53])
  rw [c5Chunk_53] at h53
  have h54 := walkCompChunk_sound cop2310 lloFast 1500 81004 (8910, 6223486166450) c5Ck_54 (by decide) h53.1 (by rw [c5Chunk_54]) (by rw [c5Chunk_54])
  rw [c5Chunk_54] at h54
  have h55 := walkCompChunk_sound cop2310 lloFast 1500 82504 (9083, 6354806493034) c5Ck_55 (by decide) h54.1 (by rw [c5Chunk_55]) (by rw [c5Chunk_55])
  rw [c5Chunk_55] at h55
  have h56 := walkCompChunk_sound cop2310 lloFast 1500 84004 (9269, 6496222019056) c5Ck_56 (by decide) h55.1 (by rw [c5Chunk_56]) (by rw [c5Chunk_56])
  rw [c5Chunk_56] at h56
  have h57 := walkCompChunk_sound cop2310 lloFast 1500 85504 (9450, 6634052801145) c5Ck_57 (by decide) h56.1 (by rw [c5Chunk_57]) (by rw [c5Chunk_57])
  rw [c5Chunk_57] at h57
  have h58 := walkCompChunk_sound cop2310 lloFast 1500 87004 (9633, 6773622764038) c5Ck_58 (by decide) h57.1 (by rw [c5Chunk_58]) (by rw [c5Chunk_58])
  rw [c5Chunk_58] at h58
  have h59 := walkCompChunk_sound cop2310 lloFast 374 88504 (9817, 6914170571399) c5Ck_59 (by decide) h58.1 (by rw [c5Chunk_59]) (by rw [c5Chunk_59])
  rw [c5Chunk_59] at h59
  simp only [List.mem_append, or_assoc] at hmem
  rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31 | hm32 | hm33 | hm34 | hm35 | hm36 | hm37 | hm38 | hm39 | hm40 | hm41 | hm42 | hm43 | hm44 | hm45 | hm46 | hm47 | hm48 | hm49 | hm50 | hm51 | hm52 | hm53 | hm54 | hm55 | hm56 | hm57 | hm58 | hm59
  · exact (h0.2 _ hm0)
  · exact (h1.2 _ hm1)
  · exact (h2.2 _ hm2)
  · exact (h3.2 _ hm3)
  · exact (h4.2 _ hm4)
  · exact (h5.2 _ hm5)
  · exact (h6.2 _ hm6)
  · exact (h7.2 _ hm7)
  · exact (h8.2 _ hm8)
  · exact (h9.2 _ hm9)
  · exact (h10.2 _ hm10)
  · exact (h11.2 _ hm11)
  · exact (h12.2 _ hm12)
  · exact (h13.2 _ hm13)
  · exact (h14.2 _ hm14)
  · exact (h15.2 _ hm15)
  · exact (h16.2 _ hm16)
  · exact (h17.2 _ hm17)
  · exact (h18.2 _ hm18)
  · exact (h19.2 _ hm19)
  · exact (h20.2 _ hm20)
  · exact (h21.2 _ hm21)
  · exact (h22.2 _ hm22)
  · exact (h23.2 _ hm23)
  · exact (h24.2 _ hm24)
  · exact (h25.2 _ hm25)
  · exact (h26.2 _ hm26)
  · exact (h27.2 _ hm27)
  · exact (h28.2 _ hm28)
  · exact (h29.2 _ hm29)
  · exact (h30.2 _ hm30)
  · exact (h31.2 _ hm31)
  · exact (h32.2 _ hm32)
  · exact (h33.2 _ hm33)
  · exact (h34.2 _ hm34)
  · exact (h35.2 _ hm35)
  · exact (h36.2 _ hm36)
  · exact (h37.2 _ hm37)
  · exact (h38.2 _ hm38)
  · exact (h39.2 _ hm39)
  · exact (h40.2 _ hm40)
  · exact (h41.2 _ hm41)
  · exact (h42.2 _ hm42)
  · exact (h43.2 _ hm43)
  · exact (h44.2 _ hm44)
  · exact (h45.2 _ hm45)
  · exact (h46.2 _ hm46)
  · exact (h47.2 _ hm47)
  · exact (h48.2 _ hm48)
  · exact (h49.2 _ hm49)
  · exact (h50.2 _ hm50)
  · exact (h51.2 _ hm51)
  · exact (h52.2 _ hm52)
  · exact (h53.2 _ hm53)
  · exact (h54.2 _ hm54)
  · exact (h55.2 _ hm55)
  · exact (h56.2 _ hm56)
  · exact (h57.2 _ hm57)
  · exact (h58.2 _ hm58)
  · exact (h59.2 _ hm59)


end ConsecutiveComposites
