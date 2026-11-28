module

public import ConsecutiveComposites.Phase5SizeLogAndPrimes

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

# Phase-5 Pure-Kernel Pass-B `cop210` Rough-Composite Checkpoints (`Phase5SizeComp4.lean`)

100% pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only):
54 `cop210` rough-composite chunks covering `4..80,951` and `comp4CkTree_sound`.
-/

@[expose] public section

namespace ConsecutiveComposites

/-! ## 4. Pass B: 54 `cop210` Rough-Composite Chunks (`4..80951`) -/

private def c4Ck_0 : List (ℕ × ℕ × ℕ) := [
  (1343, 94, 41245573397), (1349, 95, 41729232331), (1357, 96, 42213288014),
  (1363, 97, 42697639727), (1369, 98, 43182286172), (1391, 100, 44153525296),
  (1397, 101, 44639530283), (1403, 102, 45125822844), (1411, 103, 45612496926),
  (1417, 104, 46099455733), (1469, 107, 47565745299)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_0 : walkCompChunk cop210 lloFast 4 1500 (0, 0) c4Ck_0 = (true, (108, 48056568373), []) := rfl

private def c4Ck_1 : List (ℕ × ℕ × ℕ) := [
  (1507, 109, 48547659134), (1513, 110, 49039016520), (1537, 113, 50515027733),
  (1577, 116, 51995719832), (1591, 117, 52490450245), (1643, 120, 53980542342),
  (1679, 124, 55970852109), (1703, 127, 57467390642), (1727, 130, 58967079016),
  (1751, 132, 59968938126), (1817, 138, 62984369806), (1837, 141, 64496548802),
  (1859, 145, 66516095355), (1909, 148, 68036120214), (1937, 152, 70066327079),
  (1963, 156, 72100682070), (2033, 160, 74141458151), (2071, 165, 76700886322),
  (2159, 172, 80298711769), (2173, 175, 81845336033), (2231, 182, 85461619939),
  (2323, 190, 89613623970), (2453, 201, 95356295111), (2501, 208, 99028861982),
  (2567, 216, 103237002201), (2629, 224, 107458887828), (2771, 234, 112764759559),
  (2867, 242, 117029255915), (2941, 252, 122380126322)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_1 : walkCompChunk cop210 lloFast 1504 1500 (108, 48056568373) c4Ck_1 = (true, (259, 126137230590), []) := rfl

private def c4Ck_2 : List (ℕ × ℕ × ℕ) := [
  (3043, 263, 128288367476), (3139, 276, 135301242817), (3263, 289, 142342440515),
  (3401, 303, 149964010320), (3551, 318, 158168720825), (3713, 334, 166970625000),
  (3817, 347, 174154823751), (3977, 364, 183590801908), (4181, 385, 195308889205),
  (4351, 404, 205966440657), (4499, 422, 216107011728)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_2 : walkCompChunk cop210 lloFast 3004 1500 (259, 126137230590) c4Ck_2 = (true, (422, 216107011728), []) := rfl

private def c4Ck_3 : List (ℕ × ℕ × ℕ) := [
  (4693, 443, 227992547203), (4849, 462, 238794576857)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_3 : walkCompChunk cop210 lloFast 4504 1500 (422, 216107011728) c4Ck_3 = (true, (592, 313812408978), []) := rfl

private def c4Ck_4 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_4 : walkCompChunk cop210 lloFast 6004 1500 (592, 313812408978) c4Ck_4 = (true, (768, 417975095662), []) := rfl

private def c4Ck_5 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_5 : walkCompChunk cop210 lloFast 7504 1500 (768, 417975095662) c4Ck_5 = (true, (943, 523882145126), []) := rfl

private def c4Ck_6 : List (ℕ × ℕ × ℕ) := [
  (9383, 988, 551441920035), (9389, 989, 552055747458), (9409, 991, 553283688002),
  (9449, 993, 554512084332), (9451, 994, 555126367829), (9469, 995, 555740764858),
  (9481, 996, 556355275227), (9487, 997, 556969785596), (9503, 999, 558198976092),
  (9509, 1000, 558813656123), (9517, 1001, 559428392612), (9529, 1003, 560658034772),
  (9553, 1004, 561273052836), (9557, 1005, 561888070900), (9563, 1007, 563118163202),
  (9571, 1008, 563733293566), (9577, 1009, 564348480009), (9581, 1010, 564963666452),
  (9593, 1012, 566194207392), (9607, 1014, 567424860257), (9637, 1016, 568655904095),
  (9647, 1018, 569887170901), (9671, 1020, 571118715829), (9673, 1021, 571734571600),
  (9683, 1022, 572350482849), (9701, 1024, 573582471595), (9707, 1026, 574814571067),
  (9727, 1028, 576046891716), (9761, 1031, 577896006870), (9773, 1033, 579128988871),
  (9797, 1034, 579745672021), (9799, 1035, 580362355171), (9827, 1038, 582212897354),
  (9841, 1039, 582829908621), (9853, 1041, 584063985685), (9881, 1043, 585298443887),
  (9889, 1044, 585915781674), (9899, 1046, 587150511514), (9911, 1047, 587767957789),
  (9913, 1048, 588385458242), (9917, 1049, 589002958695), (9937, 1050, 589620621421),
  (9959, 1053, 591473825527), (9971, 1054, 592091704007), (9977, 1055, 592709636318),
  (9983, 1057, 593945500940), (9997, 1059, 595181526880), (10019, 1062, 597035968443),
  (10043, 1066, 599509092976), (10057, 1069, 601364390928), (10081, 1071, 602601487384),
  (10097, 1072, 603220222011), (10117, 1074, 604457850667), (10121, 1075, 605076744612),
  (10147, 1078, 606933585389), (10153, 1079, 607552691173), (10189, 1082, 609410589313),
  (10219, 1086, 611888488833), (10231, 1088, 613127648813), (10261, 1091, 614986808281),
  (10279, 1093, 616226596833), (10307, 1095, 617466698529), (10309, 1096, 618086801513),
  (10349, 1099, 619947526630), (10363, 1102, 621808822929), (10397, 1107, 624911880750),
  (10411, 1109, 626153382828), (10439, 1112, 628015970999), (10469, 1115, 629879073543)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_6 : walkCompChunk cop210 lloFast 9004 1500 (943, 523882145126) c4Ck_6 = (true, (1119, 632363979900), []) := rfl

private def c4Ck_7 : List (ℕ × ℕ × ℕ) := [
  (10511, 1120, 632985372807), (10517, 1121, 633606816799), (10537, 1124, 635471352842),
  (10541, 1125, 636092949855), (10571, 1130, 639201443833), (10583, 1133, 641066946886),
  (10643, 1138, 644177570569), (10649, 1139, 644799877104), (10681, 1143, 647289707483),
  (10721, 1147, 649780241006), (10763, 1153, 653517643454), (10813, 1160, 657879998729),
  (10877, 1167, 662244537340), (10931, 1174, 666611841454), (10967, 1180, 670356866518),
  (11021, 1186, 674103750361), (11033, 1189, 675977655574), (11111, 1198, 681602333006),
  (11167, 1204, 685354453903), (11233, 1214, 691611719368), (11293, 1219, 694742167644),
  (11357, 1227, 699753470789), (11429, 1238, 706648409229), (11513, 1247, 712294226344),
  (11561, 1253, 716060267258), (11591, 1259, 719827516468), (11629, 1264, 722968102725),
  (11663, 1270, 726738034087), (11723, 1276, 730509620860), (11771, 1284, 735540754772),
  (11843, 1290, 739315951302), (11917, 1300, 745612344017), (11993, 1307, 750023066104)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_7 : walkCompChunk cop210 lloFast 10504 1500 (1119, 632363979900) c4Ck_7 = (true, (1309, 751283675980), []) := rfl

private def c4Ck_8 : List (ℕ × ℕ × ℕ) := [
  (12023, 1312, 753174881449), (12079, 1319, 757589180755), (12167, 1328, 763268311537),
  (12223, 1338, 769582367119), (12293, 1344, 773373047837), (12361, 1354, 779694545270),
  (12461, 1365, 786652994918), (12559, 1374, 792351041892), (12631, 1383, 798053238157),
  (12737, 1395, 805662138644), (12797, 1404, 811372631403), (12881, 1416, 818991538760),
  (13031, 1430, 827888704015), (13117, 1441, 834885295845), (13207, 1452, 841887207092),
  (13301, 1465, 850168130752), (13423, 1480, 859731295152)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_8 : walkCompChunk cop210 lloFast 12004 1500 (1309, 751283675980) c4Ck_8 = (true, (1490, 866111569031), []) := rfl

private def c4Ck_9 : List (ℕ × ℕ × ℕ) := [
  (13541, 1495, 869303139167), (13661, 1512, 880161000262), (13813, 1527, 889752130757),
  (13939, 1542, 899352403764), (14047, 1558, 909602367933), (14183, 1577, 921785573544),
  (14309, 1596, 933980590262), (14443, 1611, 943616615695), (14459, 1613, 944902221791),
  (14579, 1628, 954548323534), (14711, 1645, 965491118042), (14911, 1666, 979025602405)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_9 : walkCompChunk cop210 lloFast 13504 1500 (1490, 866111569031) c4Ck_9 = (true, (1678, 986766983665), []) := rfl

private def c4Ck_10 : List (ℕ × ℕ × ℕ) := [
  (15067, 1688, 993221416612), (15223, 1707, 1005494688643), (15389, 1723, 1015841310734),
  (15517, 1739, 1026198125755), (15691, 1759, 1039156071906), (15853, 1780, 1052778071957),
  (16013, 1800, 1065765474630), (16157, 1818, 1077465350280), (16309, 1839, 1091128077748),
  (16501, 1863, 1106758610635)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_10 : walkCompChunk cop210 lloFast 15004 1500 (1678, 986766983665) c4Ck_10 = (true, (1863, 1106758610635), []) := rfl

private def c4Ck_11 : List (ℕ × ℕ × ℕ) := [
  (16669, 1886, 1121754514976), (16847, 1911, 1138073185113), (17009, 1931, 1151141265386),
  (17201, 1955, 1166840249416), (17399, 1979, 1182556028133), (17603, 2003, 1198291127694),
  (17803, 2030, 1216013542411)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_11 : walkCompChunk cop210 lloFast 16504 1500 (1863, 1106758610635) c4Ck_11 = (true, (2054, 1231784207572), []) := rfl

private def c4Ck_12 : List (ℕ × ℕ × ℕ) := [
  (18007, 2055, 1232441747804), (18227, 2081, 1249548070479), (18449, 2107, 1266676019810),
  (18643, 2134, 1284483655405), (18841, 2163, 1303630235365), (19043, 2193, 1323457909643),
  (19279, 2224, 1343970458805)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_12 : walkCompChunk cop210 lloFast 18004 1500 (2054, 1231784207572) c4Ck_12 = (true, (2248, 1359868988992), []) := rfl

private def c4Ck_13 : List (ℕ × ℕ × ℕ) := [
  (19519, 2252, 1362520688228), (19757, 2283, 1383085172606), (20033, 2317, 1405668376438),
  (20281, 2348, 1426287629769), (20537, 2380, 1447598334782), (20779, 2413, 1469600663459)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_13 : walkCompChunk cop210 lloFast 19504 1500 (2248, 1359868988992) c4Ck_13 = (true, (2443, 1489625679657), []) := rfl

private def c4Ck_14 : List (ℕ × ℕ × ℕ) := [
  (21053, 2449, 1493633645707), (21353, 2487, 1519037626496), (21631, 2519, 1540458014623),
  (21901, 2554, 1563917319545), (22201, 2589, 1587406672807), (22471, 2627, 1612942490176)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_14 : walkCompChunk cop210 lloFast 21004 1500 (2443, 1489625679657) c4Ck_14 = (true, (2631, 1615632351600), []) := rfl

private def c4Ck_15 : List (ℕ × ℕ × ℕ) := [
  (22801, 2668, 1640530764332), (23137, 2710, 1668832901617), (23437, 2751, 1696500412210),
  (23749, 2791, 1723526839413)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_15 : walkCompChunk cop210 lloFast 22504 1500 (2631, 1615632351600) c4Ck_15 = (true, (2821, 1743821598839), []) := rfl

private def c4Ck_16 : List (ℕ × ℕ × ℕ) := [
  (24067, 2828, 1748560085240), (24401, 2873, 1779048959621), (24707, 2915, 1807540373637),
  (25007, 2957, 1836065257480), (25297, 2997, 1863264395764)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_16 : walkCompChunk cop210 lloFast 24004 1500 (2821, 1743821598839) c4Ck_16 = (true, (3022, 1880280822030), []) := rfl

private def c4Ck_17 : List (ℕ × ℕ × ℕ) := [
  (25597, 3036, 1889814908689), (25973, 3083, 1921852552393), (26353, 3132, 1955300508977),
  (26659, 3176, 1985375425579)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_17 : walkCompChunk cop210 lloFast 25504 1500 (3022, 1880280822030) c4Ck_17 = (true, (3214, 2011380799598), []) := rfl

private def c4Ck_18 : List (ℕ × ℕ × ℕ) := [
  (27079, 3224, 2018229023698), (27379, 3269, 2049068100139), (27679, 3312, 2078568297533),
  (28093, 3360, 2111540847317), (28423, 3409, 2145242774721)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_18 : walkCompChunk cop210 lloFast 27004 1500 (3214, 2011380799598) c4Ck_18 = (true, (3418, 2151437422819), []) := rfl

private def c4Ck_19 : List (ℕ × ℕ × ℕ) := [
  (28877, 3460, 2180368386705), (29263, 3513, 2216921678457), (29639, 3562, 2250760031884),
  (29999, 3615, 2287404108179)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_19 : walkCompChunk cop210 lloFast 28504 1500 (3418, 2151437422819) c4Ck_19 = (true, (3616, 2288095924858), []) := rfl

private def c4Ck_20 : List (ℕ × ℕ × ℕ) := [
  (30377, 3664, 2321323046552), (30739, 3715, 2356667561518), (31163, 3770, 2394831929029)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_20 : walkCompChunk cop210 lloFast 30004 1500 (3616, 2288095924858) c4Ck_20 = (true, (3815, 2426096477798), []) := rfl

private def c4Ck_21 : List (ℕ × ℕ × ℕ) := [
  (31589, 3825, 2433048353566), (31993, 3885, 2474791177179), (32513, 3946, 2517287633044),
  (32903, 3999, 2554261449843)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_21 : walkCompChunk cop210 lloFast 31504 1500 (3815, 2426096477798) c4Ck_21 = (true, (4009, 2561242296253), []) := rfl

private def c4Ck_22 : List (ℕ × ℕ × ℕ) := [
  (33293, 4050, 2589881485887), (33781, 4107, 2629740614428), (34199, 4167, 2671751718439)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_22 : walkCompChunk cop210 lloFast 33004 1500 (4009, 2561242296253) c4Ck_22 = (true, (4204, 2697684374651), []) := rfl

private def c4Ck_23 : List (ℕ × ℕ × ℕ) := [
  (34697, 4229, 2715218798665), (35137, 4289, 2757337510681), (35611, 4351, 2800913392632)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_23 : walkCompChunk cop210 lloFast 34504 1500 (4204, 2697684374651) c4Ck_23 = (true, (4408, 2841020244700), []) := rfl

private def c4Ck_24 : List (ℕ × ℕ × ℕ) := [
  (36031, 4411, 2843132414353), (36461, 4473, 2886811004421), (37001, 4538, 2932661448032),
  (37477, 4604, 2979277824650)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_24 : walkCompChunk cop210 lloFast 36004 1500 (4408, 2841020244700) c4Ck_24 = (true, (4606, 2980691315764), []) := rfl

private def c4Ck_25 : List (ℕ × ℕ × ℕ) := [
  (37943, 4667, 3023830868961), (38383, 4725, 3064891096175), (38827, 4788, 3109538534661)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_25 : walkCompChunk cop210 lloFast 37504 1500 (4606, 2980691315764) c4Ck_25 = (true, (4811, 3125851545300), []) := rfl

private def c4Ck_26 : List (ℕ × ℕ × ℕ) := [
  (39337, 4855, 3157078206922), (39833, 4922, 3204675604094), (40309, 4987, 3250906556615)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_26 : walkCompChunk cop210 lloFast 39004 1500 (4811, 3125851545300) c4Ck_26 = (true, (5015, 3270836038342), []) := rfl

private def c4Ck_27 : List (ℕ × ℕ × ℕ) := [
  (40757, 5053, 3297898140205), (41273, 5116, 3342803198161), (41743, 5179, 3387757877769)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_27 : walkCompChunk cop210 lloFast 40504 1500 (5015, 3270836038342) c4Ck_27 = (true, (5212, 3411325109307), []) := rfl

private def c4Ck_28 : List (ℕ × ℕ × ℕ) := [
  (42271, 5248, 3437050702200), (42803, 5311, 3482110788795), (43259, 5377, 3529368094253)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_28 : walkCompChunk cop210 lloFast 42004 1500 (5212, 3411325109307) c4Ck_28 = (true, (5413, 3555163965562), []) := rfl

private def c4Ck_29 : List (ℕ × ℕ × ℕ) := [
  (43741, 5447, 3579539350058), (44287, 5515, 3628329416804), (44747, 5581, 3675734298298)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_29 : walkCompChunk cop210 lloFast 43504 1500 (5413, 3555163965562) c4Ck_29 = (true, (5615, 3700174341583), []) := rfl

private def c4Ck_30 : List (ℕ × ℕ × ℕ) := [
  (45229, 5650, 3725345813205), (45761, 5723, 3777888073610), (46259, 5794, 3829043824423)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_30 : walkCompChunk cop210 lloFast 45004 1500 (5615, 3700174341583) c4Ck_30 = (true, (5826, 3852116880727), []) := rfl

private def c4Ck_31 : List (ℕ × ℕ × ℕ) := [
  (46813, 5868, 3882417404915), (47333, 5943, 3936569805595), (47909, 6018, 3990781303437)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_31 : walkCompChunk cop210 lloFast 46504 1500 (5826, 3852116880727) c4Ck_31 = (true, (6029, 3998737412309), []) := rfl

private def c4Ck_32 : List (ℕ × ℕ × ℕ) := [
  (48451, 6095, 4046498435695), (49039, 6172, 4102275919766)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_32 : walkCompChunk cop210 lloFast 48004 1500 (6029, 3998737412309) c4Ck_32 = (true, (6232, 4145781539087), []) := rfl

private def c4Ck_33 : List (ℕ × ℕ × ℕ) := [
  (49649, 6253, 4161017305988), (50297, 6338, 4222731287160), (50899, 6425, 4285970293704)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_33 : walkCompChunk cop210 lloFast 49504 1500 (6232, 4145781539087) c4Ck_33 = (true, (6438, 4295425771293), []) := rfl

private def c4Ck_34 : List (ℕ × ℕ × ℕ) := [
  (51557, 6512, 4349279580413), (52193, 6597, 4411207073108)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_34 : walkCompChunk cop210 lloFast 51004 1500 (6438, 4295425771293) c4Ck_34 = (true, (6644, 4445478038488), []) := rfl

private def c4Ck_35 : List (ℕ × ℕ × ℕ) := [
  (52789, 6682, 4473200916936), (53461, 6772, 4538914534529)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_35 : walkCompChunk cop210 lloFast 52504 1500 (6644, 4445478038488) c4Ck_35 = (true, (6846, 4593001199151), []) := rfl

private def c4Ck_36 : List (ℕ × ℕ × ℕ) := [
  (54097, 6860, 4603239441019)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_36 : walkCompChunk cop210 lloFast 54004 1500 (6846, 4593001199151) c4Ck_36 = (true, (7057, 4747491087393), []) := rfl

private def c4Ck_37 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_37 : walkCompChunk cop210 lloFast 55504 1500 (7057, 4747491087393) c4Ck_37 = (true, (7250, 4889147429385), []) := rfl

private def c4Ck_38 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_38 : walkCompChunk cop210 lloFast 57004 1500 (7250, 4889147429385) c4Ck_38 = (true, (7453, 5038503271752), []) := rfl

private def c4Ck_39 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_39 : walkCompChunk cop210 lloFast 58504 1500 (7453, 5038503271752) c4Ck_39 = (true, (7661, 5191898326160), []) := rfl

private def c4Ck_40 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_40 : walkCompChunk cop210 lloFast 60004 1500 (7661, 5191898326160) c4Ck_40 = (true, (7875, 5350078491811), []) := rfl

private def c4Ck_41 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_41 : walkCompChunk cop210 lloFast 61504 1500 (7875, 5350078491811) c4Ck_41 = (true, (8084, 5504905342737), []) := rfl

private def c4Ck_42 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_42 : walkCompChunk cop210 lloFast 63004 1500 (8084, 5504905342737) c4Ck_42 = (true, (8294, 5660809820400), []) := rfl

private def c4Ck_43 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_43 : walkCompChunk cop210 lloFast 64504 1500 (8294, 5660809820400) c4Ck_43 = (true, (8499, 5813315176607), []) := rfl

private def c4Ck_44 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_44 : walkCompChunk cop210 lloFast 66004 1500 (8499, 5813315176607) c4Ck_44 = (true, (8707, 5968366007727), []) := rfl

private def c4Ck_45 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_45 : walkCompChunk cop210 lloFast 67504 1500 (8707, 5968366007727) c4Ck_45 = (true, (8920, 6127468719315), []) := rfl

private def c4Ck_46 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_46 : walkCompChunk cop210 lloFast 69004 1500 (8920, 6127468719315) c4Ck_46 = (true, (9132, 6286128735002), []) := rfl

private def c4Ck_47 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_47 : walkCompChunk cop210 lloFast 70504 1500 (9132, 6286128735002) c4Ck_47 = (true, (9333, 6436844533841), []) := rfl

private def c4Ck_48 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_48 : walkCompChunk cop210 lloFast 72004 1500 (9333, 6436844533841) c4Ck_48 = (true, (9547, 6597612614320), []) := rfl

private def c4Ck_49 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_49 : walkCompChunk cop210 lloFast 73504 1500 (9547, 6597612614320) c4Ck_49 = (true, (9754, 6753404353968), []) := rfl

private def c4Ck_50 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_50 : walkCompChunk cop210 lloFast 75004 1500 (9754, 6753404353968) c4Ck_50 = (true, (9965, 6912490747736), []) := rfl

private def c4Ck_51 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_51 : walkCompChunk cop210 lloFast 76504 1500 (9965, 6912490747736) c4Ck_51 = (true, (10170, 7067319606877), []) := rfl

private def c4Ck_52 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_52 : walkCompChunk cop210 lloFast 78004 1500 (10170, 7067319606877) c4Ck_52 = (true, (10386, 7230735578252), []) := rfl

private def c4Ck_53 : List (ℕ × ℕ × ℕ) := [
  (80951, 10584, 7380779872929)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem c4Chunk_53 : walkCompChunk cop210 lloFast 79504 1448 (10386, 7230735578252) c4Ck_53 = (true, (10584, 7380779872929), []) := rfl

def comp4CkSub_0 : KvTree (ℕ × ℕ) :=
  (.node 1703 (127, 57467390642) (.node 1417 (104, 46099455733) (.node 1369 (98, 43182286172) (.node 1357 (96, 42213288014) (.node 1349 (95, 41729232331) (.node 1343 (94, 41245573397) .nil .nil) .nil) (.node 1363 (97, 42697639727) .nil .nil)) (.node 1403 (102, 45125822844) (.node 1397 (101, 44639530283) (.node 1391 (100, 44153525296) .nil .nil) .nil) (.node 1411 (103, 45612496926) .nil .nil))) (.node 1577 (116, 51995719832) (.node 1513 (110, 49039016520) (.node 1507 (109, 48547659134) (.node 1469 (107, 47565745299) .nil .nil) .nil) (.node 1537 (113, 50515027733) .nil .nil)) (.node 1643 (120, 53980542342) (.node 1591 (117, 52490450245) .nil .nil) (.node 1679 (124, 55970852109) .nil .nil)))) (.node 2033 (160, 74141458151) (.node 1859 (145, 66516095355) (.node 1817 (138, 62984369806) (.node 1751 (132, 59968938126) (.node 1727 (130, 58967079016) .nil .nil) .nil) (.node 1837 (141, 64496548802) .nil .nil)) (.node 1937 (152, 70066327079) (.node 1909 (148, 68036120214) .nil .nil) (.node 1963 (156, 72100682070) .nil .nil))) (.node 2323 (190, 89613623970) (.node 2173 (175, 81845336033) (.node 2159 (172, 80298711769) (.node 2071 (165, 76700886322) .nil .nil) .nil) (.node 2231 (182, 85461619939) .nil .nil)) (.node 2501 (208, 99028861982) (.node 2453 (201, 95356295111) .nil .nil) (.node 2567 (216, 103237002201) .nil .nil)))))

def comp4CkSub_1 : KvTree (ℕ × ℕ) :=
  (.node 9389 (989, 552055747458) (.node 3713 (334, 166970625000) (.node 3139 (276, 135301242817) (.node 2941 (252, 122380126322) (.node 2867 (242, 117029255915) (.node 2771 (234, 112764759559) .nil .nil) .nil) (.node 3043 (263, 128288367476) .nil .nil)) (.node 3401 (303, 149964010320) (.node 3263 (289, 142342440515) .nil .nil) (.node 3551 (318, 158168720825) .nil .nil))) (.node 4499 (422, 216107011728) (.node 4181 (385, 195308889205) (.node 3977 (364, 183590801908) (.node 3817 (347, 174154823751) .nil .nil) .nil) (.node 4351 (404, 205966440657) .nil .nil)) (.node 4849 (462, 238794576857) (.node 4693 (443, 227992547203) .nil .nil) (.node 9383 (988, 551441920035) .nil .nil)))) (.node 9517 (1001, 559428392612) (.node 9481 (996, 556355275227) (.node 9451 (994, 555126367829) (.node 9449 (993, 554512084332) (.node 9409 (991, 553283688002) .nil .nil) .nil) (.node 9469 (995, 555740764858) .nil .nil)) (.node 9503 (999, 558198976092) (.node 9487 (997, 556969785596) .nil .nil) (.node 9509 (1000, 558813656123) .nil .nil))) (.node 9571 (1008, 563733293566) (.node 9557 (1005, 561888070900) (.node 9553 (1004, 561273052836) (.node 9529 (1003, 560658034772) .nil .nil) .nil) (.node 9563 (1007, 563118163202) .nil .nil)) (.node 9581 (1010, 564963666452) (.node 9577 (1009, 564348480009) .nil .nil) (.node 9593 (1012, 566194207392) .nil .nil)))))

def comp4CkSub_2 : KvTree (ℕ × ℕ) :=
  (.node 9911 (1047, 587767957789) (.node 9773 (1033, 579128988871) (.node 9683 (1022, 572350482849) (.node 9671 (1020, 571118715829) (.node 9647 (1018, 569887170901) (.node 9637 (1016, 568655904095) .nil .nil) .nil) (.node 9673 (1021, 571734571600) .nil .nil)) (.node 9727 (1028, 576046891716) (.node 9707 (1026, 574814571067) (.node 9701 (1024, 573582471595) .nil .nil) .nil) (.node 9761 (1031, 577896006870) .nil .nil))) (.node 9853 (1041, 584063985685) (.node 9827 (1038, 582212897354) (.node 9799 (1035, 580362355171) (.node 9797 (1034, 579745672021) .nil .nil) .nil) (.node 9841 (1039, 582829908621) .nil .nil)) (.node 9889 (1044, 585915781674) (.node 9881 (1043, 585298443887) .nil .nil) (.node 9899 (1046, 587150511514) .nil .nil)))) (.node 10019 (1062, 597035968443) (.node 9971 (1054, 592091704007) (.node 9937 (1050, 589620621421) (.node 9917 (1049, 589002958695) (.node 9913 (1048, 588385458242) .nil .nil) .nil) (.node 9959 (1053, 591473825527) .nil .nil)) (.node 9983 (1057, 593945500940) (.node 9977 (1055, 592709636318) .nil .nil) (.node 9997 (1059, 595181526880) .nil .nil))) (.node 10117 (1074, 604457850667) (.node 10081 (1071, 602601487384) (.node 10057 (1069, 601364390928) (.node 10043 (1066, 599509092976) .nil .nil) .nil) (.node 10097 (1072, 603220222011) .nil .nil)) (.node 10147 (1078, 606933585389) (.node 10121 (1075, 605076744612) .nil .nil) (.node 10153 (1079, 607552691173) .nil .nil)))))

def comp4CkSub_3 : KvTree (ℕ × ℕ) :=
  (.node 10583 (1133, 641066946886) (.node 10397 (1107, 624911880750) (.node 10307 (1095, 617466698529) (.node 10261 (1091, 614986808281) (.node 10231 (1088, 613127648813) (.node 10219 (1086, 611888488833) .nil .nil) .nil) (.node 10279 (1093, 616226596833) .nil .nil)) (.node 10349 (1099, 619947526630) (.node 10309 (1096, 618086801513) .nil .nil) (.node 10363 (1102, 621808822929) .nil .nil))) (.node 10517 (1121, 633606816799) (.node 10469 (1115, 629879073543) (.node 10439 (1112, 628015970999) (.node 10411 (1109, 626153382828) .nil .nil) .nil) (.node 10511 (1120, 632985372807) .nil .nil)) (.node 10541 (1125, 636092949855) (.node 10537 (1124, 635471352842) .nil .nil) (.node 10571 (1130, 639201443833) .nil .nil)))) (.node 10967 (1180, 670356866518) (.node 10763 (1153, 653517643454) (.node 10681 (1143, 647289707483) (.node 10649 (1139, 644799877104) (.node 10643 (1138, 644177570569) .nil .nil) .nil) (.node 10721 (1147, 649780241006) .nil .nil)) (.node 10877 (1167, 662244537340) (.node 10813 (1160, 657879998729) .nil .nil) (.node 10931 (1174, 666611841454) .nil .nil))) (.node 11233 (1214, 691611719368) (.node 11111 (1198, 681602333006) (.node 11033 (1189, 675977655574) (.node 11021 (1186, 674103750361) .nil .nil) .nil) (.node 11167 (1204, 685354453903) .nil .nil)) (.node 11357 (1227, 699753470789) (.node 11293 (1219, 694742167644) .nil .nil) (.node 11429 (1238, 706648409229) .nil .nil)))))

def comp4CkSub_4 : KvTree (ℕ × ℕ) :=
  (.node 12737 (1395, 805662138644) (.node 12023 (1312, 753174881449) (.node 11723 (1276, 730509620860) (.node 11629 (1264, 722968102725) (.node 11591 (1259, 719827516468) (.node 11561 (1253, 716060267258) .nil .nil) .nil) (.node 11663 (1270, 726738034087) .nil .nil)) (.node 11917 (1300, 745612344017) (.node 11843 (1290, 739315951302) (.node 11771 (1284, 735540754772) .nil .nil) .nil) (.node 11993 (1307, 750023066104) .nil .nil))) (.node 12361 (1354, 779694545270) (.node 12223 (1338, 769582367119) (.node 12167 (1328, 763268311537) (.node 12079 (1319, 757589180755) .nil .nil) .nil) (.node 12293 (1344, 773373047837) .nil .nil)) (.node 12559 (1374, 792351041892) (.node 12461 (1365, 786652994918) .nil .nil) (.node 12631 (1383, 798053238157) .nil .nil)))) (.node 13661 (1512, 880161000262) (.node 13207 (1452, 841887207092) (.node 13031 (1430, 827888704015) (.node 12881 (1416, 818991538760) (.node 12797 (1404, 811372631403) .nil .nil) .nil) (.node 13117 (1441, 834885295845) .nil .nil)) (.node 13423 (1480, 859731295152) (.node 13301 (1465, 850168130752) .nil .nil) (.node 13541 (1495, 869303139167) .nil .nil))) (.node 14309 (1596, 933980590262) (.node 14047 (1558, 909602367933) (.node 13939 (1542, 899352403764) (.node 13813 (1527, 889752130757) .nil .nil) .nil) (.node 14183 (1577, 921785573544) .nil .nil)) (.node 14459 (1613, 944902221791) (.node 14443 (1611, 943616615695) .nil .nil) (.node 14579 (1628, 954548323534) .nil .nil)))))

def comp4CkSub_5 : KvTree (ℕ × ℕ) :=
  (.node 17803 (2030, 1216013542411) (.node 16157 (1818, 1077465350280) (.node 15517 (1739, 1026198125755) (.node 15223 (1707, 1005494688643) (.node 15067 (1688, 993221416612) (.node 14911 (1666, 979025602405) .nil .nil) .nil) (.node 15389 (1723, 1015841310734) .nil .nil)) (.node 15853 (1780, 1052778071957) (.node 15691 (1759, 1039156071906) .nil .nil) (.node 16013 (1800, 1065765474630) .nil .nil))) (.node 17009 (1931, 1151141265386) (.node 16669 (1886, 1121754514976) (.node 16501 (1863, 1106758610635) (.node 16309 (1839, 1091128077748) .nil .nil) .nil) (.node 16847 (1911, 1138073185113) .nil .nil)) (.node 17399 (1979, 1182556028133) (.node 17201 (1955, 1166840249416) .nil .nil) (.node 17603 (2003, 1198291127694) .nil .nil)))) (.node 19757 (2283, 1383085172606) (.node 18841 (2163, 1303630235365) (.node 18449 (2107, 1266676019810) (.node 18227 (2081, 1249548070479) (.node 18007 (2055, 1232441747804) .nil .nil) .nil) (.node 18643 (2134, 1284483655405) .nil .nil)) (.node 19279 (2224, 1343970458805) (.node 19043 (2193, 1323457909643) .nil .nil) (.node 19519 (2252, 1362520688228) .nil .nil))) (.node 21053 (2449, 1493633645707) (.node 20537 (2380, 1447598334782) (.node 20281 (2348, 1426287629769) (.node 20033 (2317, 1405668376438) .nil .nil) .nil) (.node 20779 (2413, 1469600663459) .nil .nil)) (.node 21631 (2519, 1540458014623) (.node 21353 (2487, 1519037626496) .nil .nil) (.node 21901 (2554, 1563917319545) .nil .nil)))))

def comp4CkSub_6 : KvTree (ℕ × ℕ) :=
  (.node 28423 (3409, 2145242774721) (.node 25297 (2997, 1863264395764) (.node 23749 (2791, 1723526839413) (.node 23137 (2710, 1668832901617) (.node 22801 (2668, 1640530764332) (.node 22471 (2627, 1612942490176) .nil .nil) .nil) (.node 23437 (2751, 1696500412210) .nil .nil)) (.node 24707 (2915, 1807540373637) (.node 24401 (2873, 1779048959621) (.node 24067 (2828, 1748560085240) .nil .nil) .nil) (.node 25007 (2957, 1836065257480) .nil .nil))) (.node 27079 (3224, 2018229023698) (.node 26353 (3132, 1955300508977) (.node 25973 (3083, 1921852552393) (.node 25597 (3036, 1889814908689) .nil .nil) .nil) (.node 26659 (3176, 1985375425579) .nil .nil)) (.node 27679 (3312, 2078568297533) (.node 27379 (3269, 2049068100139) .nil .nil) (.node 28093 (3360, 2111540847317) .nil .nil)))) (.node 31993 (3885, 2474791177179) (.node 30377 (3664, 2321323046552) (.node 29639 (3562, 2250760031884) (.node 29263 (3513, 2216921678457) (.node 28877 (3460, 2180368386705) .nil .nil) .nil) (.node 29999 (3615, 2287404108179) .nil .nil)) (.node 31163 (3770, 2394831929029) (.node 30739 (3715, 2356667561518) .nil .nil) (.node 31589 (3825, 2433048353566) .nil .nil))) (.node 34199 (4167, 2671751718439) (.node 33293 (4050, 2589881485887) (.node 32903 (3999, 2554261449843) (.node 32513 (3946, 2517287633044) .nil .nil) .nil) (.node 33781 (4107, 2629740614428) .nil .nil)) (.node 35137 (4289, 2757337510681) (.node 34697 (4229, 2715218798665) .nil .nil) (.node 35611 (4351, 2800913392632) .nil .nil)))))

def comp4CkSub_7 : KvTree (ℕ × ℕ) :=
  (.node 44747 (5581, 3675734298298) (.node 40309 (4987, 3250906556615) (.node 38383 (4725, 3064891096175) (.node 37477 (4604, 2979277824650) (.node 37001 (4538, 2932661448032) (.node 36461 (4473, 2886811004421) .nil .nil) .nil) (.node 37943 (4667, 3023830868961) .nil .nil)) (.node 39337 (4855, 3157078206922) (.node 38827 (4788, 3109538534661) .nil .nil) (.node 39833 (4922, 3204675604094) .nil .nil))) (.node 42803 (5311, 3482110788795) (.node 41743 (5179, 3387757877769) (.node 41273 (5116, 3342803198161) (.node 40757 (5053, 3297898140205) .nil .nil) .nil) (.node 42271 (5248, 3437050702200) .nil .nil)) (.node 43741 (5447, 3579539350058) (.node 43259 (5377, 3529368094253) .nil .nil) (.node 44287 (5515, 3628329416804) .nil .nil)))) (.node 49649 (6253, 4161017305988) (.node 47333 (5943, 3936569805595) (.node 46259 (5794, 3829043824423) (.node 45761 (5723, 3777888073610) (.node 45229 (5650, 3725345813205) .nil .nil) .nil) (.node 46813 (5868, 3882417404915) .nil .nil)) (.node 48451 (6095, 4046498435695) (.node 47909 (6018, 3990781303437) .nil .nil) (.node 49039 (6172, 4102275919766) .nil .nil))) (.node 52789 (6682, 4473200916936) (.node 51557 (6512, 4349279580413) (.node 50899 (6425, 4285970293704) (.node 50297 (6338, 4222731287160) .nil .nil) .nil) (.node 52193 (6597, 4411207073108) .nil .nil)) (.node 54097 (6860, 4603239441019) (.node 53461 (6772, 4538914534529) .nil .nil) (.node 80951 (10584, 7380779872929) .nil .nil)))))

def comp4CkTree : KvTree (ℕ × ℕ) :=
  (.node 11513 (1247, 712294226344) (.node 9607 (1014, 567424860257) (.node 2629 (224, 107458887828) comp4CkSub_0 comp4CkSub_1) (.node 10189 (1082, 609410589313) comp4CkSub_2 comp4CkSub_3)) (.node 22201 (2589, 1587406672807) (.node 14711 (1645, 965491118042) comp4CkSub_4 comp4CkSub_5) (.node 36031 (4411, 2843132414353) comp4CkSub_6 comp4CkSub_7)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem comp4CkTree_toList : comp4CkTree.toList = c4Ck_0 ++ c4Ck_1 ++ c4Ck_2 ++ c4Ck_3 ++ c4Ck_4 ++ c4Ck_5 ++ c4Ck_6 ++ c4Ck_7 ++ c4Ck_8 ++ c4Ck_9 ++ c4Ck_10 ++ c4Ck_11 ++ c4Ck_12 ++ c4Ck_13 ++ c4Ck_14 ++ c4Ck_15 ++ c4Ck_16 ++ c4Ck_17 ++ c4Ck_18 ++ c4Ck_19 ++ c4Ck_20 ++ c4Ck_21 ++ c4Ck_22 ++ c4Ck_23 ++ c4Ck_24 ++ c4Ck_25 ++ c4Ck_26 ++ c4Ck_27 ++ c4Ck_28 ++ c4Ck_29 ++ c4Ck_30 ++ c4Ck_31 ++ c4Ck_32 ++ c4Ck_33 ++ c4Ck_34 ++ c4Ck_35 ++ c4Ck_36 ++ c4Ck_37 ++ c4Ck_38 ++ c4Ck_39 ++ c4Ck_40 ++ c4Ck_41 ++ c4Ck_42 ++ c4Ck_43 ++ c4Ck_44 ++ c4Ck_45 ++ c4Ck_46 ++ c4Ck_47 ++ c4Ck_48 ++ c4Ck_49 ++ c4Ck_50 ++ c4Ck_51 ++ c4Ck_52 ++ c4Ck_53 := rfl

private theorem comp4Spec_three :
    (0, 0) = (compSpecCnt cop210 3, compSpecSum cop210 lloFast 3) := by
  simp [compSpecCnt, compSpecSum, compSpecSet]

set_option maxHeartbeats 1600000 in
theorem comp4CkTree_sound {n cnt slo : ℕ}
    (h : comp4CkTree.find n = some (cnt, slo)) :
    (cnt, slo) = (compSpecCnt cop210 n, compSpecSum cop210 lloFast n) := by
  have hmem := KvTree.mem_toList_of_find h
  rw [comp4CkTree_toList] at hmem

  have h0 := walkCompChunk_sound cop210 lloFast 1500 4 (0, 0) c4Ck_0 (by decide) comp4Spec_three (by rw [c4Chunk_0]) (by rw [c4Chunk_0])
  rw [c4Chunk_0] at h0
  have h1 := walkCompChunk_sound cop210 lloFast 1500 1504 (108, 48056568373) c4Ck_1 (by decide) h0.1 (by rw [c4Chunk_1]) (by rw [c4Chunk_1])
  rw [c4Chunk_1] at h1
  have h2 := walkCompChunk_sound cop210 lloFast 1500 3004 (259, 126137230590) c4Ck_2 (by decide) h1.1 (by rw [c4Chunk_2]) (by rw [c4Chunk_2])
  rw [c4Chunk_2] at h2
  have h3 := walkCompChunk_sound cop210 lloFast 1500 4504 (422, 216107011728) c4Ck_3 (by decide) h2.1 (by rw [c4Chunk_3]) (by rw [c4Chunk_3])
  rw [c4Chunk_3] at h3
  have h4 := walkCompChunk_sound cop210 lloFast 1500 6004 (592, 313812408978) c4Ck_4 (by decide) h3.1 (by rw [c4Chunk_4]) (by rw [c4Chunk_4])
  rw [c4Chunk_4] at h4
  have h5 := walkCompChunk_sound cop210 lloFast 1500 7504 (768, 417975095662) c4Ck_5 (by decide) h4.1 (by rw [c4Chunk_5]) (by rw [c4Chunk_5])
  rw [c4Chunk_5] at h5
  have h6 := walkCompChunk_sound cop210 lloFast 1500 9004 (943, 523882145126) c4Ck_6 (by decide) h5.1 (by rw [c4Chunk_6]) (by rw [c4Chunk_6])
  rw [c4Chunk_6] at h6
  have h7 := walkCompChunk_sound cop210 lloFast 1500 10504 (1119, 632363979900) c4Ck_7 (by decide) h6.1 (by rw [c4Chunk_7]) (by rw [c4Chunk_7])
  rw [c4Chunk_7] at h7
  have h8 := walkCompChunk_sound cop210 lloFast 1500 12004 (1309, 751283675980) c4Ck_8 (by decide) h7.1 (by rw [c4Chunk_8]) (by rw [c4Chunk_8])
  rw [c4Chunk_8] at h8
  have h9 := walkCompChunk_sound cop210 lloFast 1500 13504 (1490, 866111569031) c4Ck_9 (by decide) h8.1 (by rw [c4Chunk_9]) (by rw [c4Chunk_9])
  rw [c4Chunk_9] at h9
  have h10 := walkCompChunk_sound cop210 lloFast 1500 15004 (1678, 986766983665) c4Ck_10 (by decide) h9.1 (by rw [c4Chunk_10]) (by rw [c4Chunk_10])
  rw [c4Chunk_10] at h10
  have h11 := walkCompChunk_sound cop210 lloFast 1500 16504 (1863, 1106758610635) c4Ck_11 (by decide) h10.1 (by rw [c4Chunk_11]) (by rw [c4Chunk_11])
  rw [c4Chunk_11] at h11
  have h12 := walkCompChunk_sound cop210 lloFast 1500 18004 (2054, 1231784207572) c4Ck_12 (by decide) h11.1 (by rw [c4Chunk_12]) (by rw [c4Chunk_12])
  rw [c4Chunk_12] at h12
  have h13 := walkCompChunk_sound cop210 lloFast 1500 19504 (2248, 1359868988992) c4Ck_13 (by decide) h12.1 (by rw [c4Chunk_13]) (by rw [c4Chunk_13])
  rw [c4Chunk_13] at h13
  have h14 := walkCompChunk_sound cop210 lloFast 1500 21004 (2443, 1489625679657) c4Ck_14 (by decide) h13.1 (by rw [c4Chunk_14]) (by rw [c4Chunk_14])
  rw [c4Chunk_14] at h14
  have h15 := walkCompChunk_sound cop210 lloFast 1500 22504 (2631, 1615632351600) c4Ck_15 (by decide) h14.1 (by rw [c4Chunk_15]) (by rw [c4Chunk_15])
  rw [c4Chunk_15] at h15
  have h16 := walkCompChunk_sound cop210 lloFast 1500 24004 (2821, 1743821598839) c4Ck_16 (by decide) h15.1 (by rw [c4Chunk_16]) (by rw [c4Chunk_16])
  rw [c4Chunk_16] at h16
  have h17 := walkCompChunk_sound cop210 lloFast 1500 25504 (3022, 1880280822030) c4Ck_17 (by decide) h16.1 (by rw [c4Chunk_17]) (by rw [c4Chunk_17])
  rw [c4Chunk_17] at h17
  have h18 := walkCompChunk_sound cop210 lloFast 1500 27004 (3214, 2011380799598) c4Ck_18 (by decide) h17.1 (by rw [c4Chunk_18]) (by rw [c4Chunk_18])
  rw [c4Chunk_18] at h18
  have h19 := walkCompChunk_sound cop210 lloFast 1500 28504 (3418, 2151437422819) c4Ck_19 (by decide) h18.1 (by rw [c4Chunk_19]) (by rw [c4Chunk_19])
  rw [c4Chunk_19] at h19
  have h20 := walkCompChunk_sound cop210 lloFast 1500 30004 (3616, 2288095924858) c4Ck_20 (by decide) h19.1 (by rw [c4Chunk_20]) (by rw [c4Chunk_20])
  rw [c4Chunk_20] at h20
  have h21 := walkCompChunk_sound cop210 lloFast 1500 31504 (3815, 2426096477798) c4Ck_21 (by decide) h20.1 (by rw [c4Chunk_21]) (by rw [c4Chunk_21])
  rw [c4Chunk_21] at h21
  have h22 := walkCompChunk_sound cop210 lloFast 1500 33004 (4009, 2561242296253) c4Ck_22 (by decide) h21.1 (by rw [c4Chunk_22]) (by rw [c4Chunk_22])
  rw [c4Chunk_22] at h22
  have h23 := walkCompChunk_sound cop210 lloFast 1500 34504 (4204, 2697684374651) c4Ck_23 (by decide) h22.1 (by rw [c4Chunk_23]) (by rw [c4Chunk_23])
  rw [c4Chunk_23] at h23
  have h24 := walkCompChunk_sound cop210 lloFast 1500 36004 (4408, 2841020244700) c4Ck_24 (by decide) h23.1 (by rw [c4Chunk_24]) (by rw [c4Chunk_24])
  rw [c4Chunk_24] at h24
  have h25 := walkCompChunk_sound cop210 lloFast 1500 37504 (4606, 2980691315764) c4Ck_25 (by decide) h24.1 (by rw [c4Chunk_25]) (by rw [c4Chunk_25])
  rw [c4Chunk_25] at h25
  have h26 := walkCompChunk_sound cop210 lloFast 1500 39004 (4811, 3125851545300) c4Ck_26 (by decide) h25.1 (by rw [c4Chunk_26]) (by rw [c4Chunk_26])
  rw [c4Chunk_26] at h26
  have h27 := walkCompChunk_sound cop210 lloFast 1500 40504 (5015, 3270836038342) c4Ck_27 (by decide) h26.1 (by rw [c4Chunk_27]) (by rw [c4Chunk_27])
  rw [c4Chunk_27] at h27
  have h28 := walkCompChunk_sound cop210 lloFast 1500 42004 (5212, 3411325109307) c4Ck_28 (by decide) h27.1 (by rw [c4Chunk_28]) (by rw [c4Chunk_28])
  rw [c4Chunk_28] at h28
  have h29 := walkCompChunk_sound cop210 lloFast 1500 43504 (5413, 3555163965562) c4Ck_29 (by decide) h28.1 (by rw [c4Chunk_29]) (by rw [c4Chunk_29])
  rw [c4Chunk_29] at h29
  have h30 := walkCompChunk_sound cop210 lloFast 1500 45004 (5615, 3700174341583) c4Ck_30 (by decide) h29.1 (by rw [c4Chunk_30]) (by rw [c4Chunk_30])
  rw [c4Chunk_30] at h30
  have h31 := walkCompChunk_sound cop210 lloFast 1500 46504 (5826, 3852116880727) c4Ck_31 (by decide) h30.1 (by rw [c4Chunk_31]) (by rw [c4Chunk_31])
  rw [c4Chunk_31] at h31
  have h32 := walkCompChunk_sound cop210 lloFast 1500 48004 (6029, 3998737412309) c4Ck_32 (by decide) h31.1 (by rw [c4Chunk_32]) (by rw [c4Chunk_32])
  rw [c4Chunk_32] at h32
  have h33 := walkCompChunk_sound cop210 lloFast 1500 49504 (6232, 4145781539087) c4Ck_33 (by decide) h32.1 (by rw [c4Chunk_33]) (by rw [c4Chunk_33])
  rw [c4Chunk_33] at h33
  have h34 := walkCompChunk_sound cop210 lloFast 1500 51004 (6438, 4295425771293) c4Ck_34 (by decide) h33.1 (by rw [c4Chunk_34]) (by rw [c4Chunk_34])
  rw [c4Chunk_34] at h34
  have h35 := walkCompChunk_sound cop210 lloFast 1500 52504 (6644, 4445478038488) c4Ck_35 (by decide) h34.1 (by rw [c4Chunk_35]) (by rw [c4Chunk_35])
  rw [c4Chunk_35] at h35
  have h36 := walkCompChunk_sound cop210 lloFast 1500 54004 (6846, 4593001199151) c4Ck_36 (by decide) h35.1 (by rw [c4Chunk_36]) (by rw [c4Chunk_36])
  rw [c4Chunk_36] at h36
  have h37 := walkCompChunk_sound cop210 lloFast 1500 55504 (7057, 4747491087393) c4Ck_37 (by decide) h36.1 (by rw [c4Chunk_37]) (by rw [c4Chunk_37])
  rw [c4Chunk_37] at h37
  have h38 := walkCompChunk_sound cop210 lloFast 1500 57004 (7250, 4889147429385) c4Ck_38 (by decide) h37.1 (by rw [c4Chunk_38]) (by rw [c4Chunk_38])
  rw [c4Chunk_38] at h38
  have h39 := walkCompChunk_sound cop210 lloFast 1500 58504 (7453, 5038503271752) c4Ck_39 (by decide) h38.1 (by rw [c4Chunk_39]) (by rw [c4Chunk_39])
  rw [c4Chunk_39] at h39
  have h40 := walkCompChunk_sound cop210 lloFast 1500 60004 (7661, 5191898326160) c4Ck_40 (by decide) h39.1 (by rw [c4Chunk_40]) (by rw [c4Chunk_40])
  rw [c4Chunk_40] at h40
  have h41 := walkCompChunk_sound cop210 lloFast 1500 61504 (7875, 5350078491811) c4Ck_41 (by decide) h40.1 (by rw [c4Chunk_41]) (by rw [c4Chunk_41])
  rw [c4Chunk_41] at h41
  have h42 := walkCompChunk_sound cop210 lloFast 1500 63004 (8084, 5504905342737) c4Ck_42 (by decide) h41.1 (by rw [c4Chunk_42]) (by rw [c4Chunk_42])
  rw [c4Chunk_42] at h42
  have h43 := walkCompChunk_sound cop210 lloFast 1500 64504 (8294, 5660809820400) c4Ck_43 (by decide) h42.1 (by rw [c4Chunk_43]) (by rw [c4Chunk_43])
  rw [c4Chunk_43] at h43
  have h44 := walkCompChunk_sound cop210 lloFast 1500 66004 (8499, 5813315176607) c4Ck_44 (by decide) h43.1 (by rw [c4Chunk_44]) (by rw [c4Chunk_44])
  rw [c4Chunk_44] at h44
  have h45 := walkCompChunk_sound cop210 lloFast 1500 67504 (8707, 5968366007727) c4Ck_45 (by decide) h44.1 (by rw [c4Chunk_45]) (by rw [c4Chunk_45])
  rw [c4Chunk_45] at h45
  have h46 := walkCompChunk_sound cop210 lloFast 1500 69004 (8920, 6127468719315) c4Ck_46 (by decide) h45.1 (by rw [c4Chunk_46]) (by rw [c4Chunk_46])
  rw [c4Chunk_46] at h46
  have h47 := walkCompChunk_sound cop210 lloFast 1500 70504 (9132, 6286128735002) c4Ck_47 (by decide) h46.1 (by rw [c4Chunk_47]) (by rw [c4Chunk_47])
  rw [c4Chunk_47] at h47
  have h48 := walkCompChunk_sound cop210 lloFast 1500 72004 (9333, 6436844533841) c4Ck_48 (by decide) h47.1 (by rw [c4Chunk_48]) (by rw [c4Chunk_48])
  rw [c4Chunk_48] at h48
  have h49 := walkCompChunk_sound cop210 lloFast 1500 73504 (9547, 6597612614320) c4Ck_49 (by decide) h48.1 (by rw [c4Chunk_49]) (by rw [c4Chunk_49])
  rw [c4Chunk_49] at h49
  have h50 := walkCompChunk_sound cop210 lloFast 1500 75004 (9754, 6753404353968) c4Ck_50 (by decide) h49.1 (by rw [c4Chunk_50]) (by rw [c4Chunk_50])
  rw [c4Chunk_50] at h50
  have h51 := walkCompChunk_sound cop210 lloFast 1500 76504 (9965, 6912490747736) c4Ck_51 (by decide) h50.1 (by rw [c4Chunk_51]) (by rw [c4Chunk_51])
  rw [c4Chunk_51] at h51
  have h52 := walkCompChunk_sound cop210 lloFast 1500 78004 (10170, 7067319606877) c4Ck_52 (by decide) h51.1 (by rw [c4Chunk_52]) (by rw [c4Chunk_52])
  rw [c4Chunk_52] at h52
  have h53 := walkCompChunk_sound cop210 lloFast 1448 79504 (10386, 7230735578252) c4Ck_53 (by decide) h52.1 (by rw [c4Chunk_53]) (by rw [c4Chunk_53])
  rw [c4Chunk_53] at h53
  simp only [List.mem_append, or_assoc] at hmem
  rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31 | hm32 | hm33 | hm34 | hm35 | hm36 | hm37 | hm38 | hm39 | hm40 | hm41 | hm42 | hm43 | hm44 | hm45 | hm46 | hm47 | hm48 | hm49 | hm50 | hm51 | hm52 | hm53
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


end ConsecutiveComposites
