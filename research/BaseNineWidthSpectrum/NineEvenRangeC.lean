import NineEvenCandidates

/-! Bounded kernel checks on compositions of the half-mass. -/
namespace NineEvenRangeC
open NineEvenCandidates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem c29_1_1 : band 29 1 1 1=true := by decide +kernel
private theorem c29_1_2 : band 29 1 2 1=true := by decide +kernel
private theorem c29_1_3 : band 29 1 3 1=true := by decide +kernel
private theorem c29_1_4 : band 29 1 4 1=true := by decide +kernel
private theorem c29_1_5 : band 29 1 5 2=true := by decide +kernel
private theorem c29_1_7 : band 29 1 7 2=true := by decide +kernel
private theorem c29_1_9 : band 29 1 9 3=true := by decide +kernel
private theorem c29_1_12 : band 29 1 12 7=true := by decide +kernel
private theorem c29_1_19 : band 29 1 19 7=true := by decide +kernel

private theorem a29_1 {b : ℕ} (lo : 1≤b) (hi : b≤25) :
    (rows 29 1 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c29_1_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c29_1_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c29_1_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c29_1_4 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c29_1_5 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c29_1_7 (by omega) (by omega)
  by_cases cut11 : b≤11
  · exact from_band c29_1_9 (by omega) (by omega)
  by_cases cut18 : b≤18
  · exact from_band c29_1_12 (by omega) (by omega)
  exact from_band c29_1_19 (by omega) (by omega)

private theorem c29_2_1 : band 29 2 1 1=true := by decide +kernel
private theorem c29_2_2 : band 29 2 2 1=true := by decide +kernel
private theorem c29_2_3 : band 29 2 3 1=true := by decide +kernel
private theorem c29_2_4 : band 29 2 4 2=true := by decide +kernel
private theorem c29_2_6 : band 29 2 6 2=true := by decide +kernel
private theorem c29_2_8 : band 29 2 8 3=true := by decide +kernel
private theorem c29_2_11 : band 29 2 11 7=true := by decide +kernel
private theorem c29_2_18 : band 29 2 18 7=true := by decide +kernel

private theorem a29_2 {b : ℕ} (lo : 1≤b) (hi : b≤24) :
    (rows 29 2 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c29_2_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c29_2_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c29_2_3 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c29_2_4 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c29_2_6 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c29_2_8 (by omega) (by omega)
  by_cases cut17 : b≤17
  · exact from_band c29_2_11 (by omega) (by omega)
  exact from_band c29_2_18 (by omega) (by omega)

private theorem c29_3_1 : band 29 3 1 1=true := by decide +kernel
private theorem c29_3_2 : band 29 3 2 1=true := by decide +kernel
private theorem c29_3_3 : band 29 3 3 2=true := by decide +kernel
private theorem c29_3_5 : band 29 3 5 2=true := by decide +kernel
private theorem c29_3_7 : band 29 3 7 3=true := by decide +kernel
private theorem c29_3_10 : band 29 3 10 7=true := by decide +kernel
private theorem c29_3_17 : band 29 3 17 7=true := by decide +kernel

private theorem a29_3 {b : ℕ} (lo : 1≤b) (hi : b≤23) :
    (rows 29 3 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c29_3_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c29_3_2 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c29_3_3 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c29_3_5 (by omega) (by omega)
  by_cases cut9 : b≤9
  · exact from_band c29_3_7 (by omega) (by omega)
  by_cases cut16 : b≤16
  · exact from_band c29_3_10 (by omega) (by omega)
  exact from_band c29_3_17 (by omega) (by omega)

private theorem c29_4_1 : band 29 4 1 1=true := by decide +kernel
private theorem c29_4_2 : band 29 4 2 2=true := by decide +kernel
private theorem c29_4_4 : band 29 4 4 2=true := by decide +kernel
private theorem c29_4_6 : band 29 4 6 3=true := by decide +kernel
private theorem c29_4_9 : band 29 4 9 7=true := by decide +kernel
private theorem c29_4_16 : band 29 4 16 7=true := by decide +kernel

private theorem a29_4 {b : ℕ} (lo : 1≤b) (hi : b≤22) :
    (rows 29 4 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c29_4_1 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c29_4_2 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c29_4_4 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c29_4_6 (by omega) (by omega)
  by_cases cut15 : b≤15
  · exact from_band c29_4_9 (by omega) (by omega)
  exact from_band c29_4_16 (by omega) (by omega)

private theorem c29_5_1 : band 29 5 1 2=true := by decide +kernel
private theorem c29_5_3 : band 29 5 3 2=true := by decide +kernel
private theorem c29_5_5 : band 29 5 5 3=true := by decide +kernel
private theorem c29_5_8 : band 29 5 8 7=true := by decide +kernel
private theorem c29_5_15 : band 29 5 15 7=true := by decide +kernel

private theorem a29_5 {b : ℕ} (lo : 1≤b) (hi : b≤21) :
    (rows 29 5 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c29_5_1 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c29_5_3 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c29_5_5 (by omega) (by omega)
  by_cases cut14 : b≤14
  · exact from_band c29_5_8 (by omega) (by omega)
  exact from_band c29_5_15 (by omega) (by omega)

private theorem c29_6_1 : band 29 6 1 2=true := by decide +kernel
private theorem c29_6_3 : band 29 6 3 3=true := by decide +kernel
private theorem c29_6_6 : band 29 6 6 5=true := by decide +kernel
private theorem c29_6_11 : band 29 6 11 10=true := by decide +kernel

private theorem a29_6 {b : ℕ} (lo : 1≤b) (hi : b≤20) :
    (rows 29 6 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c29_6_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c29_6_3 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c29_6_6 (by omega) (by omega)
  exact from_band c29_6_11 (by omega) (by omega)

private theorem c29_7_1 : band 29 7 1 2=true := by decide +kernel
private theorem c29_7_3 : band 29 7 3 3=true := by decide +kernel
private theorem c29_7_6 : band 29 7 6 7=true := by decide +kernel
private theorem c29_7_13 : band 29 7 13 7=true := by decide +kernel

private theorem a29_7 {b : ℕ} (lo : 1≤b) (hi : b≤19) :
    (rows 29 7 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c29_7_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c29_7_3 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c29_7_6 (by omega) (by omega)
  exact from_band c29_7_13 (by omega) (by omega)

private theorem c29_8_1 : band 29 8 1 3=true := by decide +kernel
private theorem c29_8_4 : band 29 8 4 5=true := by decide +kernel
private theorem c29_8_9 : band 29 8 9 10=true := by decide +kernel

private theorem a29_8 {b : ℕ} (lo : 1≤b) (hi : b≤18) :
    (rows 29 8 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c29_8_1 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c29_8_4 (by omega) (by omega)
  exact from_band c29_8_9 (by omega) (by omega)

private theorem c29_9_1 : band 29 9 1 3=true := by decide +kernel
private theorem c29_9_4 : band 29 9 4 7=true := by decide +kernel
private theorem c29_9_11 : band 29 9 11 7=true := by decide +kernel

private theorem a29_9 {b : ℕ} (lo : 1≤b) (hi : b≤17) :
    (rows 29 9 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c29_9_1 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c29_9_4 (by omega) (by omega)
  exact from_band c29_9_11 (by omega) (by omega)

private theorem c29_10_1 : band 29 10 1 4=true := by decide +kernel
private theorem c29_10_5 : band 29 10 5 12=true := by decide +kernel

private theorem a29_10 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 29 10 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c29_10_1 (by omega) (by omega)
  exact from_band c29_10_5 (by omega) (by omega)

private theorem c29_11_1 : band 29 11 1 5=true := by decide +kernel
private theorem c29_11_6 : band 29 11 6 10=true := by decide +kernel

private theorem a29_11 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 29 11 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c29_11_1 (by omega) (by omega)
  exact from_band c29_11_6 (by omega) (by omega)

private theorem c29_12_1 : band 29 12 1 7=true := by decide +kernel
private theorem c29_12_8 : band 29 12 8 7=true := by decide +kernel

private theorem a29_12 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 29 12 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c29_12_1 (by omega) (by omega)
  exact from_band c29_12_8 (by omega) (by omega)

private theorem c29_13_1 : band 29 13 1 13=true := by decide +kernel

private theorem a29_13 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 29 13 b).all (clears 6)=true := by
  exact from_band c29_13_1 (by omega) (by omega)

private theorem c29_14_1 : band 29 14 1 12=true := by decide +kernel

private theorem a29_14 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 29 14 b).all (clears 6)=true := by
  exact from_band c29_14_1 (by omega) (by omega)

private theorem c29_15_1 : band 29 15 1 11=true := by decide +kernel

private theorem a29_15 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 29 15 b).all (clears 6)=true := by
  exact from_band c29_15_1 (by omega) (by omega)

private theorem c29_16_1 : band 29 16 1 10=true := by decide +kernel

private theorem a29_16 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 29 16 b).all (clears 6)=true := by
  exact from_band c29_16_1 (by omega) (by omega)

private theorem c29_17_1 : band 29 17 1 9=true := by decide +kernel

private theorem a29_17 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 29 17 b).all (clears 6)=true := by
  exact from_band c29_17_1 (by omega) (by omega)

private theorem c29_18_1 : band 29 18 1 8=true := by decide +kernel

private theorem a29_18 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 29 18 b).all (clears 6)=true := by
  exact from_band c29_18_1 (by omega) (by omega)

private theorem c29_19_1 : band 29 19 1 7=true := by decide +kernel

private theorem a29_19 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 29 19 b).all (clears 6)=true := by
  exact from_band c29_19_1 (by omega) (by omega)

private theorem c29_20_1 : band 29 20 1 6=true := by decide +kernel

private theorem a29_20 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 29 20 b).all (clears 6)=true := by
  exact from_band c29_20_1 (by omega) (by omega)

private theorem c29_21_1 : band 29 21 1 5=true := by decide +kernel

private theorem a29_21 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 29 21 b).all (clears 6)=true := by
  exact from_band c29_21_1 (by omega) (by omega)

private theorem c29_22_1 : band 29 22 1 4=true := by decide +kernel

private theorem a29_22 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 29 22 b).all (clears 6)=true := by
  exact from_band c29_22_1 (by omega) (by omega)

private theorem c29_23_1 : band 29 23 1 3=true := by decide +kernel

private theorem a29_23 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 29 23 b).all (clears 6)=true := by
  exact from_band c29_23_1 (by omega) (by omega)

private theorem c29_24_1 : band 29 24 1 2=true := by decide +kernel

private theorem a29_24 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 29 24 b).all (clears 6)=true := by
  exact from_band c29_24_1 (by omega) (by omega)

private theorem c29_25_1 : band 29 25 1 1=true := by decide +kernel

private theorem a29_25 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 29 25 b).all (clears 6)=true := by
  exact from_band c29_25_1 (by omega) (by omega)

private theorem phase29 {a b : ℕ} (ha : 1≤a) (ua : a≤25) (hb : 1≤b) (ub : b≤29-a-3) :
    (rows 29 a b).all (clears 6)=true := by
  interval_cases a
  · exact a29_1 hb ub
  · exact a29_2 hb ub
  · exact a29_3 hb ub
  · exact a29_4 hb ub
  · exact a29_5 hb ub
  · exact a29_6 hb ub
  · exact a29_7 hb ub
  · exact a29_8 hb ub
  · exact a29_9 hb ub
  · exact a29_10 hb ub
  · exact a29_11 hb ub
  · exact a29_12 hb ub
  · exact a29_13 hb ub
  · exact a29_14 hb ub
  · exact a29_15 hb ub
  · exact a29_16 hb ub
  · exact a29_17 hb ub
  · exact a29_18 hb ub
  · exact a29_19 hb ub
  · exact a29_20 hb ub
  · exact a29_21 hb ub
  · exact a29_22 hb ub
  · exact a29_23 hb ub
  · exact a29_24 hb ub
  · exact a29_25 hb ub

private theorem c30_1_1 : band 30 1 1 1=true := by decide +kernel
private theorem c30_1_2 : band 30 1 2 1=true := by decide +kernel
private theorem c30_1_3 : band 30 1 3 1=true := by decide +kernel
private theorem c30_1_4 : band 30 1 4 1=true := by decide +kernel
private theorem c30_1_5 : band 30 1 5 1=true := by decide +kernel
private theorem c30_1_6 : band 30 1 6 2=true := by decide +kernel
private theorem c30_1_8 : band 30 1 8 2=true := by decide +kernel
private theorem c30_1_10 : band 30 1 10 3=true := by decide +kernel
private theorem c30_1_13 : band 30 1 13 7=true := by decide +kernel
private theorem c30_1_20 : band 30 1 20 7=true := by decide +kernel

private theorem a30_1 {b : ℕ} (lo : 1≤b) (hi : b≤26) :
    (rows 30 1 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c30_1_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c30_1_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c30_1_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c30_1_4 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c30_1_5 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c30_1_6 (by omega) (by omega)
  by_cases cut9 : b≤9
  · exact from_band c30_1_8 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c30_1_10 (by omega) (by omega)
  by_cases cut19 : b≤19
  · exact from_band c30_1_13 (by omega) (by omega)
  exact from_band c30_1_20 (by omega) (by omega)

private theorem c30_2_1 : band 30 2 1 1=true := by decide +kernel
private theorem c30_2_2 : band 30 2 2 1=true := by decide +kernel
private theorem c30_2_3 : band 30 2 3 1=true := by decide +kernel
private theorem c30_2_4 : band 30 2 4 1=true := by decide +kernel
private theorem c30_2_5 : band 30 2 5 2=true := by decide +kernel
private theorem c30_2_7 : band 30 2 7 2=true := by decide +kernel
private theorem c30_2_9 : band 30 2 9 3=true := by decide +kernel
private theorem c30_2_12 : band 30 2 12 7=true := by decide +kernel
private theorem c30_2_19 : band 30 2 19 7=true := by decide +kernel

private theorem a30_2 {b : ℕ} (lo : 1≤b) (hi : b≤25) :
    (rows 30 2 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c30_2_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c30_2_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c30_2_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c30_2_4 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c30_2_5 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c30_2_7 (by omega) (by omega)
  by_cases cut11 : b≤11
  · exact from_band c30_2_9 (by omega) (by omega)
  by_cases cut18 : b≤18
  · exact from_band c30_2_12 (by omega) (by omega)
  exact from_band c30_2_19 (by omega) (by omega)

private theorem c30_3_1 : band 30 3 1 1=true := by decide +kernel
private theorem c30_3_2 : band 30 3 2 1=true := by decide +kernel
private theorem c30_3_3 : band 30 3 3 1=true := by decide +kernel
private theorem c30_3_4 : band 30 3 4 2=true := by decide +kernel
private theorem c30_3_6 : band 30 3 6 2=true := by decide +kernel
private theorem c30_3_8 : band 30 3 8 3=true := by decide +kernel
private theorem c30_3_11 : band 30 3 11 7=true := by decide +kernel
private theorem c30_3_18 : band 30 3 18 7=true := by decide +kernel

private theorem a30_3 {b : ℕ} (lo : 1≤b) (hi : b≤24) :
    (rows 30 3 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c30_3_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c30_3_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c30_3_3 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c30_3_4 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c30_3_6 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c30_3_8 (by omega) (by omega)
  by_cases cut17 : b≤17
  · exact from_band c30_3_11 (by omega) (by omega)
  exact from_band c30_3_18 (by omega) (by omega)

private theorem c30_4_1 : band 30 4 1 1=true := by decide +kernel
private theorem c30_4_2 : band 30 4 2 1=true := by decide +kernel
private theorem c30_4_3 : band 30 4 3 2=true := by decide +kernel
private theorem c30_4_5 : band 30 4 5 2=true := by decide +kernel
private theorem c30_4_7 : band 30 4 7 3=true := by decide +kernel
private theorem c30_4_10 : band 30 4 10 7=true := by decide +kernel
private theorem c30_4_17 : band 30 4 17 7=true := by decide +kernel

private theorem a30_4 {b : ℕ} (lo : 1≤b) (hi : b≤23) :
    (rows 30 4 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c30_4_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c30_4_2 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c30_4_3 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c30_4_5 (by omega) (by omega)
  by_cases cut9 : b≤9
  · exact from_band c30_4_7 (by omega) (by omega)
  by_cases cut16 : b≤16
  · exact from_band c30_4_10 (by omega) (by omega)
  exact from_band c30_4_17 (by omega) (by omega)

private theorem c30_5_1 : band 30 5 1 1=true := by decide +kernel
private theorem c30_5_2 : band 30 5 2 2=true := by decide +kernel
private theorem c30_5_4 : band 30 5 4 2=true := by decide +kernel
private theorem c30_5_6 : band 30 5 6 3=true := by decide +kernel
private theorem c30_5_9 : band 30 5 9 7=true := by decide +kernel
private theorem c30_5_16 : band 30 5 16 7=true := by decide +kernel

private theorem a30_5 {b : ℕ} (lo : 1≤b) (hi : b≤22) :
    (rows 30 5 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c30_5_1 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c30_5_2 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c30_5_4 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c30_5_6 (by omega) (by omega)
  by_cases cut15 : b≤15
  · exact from_band c30_5_9 (by omega) (by omega)
  exact from_band c30_5_16 (by omega) (by omega)

private theorem c30_6_1 : band 30 6 1 2=true := by decide +kernel
private theorem c30_6_3 : band 30 6 3 2=true := by decide +kernel
private theorem c30_6_5 : band 30 6 5 3=true := by decide +kernel
private theorem c30_6_8 : band 30 6 8 7=true := by decide +kernel
private theorem c30_6_15 : band 30 6 15 7=true := by decide +kernel

private theorem a30_6 {b : ℕ} (lo : 1≤b) (hi : b≤21) :
    (rows 30 6 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c30_6_1 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c30_6_3 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c30_6_5 (by omega) (by omega)
  by_cases cut14 : b≤14
  · exact from_band c30_6_8 (by omega) (by omega)
  exact from_band c30_6_15 (by omega) (by omega)

private theorem c30_7_1 : band 30 7 1 2=true := by decide +kernel
private theorem c30_7_3 : band 30 7 3 3=true := by decide +kernel
private theorem c30_7_6 : band 30 7 6 5=true := by decide +kernel
private theorem c30_7_11 : band 30 7 11 10=true := by decide +kernel

private theorem a30_7 {b : ℕ} (lo : 1≤b) (hi : b≤20) :
    (rows 30 7 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c30_7_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c30_7_3 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c30_7_6 (by omega) (by omega)
  exact from_band c30_7_11 (by omega) (by omega)

private theorem c30_8_1 : band 30 8 1 2=true := by decide +kernel
private theorem c30_8_3 : band 30 8 3 3=true := by decide +kernel
private theorem c30_8_6 : band 30 8 6 7=true := by decide +kernel
private theorem c30_8_13 : band 30 8 13 7=true := by decide +kernel

private theorem a30_8 {b : ℕ} (lo : 1≤b) (hi : b≤19) :
    (rows 30 8 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c30_8_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c30_8_3 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c30_8_6 (by omega) (by omega)
  exact from_band c30_8_13 (by omega) (by omega)

private theorem c30_9_1 : band 30 9 1 3=true := by decide +kernel
private theorem c30_9_4 : band 30 9 4 5=true := by decide +kernel
private theorem c30_9_9 : band 30 9 9 10=true := by decide +kernel

private theorem a30_9 {b : ℕ} (lo : 1≤b) (hi : b≤18) :
    (rows 30 9 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c30_9_1 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c30_9_4 (by omega) (by omega)
  exact from_band c30_9_9 (by omega) (by omega)

private theorem c30_10_1 : band 30 10 1 3=true := by decide +kernel
private theorem c30_10_4 : band 30 10 4 7=true := by decide +kernel
private theorem c30_10_11 : band 30 10 11 7=true := by decide +kernel

private theorem a30_10 {b : ℕ} (lo : 1≤b) (hi : b≤17) :
    (rows 30 10 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c30_10_1 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c30_10_4 (by omega) (by omega)
  exact from_band c30_10_11 (by omega) (by omega)

private theorem c30_11_1 : band 30 11 1 4=true := by decide +kernel
private theorem c30_11_5 : band 30 11 5 12=true := by decide +kernel

private theorem a30_11 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 30 11 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c30_11_1 (by omega) (by omega)
  exact from_band c30_11_5 (by omega) (by omega)

private theorem c30_12_1 : band 30 12 1 5=true := by decide +kernel
private theorem c30_12_6 : band 30 12 6 10=true := by decide +kernel

private theorem a30_12 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 30 12 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c30_12_1 (by omega) (by omega)
  exact from_band c30_12_6 (by omega) (by omega)

private theorem c30_13_1 : band 30 13 1 7=true := by decide +kernel
private theorem c30_13_8 : band 30 13 8 7=true := by decide +kernel

private theorem a30_13 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 30 13 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c30_13_1 (by omega) (by omega)
  exact from_band c30_13_8 (by omega) (by omega)

private theorem c30_14_1 : band 30 14 1 13=true := by decide +kernel

private theorem a30_14 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 30 14 b).all (clears 6)=true := by
  exact from_band c30_14_1 (by omega) (by omega)

private theorem c30_15_1 : band 30 15 1 12=true := by decide +kernel

private theorem a30_15 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 30 15 b).all (clears 6)=true := by
  exact from_band c30_15_1 (by omega) (by omega)

private theorem c30_16_1 : band 30 16 1 11=true := by decide +kernel

private theorem a30_16 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 30 16 b).all (clears 6)=true := by
  exact from_band c30_16_1 (by omega) (by omega)

private theorem c30_17_1 : band 30 17 1 10=true := by decide +kernel

private theorem a30_17 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 30 17 b).all (clears 6)=true := by
  exact from_band c30_17_1 (by omega) (by omega)

private theorem c30_18_1 : band 30 18 1 9=true := by decide +kernel

private theorem a30_18 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 30 18 b).all (clears 6)=true := by
  exact from_band c30_18_1 (by omega) (by omega)

private theorem c30_19_1 : band 30 19 1 8=true := by decide +kernel

private theorem a30_19 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 30 19 b).all (clears 6)=true := by
  exact from_band c30_19_1 (by omega) (by omega)

private theorem c30_20_1 : band 30 20 1 7=true := by decide +kernel

private theorem a30_20 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 30 20 b).all (clears 6)=true := by
  exact from_band c30_20_1 (by omega) (by omega)

private theorem c30_21_1 : band 30 21 1 6=true := by decide +kernel

private theorem a30_21 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 30 21 b).all (clears 6)=true := by
  exact from_band c30_21_1 (by omega) (by omega)

private theorem c30_22_1 : band 30 22 1 5=true := by decide +kernel

private theorem a30_22 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 30 22 b).all (clears 6)=true := by
  exact from_band c30_22_1 (by omega) (by omega)

private theorem c30_23_1 : band 30 23 1 4=true := by decide +kernel

private theorem a30_23 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 30 23 b).all (clears 6)=true := by
  exact from_band c30_23_1 (by omega) (by omega)

private theorem c30_24_1 : band 30 24 1 3=true := by decide +kernel

private theorem a30_24 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 30 24 b).all (clears 6)=true := by
  exact from_band c30_24_1 (by omega) (by omega)

private theorem c30_25_1 : band 30 25 1 2=true := by decide +kernel

private theorem a30_25 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 30 25 b).all (clears 6)=true := by
  exact from_band c30_25_1 (by omega) (by omega)

private theorem c30_26_1 : band 30 26 1 1=true := by decide +kernel

private theorem a30_26 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 30 26 b).all (clears 6)=true := by
  exact from_band c30_26_1 (by omega) (by omega)

private theorem phase30 {a b : ℕ} (ha : 1≤a) (ua : a≤26) (hb : 1≤b) (ub : b≤30-a-3) :
    (rows 30 a b).all (clears 6)=true := by
  interval_cases a
  · exact a30_1 hb ub
  · exact a30_2 hb ub
  · exact a30_3 hb ub
  · exact a30_4 hb ub
  · exact a30_5 hb ub
  · exact a30_6 hb ub
  · exact a30_7 hb ub
  · exact a30_8 hb ub
  · exact a30_9 hb ub
  · exact a30_10 hb ub
  · exact a30_11 hb ub
  · exact a30_12 hb ub
  · exact a30_13 hb ub
  · exact a30_14 hb ub
  · exact a30_15 hb ub
  · exact a30_16 hb ub
  · exact a30_17 hb ub
  · exact a30_18 hb ub
  · exact a30_19 hb ub
  · exact a30_20 hb ub
  · exact a30_21 hb ub
  · exact a30_22 hb ub
  · exact a30_23 hb ub
  · exact a30_24 hb ub
  · exact a30_25 hb ub
  · exact a30_26 hb ub

theorem valid {N a b : ℕ} (lo : 29≤N) (hi : N≤30) (ha : 1≤a) (ua : a≤N-4)
    (hb : 1≤b) (ub : b≤N-a-3) : (rows N a b).all (clears 6)=true := by
  interval_cases N
  · exact phase29 ha ua hb ub
  · exact phase30 ha ua hb ub

end NineEvenRangeC
