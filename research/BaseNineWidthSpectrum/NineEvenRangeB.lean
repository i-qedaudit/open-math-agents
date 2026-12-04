import NineEvenCandidates

/-! Bounded kernel checks on compositions of the half-mass. -/
namespace NineEvenRangeB
open NineEvenCandidates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem c27_1_1 : band 27 1 1 1=true := by decide +kernel
private theorem c27_1_2 : band 27 1 2 1=true := by decide +kernel
private theorem c27_1_3 : band 27 1 3 2=true := by decide +kernel
private theorem c27_1_5 : band 27 1 5 2=true := by decide +kernel
private theorem c27_1_7 : band 27 1 7 3=true := by decide +kernel
private theorem c27_1_10 : band 27 1 10 7=true := by decide +kernel
private theorem c27_1_17 : band 27 1 17 7=true := by decide +kernel

private theorem a27_1 {b : ℕ} (lo : 1≤b) (hi : b≤23) :
    (rows 27 1 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c27_1_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c27_1_2 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c27_1_3 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c27_1_5 (by omega) (by omega)
  by_cases cut9 : b≤9
  · exact from_band c27_1_7 (by omega) (by omega)
  by_cases cut16 : b≤16
  · exact from_band c27_1_10 (by omega) (by omega)
  exact from_band c27_1_17 (by omega) (by omega)

private theorem c27_2_1 : band 27 2 1 1=true := by decide +kernel
private theorem c27_2_2 : band 27 2 2 2=true := by decide +kernel
private theorem c27_2_4 : band 27 2 4 2=true := by decide +kernel
private theorem c27_2_6 : band 27 2 6 3=true := by decide +kernel
private theorem c27_2_9 : band 27 2 9 7=true := by decide +kernel
private theorem c27_2_16 : band 27 2 16 7=true := by decide +kernel

private theorem a27_2 {b : ℕ} (lo : 1≤b) (hi : b≤22) :
    (rows 27 2 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c27_2_1 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c27_2_2 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c27_2_4 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c27_2_6 (by omega) (by omega)
  by_cases cut15 : b≤15
  · exact from_band c27_2_9 (by omega) (by omega)
  exact from_band c27_2_16 (by omega) (by omega)

private theorem c27_3_1 : band 27 3 1 2=true := by decide +kernel
private theorem c27_3_3 : band 27 3 3 2=true := by decide +kernel
private theorem c27_3_5 : band 27 3 5 3=true := by decide +kernel
private theorem c27_3_8 : band 27 3 8 7=true := by decide +kernel
private theorem c27_3_15 : band 27 3 15 7=true := by decide +kernel

private theorem a27_3 {b : ℕ} (lo : 1≤b) (hi : b≤21) :
    (rows 27 3 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c27_3_1 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c27_3_3 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c27_3_5 (by omega) (by omega)
  by_cases cut14 : b≤14
  · exact from_band c27_3_8 (by omega) (by omega)
  exact from_band c27_3_15 (by omega) (by omega)

private theorem c27_4_1 : band 27 4 1 2=true := by decide +kernel
private theorem c27_4_3 : band 27 4 3 3=true := by decide +kernel
private theorem c27_4_6 : band 27 4 6 5=true := by decide +kernel
private theorem c27_4_11 : band 27 4 11 10=true := by decide +kernel

private theorem a27_4 {b : ℕ} (lo : 1≤b) (hi : b≤20) :
    (rows 27 4 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c27_4_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c27_4_3 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c27_4_6 (by omega) (by omega)
  exact from_band c27_4_11 (by omega) (by omega)

private theorem c27_5_1 : band 27 5 1 2=true := by decide +kernel
private theorem c27_5_3 : band 27 5 3 3=true := by decide +kernel
private theorem c27_5_6 : band 27 5 6 7=true := by decide +kernel
private theorem c27_5_13 : band 27 5 13 7=true := by decide +kernel

private theorem a27_5 {b : ℕ} (lo : 1≤b) (hi : b≤19) :
    (rows 27 5 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c27_5_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c27_5_3 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c27_5_6 (by omega) (by omega)
  exact from_band c27_5_13 (by omega) (by omega)

private theorem c27_6_1 : band 27 6 1 3=true := by decide +kernel
private theorem c27_6_4 : band 27 6 4 5=true := by decide +kernel
private theorem c27_6_9 : band 27 6 9 10=true := by decide +kernel

private theorem a27_6 {b : ℕ} (lo : 1≤b) (hi : b≤18) :
    (rows 27 6 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c27_6_1 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c27_6_4 (by omega) (by omega)
  exact from_band c27_6_9 (by omega) (by omega)

private theorem c27_7_1 : band 27 7 1 3=true := by decide +kernel
private theorem c27_7_4 : band 27 7 4 7=true := by decide +kernel
private theorem c27_7_11 : band 27 7 11 7=true := by decide +kernel

private theorem a27_7 {b : ℕ} (lo : 1≤b) (hi : b≤17) :
    (rows 27 7 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c27_7_1 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c27_7_4 (by omega) (by omega)
  exact from_band c27_7_11 (by omega) (by omega)

private theorem c27_8_1 : band 27 8 1 4=true := by decide +kernel
private theorem c27_8_5 : band 27 8 5 12=true := by decide +kernel

private theorem a27_8 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 27 8 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c27_8_1 (by omega) (by omega)
  exact from_band c27_8_5 (by omega) (by omega)

private theorem c27_9_1 : band 27 9 1 5=true := by decide +kernel
private theorem c27_9_6 : band 27 9 6 10=true := by decide +kernel

private theorem a27_9 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 27 9 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c27_9_1 (by omega) (by omega)
  exact from_band c27_9_6 (by omega) (by omega)

private theorem c27_10_1 : band 27 10 1 7=true := by decide +kernel
private theorem c27_10_8 : band 27 10 8 7=true := by decide +kernel

private theorem a27_10 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 27 10 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c27_10_1 (by omega) (by omega)
  exact from_band c27_10_8 (by omega) (by omega)

private theorem c27_11_1 : band 27 11 1 13=true := by decide +kernel

private theorem a27_11 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 27 11 b).all (clears 6)=true := by
  exact from_band c27_11_1 (by omega) (by omega)

private theorem c27_12_1 : band 27 12 1 12=true := by decide +kernel

private theorem a27_12 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 27 12 b).all (clears 6)=true := by
  exact from_band c27_12_1 (by omega) (by omega)

private theorem c27_13_1 : band 27 13 1 11=true := by decide +kernel

private theorem a27_13 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 27 13 b).all (clears 6)=true := by
  exact from_band c27_13_1 (by omega) (by omega)

private theorem c27_14_1 : band 27 14 1 10=true := by decide +kernel

private theorem a27_14 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 27 14 b).all (clears 6)=true := by
  exact from_band c27_14_1 (by omega) (by omega)

private theorem c27_15_1 : band 27 15 1 9=true := by decide +kernel

private theorem a27_15 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 27 15 b).all (clears 6)=true := by
  exact from_band c27_15_1 (by omega) (by omega)

private theorem c27_16_1 : band 27 16 1 8=true := by decide +kernel

private theorem a27_16 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 27 16 b).all (clears 6)=true := by
  exact from_band c27_16_1 (by omega) (by omega)

private theorem c27_17_1 : band 27 17 1 7=true := by decide +kernel

private theorem a27_17 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 27 17 b).all (clears 6)=true := by
  exact from_band c27_17_1 (by omega) (by omega)

private theorem c27_18_1 : band 27 18 1 6=true := by decide +kernel

private theorem a27_18 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 27 18 b).all (clears 6)=true := by
  exact from_band c27_18_1 (by omega) (by omega)

private theorem c27_19_1 : band 27 19 1 5=true := by decide +kernel

private theorem a27_19 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 27 19 b).all (clears 6)=true := by
  exact from_band c27_19_1 (by omega) (by omega)

private theorem c27_20_1 : band 27 20 1 4=true := by decide +kernel

private theorem a27_20 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 27 20 b).all (clears 6)=true := by
  exact from_band c27_20_1 (by omega) (by omega)

private theorem c27_21_1 : band 27 21 1 3=true := by decide +kernel

private theorem a27_21 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 27 21 b).all (clears 6)=true := by
  exact from_band c27_21_1 (by omega) (by omega)

private theorem c27_22_1 : band 27 22 1 2=true := by decide +kernel

private theorem a27_22 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 27 22 b).all (clears 6)=true := by
  exact from_band c27_22_1 (by omega) (by omega)

private theorem c27_23_1 : band 27 23 1 1=true := by decide +kernel

private theorem a27_23 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 27 23 b).all (clears 6)=true := by
  exact from_band c27_23_1 (by omega) (by omega)

private theorem phase27 {a b : ℕ} (ha : 1≤a) (ua : a≤23) (hb : 1≤b) (ub : b≤27-a-3) :
    (rows 27 a b).all (clears 6)=true := by
  interval_cases a
  · exact a27_1 hb ub
  · exact a27_2 hb ub
  · exact a27_3 hb ub
  · exact a27_4 hb ub
  · exact a27_5 hb ub
  · exact a27_6 hb ub
  · exact a27_7 hb ub
  · exact a27_8 hb ub
  · exact a27_9 hb ub
  · exact a27_10 hb ub
  · exact a27_11 hb ub
  · exact a27_12 hb ub
  · exact a27_13 hb ub
  · exact a27_14 hb ub
  · exact a27_15 hb ub
  · exact a27_16 hb ub
  · exact a27_17 hb ub
  · exact a27_18 hb ub
  · exact a27_19 hb ub
  · exact a27_20 hb ub
  · exact a27_21 hb ub
  · exact a27_22 hb ub
  · exact a27_23 hb ub

private theorem c28_1_1 : band 28 1 1 1=true := by decide +kernel
private theorem c28_1_2 : band 28 1 2 1=true := by decide +kernel
private theorem c28_1_3 : band 28 1 3 1=true := by decide +kernel
private theorem c28_1_4 : band 28 1 4 2=true := by decide +kernel
private theorem c28_1_6 : band 28 1 6 2=true := by decide +kernel
private theorem c28_1_8 : band 28 1 8 3=true := by decide +kernel
private theorem c28_1_11 : band 28 1 11 7=true := by decide +kernel
private theorem c28_1_18 : band 28 1 18 7=true := by decide +kernel

private theorem a28_1 {b : ℕ} (lo : 1≤b) (hi : b≤24) :
    (rows 28 1 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c28_1_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c28_1_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c28_1_3 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c28_1_4 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c28_1_6 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c28_1_8 (by omega) (by omega)
  by_cases cut17 : b≤17
  · exact from_band c28_1_11 (by omega) (by omega)
  exact from_band c28_1_18 (by omega) (by omega)

private theorem c28_2_1 : band 28 2 1 1=true := by decide +kernel
private theorem c28_2_2 : band 28 2 2 1=true := by decide +kernel
private theorem c28_2_3 : band 28 2 3 2=true := by decide +kernel
private theorem c28_2_5 : band 28 2 5 2=true := by decide +kernel
private theorem c28_2_7 : band 28 2 7 3=true := by decide +kernel
private theorem c28_2_10 : band 28 2 10 7=true := by decide +kernel
private theorem c28_2_17 : band 28 2 17 7=true := by decide +kernel

private theorem a28_2 {b : ℕ} (lo : 1≤b) (hi : b≤23) :
    (rows 28 2 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c28_2_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c28_2_2 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c28_2_3 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c28_2_5 (by omega) (by omega)
  by_cases cut9 : b≤9
  · exact from_band c28_2_7 (by omega) (by omega)
  by_cases cut16 : b≤16
  · exact from_band c28_2_10 (by omega) (by omega)
  exact from_band c28_2_17 (by omega) (by omega)

private theorem c28_3_1 : band 28 3 1 1=true := by decide +kernel
private theorem c28_3_2 : band 28 3 2 2=true := by decide +kernel
private theorem c28_3_4 : band 28 3 4 2=true := by decide +kernel
private theorem c28_3_6 : band 28 3 6 3=true := by decide +kernel
private theorem c28_3_9 : band 28 3 9 7=true := by decide +kernel
private theorem c28_3_16 : band 28 3 16 7=true := by decide +kernel

private theorem a28_3 {b : ℕ} (lo : 1≤b) (hi : b≤22) :
    (rows 28 3 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c28_3_1 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c28_3_2 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c28_3_4 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c28_3_6 (by omega) (by omega)
  by_cases cut15 : b≤15
  · exact from_band c28_3_9 (by omega) (by omega)
  exact from_band c28_3_16 (by omega) (by omega)

private theorem c28_4_1 : band 28 4 1 2=true := by decide +kernel
private theorem c28_4_3 : band 28 4 3 2=true := by decide +kernel
private theorem c28_4_5 : band 28 4 5 3=true := by decide +kernel
private theorem c28_4_8 : band 28 4 8 7=true := by decide +kernel
private theorem c28_4_15 : band 28 4 15 7=true := by decide +kernel

private theorem a28_4 {b : ℕ} (lo : 1≤b) (hi : b≤21) :
    (rows 28 4 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c28_4_1 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c28_4_3 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c28_4_5 (by omega) (by omega)
  by_cases cut14 : b≤14
  · exact from_band c28_4_8 (by omega) (by omega)
  exact from_band c28_4_15 (by omega) (by omega)

private theorem c28_5_1 : band 28 5 1 2=true := by decide +kernel
private theorem c28_5_3 : band 28 5 3 3=true := by decide +kernel
private theorem c28_5_6 : band 28 5 6 5=true := by decide +kernel
private theorem c28_5_11 : band 28 5 11 10=true := by decide +kernel

private theorem a28_5 {b : ℕ} (lo : 1≤b) (hi : b≤20) :
    (rows 28 5 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c28_5_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c28_5_3 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c28_5_6 (by omega) (by omega)
  exact from_band c28_5_11 (by omega) (by omega)

private theorem c28_6_1 : band 28 6 1 2=true := by decide +kernel
private theorem c28_6_3 : band 28 6 3 3=true := by decide +kernel
private theorem c28_6_6 : band 28 6 6 7=true := by decide +kernel
private theorem c28_6_13 : band 28 6 13 7=true := by decide +kernel

private theorem a28_6 {b : ℕ} (lo : 1≤b) (hi : b≤19) :
    (rows 28 6 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c28_6_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c28_6_3 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c28_6_6 (by omega) (by omega)
  exact from_band c28_6_13 (by omega) (by omega)

private theorem c28_7_1 : band 28 7 1 3=true := by decide +kernel
private theorem c28_7_4 : band 28 7 4 5=true := by decide +kernel
private theorem c28_7_9 : band 28 7 9 10=true := by decide +kernel

private theorem a28_7 {b : ℕ} (lo : 1≤b) (hi : b≤18) :
    (rows 28 7 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c28_7_1 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c28_7_4 (by omega) (by omega)
  exact from_band c28_7_9 (by omega) (by omega)

private theorem c28_8_1 : band 28 8 1 3=true := by decide +kernel
private theorem c28_8_4 : band 28 8 4 7=true := by decide +kernel
private theorem c28_8_11 : band 28 8 11 7=true := by decide +kernel

private theorem a28_8 {b : ℕ} (lo : 1≤b) (hi : b≤17) :
    (rows 28 8 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c28_8_1 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c28_8_4 (by omega) (by omega)
  exact from_band c28_8_11 (by omega) (by omega)

private theorem c28_9_1 : band 28 9 1 4=true := by decide +kernel
private theorem c28_9_5 : band 28 9 5 12=true := by decide +kernel

private theorem a28_9 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 28 9 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c28_9_1 (by omega) (by omega)
  exact from_band c28_9_5 (by omega) (by omega)

private theorem c28_10_1 : band 28 10 1 5=true := by decide +kernel
private theorem c28_10_6 : band 28 10 6 10=true := by decide +kernel

private theorem a28_10 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 28 10 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c28_10_1 (by omega) (by omega)
  exact from_band c28_10_6 (by omega) (by omega)

private theorem c28_11_1 : band 28 11 1 7=true := by decide +kernel
private theorem c28_11_8 : band 28 11 8 7=true := by decide +kernel

private theorem a28_11 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 28 11 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c28_11_1 (by omega) (by omega)
  exact from_band c28_11_8 (by omega) (by omega)

private theorem c28_12_1 : band 28 12 1 13=true := by decide +kernel

private theorem a28_12 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 28 12 b).all (clears 6)=true := by
  exact from_band c28_12_1 (by omega) (by omega)

private theorem c28_13_1 : band 28 13 1 12=true := by decide +kernel

private theorem a28_13 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 28 13 b).all (clears 6)=true := by
  exact from_band c28_13_1 (by omega) (by omega)

private theorem c28_14_1 : band 28 14 1 11=true := by decide +kernel

private theorem a28_14 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 28 14 b).all (clears 6)=true := by
  exact from_band c28_14_1 (by omega) (by omega)

private theorem c28_15_1 : band 28 15 1 10=true := by decide +kernel

private theorem a28_15 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 28 15 b).all (clears 6)=true := by
  exact from_band c28_15_1 (by omega) (by omega)

private theorem c28_16_1 : band 28 16 1 9=true := by decide +kernel

private theorem a28_16 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 28 16 b).all (clears 6)=true := by
  exact from_band c28_16_1 (by omega) (by omega)

private theorem c28_17_1 : band 28 17 1 8=true := by decide +kernel

private theorem a28_17 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 28 17 b).all (clears 6)=true := by
  exact from_band c28_17_1 (by omega) (by omega)

private theorem c28_18_1 : band 28 18 1 7=true := by decide +kernel

private theorem a28_18 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 28 18 b).all (clears 6)=true := by
  exact from_band c28_18_1 (by omega) (by omega)

private theorem c28_19_1 : band 28 19 1 6=true := by decide +kernel

private theorem a28_19 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 28 19 b).all (clears 6)=true := by
  exact from_band c28_19_1 (by omega) (by omega)

private theorem c28_20_1 : band 28 20 1 5=true := by decide +kernel

private theorem a28_20 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 28 20 b).all (clears 6)=true := by
  exact from_band c28_20_1 (by omega) (by omega)

private theorem c28_21_1 : band 28 21 1 4=true := by decide +kernel

private theorem a28_21 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 28 21 b).all (clears 6)=true := by
  exact from_band c28_21_1 (by omega) (by omega)

private theorem c28_22_1 : band 28 22 1 3=true := by decide +kernel

private theorem a28_22 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 28 22 b).all (clears 6)=true := by
  exact from_band c28_22_1 (by omega) (by omega)

private theorem c28_23_1 : band 28 23 1 2=true := by decide +kernel

private theorem a28_23 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 28 23 b).all (clears 6)=true := by
  exact from_band c28_23_1 (by omega) (by omega)

private theorem c28_24_1 : band 28 24 1 1=true := by decide +kernel

private theorem a28_24 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 28 24 b).all (clears 6)=true := by
  exact from_band c28_24_1 (by omega) (by omega)

private theorem phase28 {a b : ℕ} (ha : 1≤a) (ua : a≤24) (hb : 1≤b) (ub : b≤28-a-3) :
    (rows 28 a b).all (clears 6)=true := by
  interval_cases a
  · exact a28_1 hb ub
  · exact a28_2 hb ub
  · exact a28_3 hb ub
  · exact a28_4 hb ub
  · exact a28_5 hb ub
  · exact a28_6 hb ub
  · exact a28_7 hb ub
  · exact a28_8 hb ub
  · exact a28_9 hb ub
  · exact a28_10 hb ub
  · exact a28_11 hb ub
  · exact a28_12 hb ub
  · exact a28_13 hb ub
  · exact a28_14 hb ub
  · exact a28_15 hb ub
  · exact a28_16 hb ub
  · exact a28_17 hb ub
  · exact a28_18 hb ub
  · exact a28_19 hb ub
  · exact a28_20 hb ub
  · exact a28_21 hb ub
  · exact a28_22 hb ub
  · exact a28_23 hb ub
  · exact a28_24 hb ub

theorem valid {N a b : ℕ} (lo : 27≤N) (hi : N≤28) (ha : 1≤a) (ua : a≤N-4)
    (hb : 1≤b) (ub : b≤N-a-3) : (rows N a b).all (clears 6)=true := by
  interval_cases N
  · exact phase27 ha ua hb ub
  · exact phase28 ha ua hb ub

end NineEvenRangeB
