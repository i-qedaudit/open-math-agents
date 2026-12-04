import NineEvenCandidates

/-! Bounded kernel checks on compositions of the half-mass. -/
namespace NineEvenRangeF
open NineEvenCandidates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem c33_1_1 : band 33 1 1 1=true := by decide +kernel
private theorem c33_1_2 : band 33 1 2 1=true := by decide +kernel
private theorem c33_1_3 : band 33 1 3 1=true := by decide +kernel
private theorem c33_1_4 : band 33 1 4 1=true := by decide +kernel
private theorem c33_1_5 : band 33 1 5 1=true := by decide +kernel
private theorem c33_1_6 : band 33 1 6 1=true := by decide +kernel
private theorem c33_1_7 : band 33 1 7 1=true := by decide +kernel
private theorem c33_1_8 : band 33 1 8 1=true := by decide +kernel
private theorem c33_1_9 : band 33 1 9 2=true := by decide +kernel
private theorem c33_1_11 : band 33 1 11 2=true := by decide +kernel
private theorem c33_1_13 : band 33 1 13 3=true := by decide +kernel
private theorem c33_1_16 : band 33 1 16 7=true := by decide +kernel
private theorem c33_1_23 : band 33 1 23 7=true := by decide +kernel

private theorem a33_1 {b : ℕ} (lo : 1≤b) (hi : b≤29) :
    (rows 33 1 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c33_1_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c33_1_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c33_1_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c33_1_4 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c33_1_5 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c33_1_6 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c33_1_7 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c33_1_8 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c33_1_9 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c33_1_11 (by omega) (by omega)
  by_cases cut15 : b≤15
  · exact from_band c33_1_13 (by omega) (by omega)
  by_cases cut22 : b≤22
  · exact from_band c33_1_16 (by omega) (by omega)
  exact from_band c33_1_23 (by omega) (by omega)

private theorem c33_2_1 : band 33 2 1 1=true := by decide +kernel
private theorem c33_2_2 : band 33 2 2 1=true := by decide +kernel
private theorem c33_2_3 : band 33 2 3 1=true := by decide +kernel
private theorem c33_2_4 : band 33 2 4 1=true := by decide +kernel
private theorem c33_2_5 : band 33 2 5 1=true := by decide +kernel
private theorem c33_2_6 : band 33 2 6 1=true := by decide +kernel
private theorem c33_2_7 : band 33 2 7 1=true := by decide +kernel
private theorem c33_2_8 : band 33 2 8 2=true := by decide +kernel
private theorem c33_2_10 : band 33 2 10 2=true := by decide +kernel
private theorem c33_2_12 : band 33 2 12 3=true := by decide +kernel
private theorem c33_2_15 : band 33 2 15 7=true := by decide +kernel
private theorem c33_2_22 : band 33 2 22 7=true := by decide +kernel

private theorem a33_2 {b : ℕ} (lo : 1≤b) (hi : b≤28) :
    (rows 33 2 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c33_2_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c33_2_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c33_2_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c33_2_4 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c33_2_5 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c33_2_6 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c33_2_7 (by omega) (by omega)
  by_cases cut9 : b≤9
  · exact from_band c33_2_8 (by omega) (by omega)
  by_cases cut11 : b≤11
  · exact from_band c33_2_10 (by omega) (by omega)
  by_cases cut14 : b≤14
  · exact from_band c33_2_12 (by omega) (by omega)
  by_cases cut21 : b≤21
  · exact from_band c33_2_15 (by omega) (by omega)
  exact from_band c33_2_22 (by omega) (by omega)

private theorem c33_3_1 : band 33 3 1 1=true := by decide +kernel
private theorem c33_3_2 : band 33 3 2 1=true := by decide +kernel
private theorem c33_3_3 : band 33 3 3 1=true := by decide +kernel
private theorem c33_3_4 : band 33 3 4 1=true := by decide +kernel
private theorem c33_3_5 : band 33 3 5 1=true := by decide +kernel
private theorem c33_3_6 : band 33 3 6 1=true := by decide +kernel
private theorem c33_3_7 : band 33 3 7 2=true := by decide +kernel
private theorem c33_3_9 : band 33 3 9 2=true := by decide +kernel
private theorem c33_3_11 : band 33 3 11 3=true := by decide +kernel
private theorem c33_3_14 : band 33 3 14 7=true := by decide +kernel
private theorem c33_3_21 : band 33 3 21 7=true := by decide +kernel

private theorem a33_3 {b : ℕ} (lo : 1≤b) (hi : b≤27) :
    (rows 33 3 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c33_3_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c33_3_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c33_3_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c33_3_4 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c33_3_5 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c33_3_6 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c33_3_7 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c33_3_9 (by omega) (by omega)
  by_cases cut13 : b≤13
  · exact from_band c33_3_11 (by omega) (by omega)
  by_cases cut20 : b≤20
  · exact from_band c33_3_14 (by omega) (by omega)
  exact from_band c33_3_21 (by omega) (by omega)

private theorem c33_4_1 : band 33 4 1 1=true := by decide +kernel
private theorem c33_4_2 : band 33 4 2 1=true := by decide +kernel
private theorem c33_4_3 : band 33 4 3 1=true := by decide +kernel
private theorem c33_4_4 : band 33 4 4 1=true := by decide +kernel
private theorem c33_4_5 : band 33 4 5 1=true := by decide +kernel
private theorem c33_4_6 : band 33 4 6 2=true := by decide +kernel
private theorem c33_4_8 : band 33 4 8 2=true := by decide +kernel
private theorem c33_4_10 : band 33 4 10 3=true := by decide +kernel
private theorem c33_4_13 : band 33 4 13 7=true := by decide +kernel
private theorem c33_4_20 : band 33 4 20 7=true := by decide +kernel

private theorem a33_4 {b : ℕ} (lo : 1≤b) (hi : b≤26) :
    (rows 33 4 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c33_4_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c33_4_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c33_4_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c33_4_4 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c33_4_5 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c33_4_6 (by omega) (by omega)
  by_cases cut9 : b≤9
  · exact from_band c33_4_8 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c33_4_10 (by omega) (by omega)
  by_cases cut19 : b≤19
  · exact from_band c33_4_13 (by omega) (by omega)
  exact from_band c33_4_20 (by omega) (by omega)

private theorem c33_5_1 : band 33 5 1 1=true := by decide +kernel
private theorem c33_5_2 : band 33 5 2 1=true := by decide +kernel
private theorem c33_5_3 : band 33 5 3 1=true := by decide +kernel
private theorem c33_5_4 : band 33 5 4 1=true := by decide +kernel
private theorem c33_5_5 : band 33 5 5 2=true := by decide +kernel
private theorem c33_5_7 : band 33 5 7 2=true := by decide +kernel
private theorem c33_5_9 : band 33 5 9 3=true := by decide +kernel
private theorem c33_5_12 : band 33 5 12 7=true := by decide +kernel
private theorem c33_5_19 : band 33 5 19 7=true := by decide +kernel

private theorem a33_5 {b : ℕ} (lo : 1≤b) (hi : b≤25) :
    (rows 33 5 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c33_5_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c33_5_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c33_5_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c33_5_4 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c33_5_5 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c33_5_7 (by omega) (by omega)
  by_cases cut11 : b≤11
  · exact from_band c33_5_9 (by omega) (by omega)
  by_cases cut18 : b≤18
  · exact from_band c33_5_12 (by omega) (by omega)
  exact from_band c33_5_19 (by omega) (by omega)

private theorem c33_6_1 : band 33 6 1 1=true := by decide +kernel
private theorem c33_6_2 : band 33 6 2 1=true := by decide +kernel
private theorem c33_6_3 : band 33 6 3 1=true := by decide +kernel
private theorem c33_6_4 : band 33 6 4 2=true := by decide +kernel
private theorem c33_6_6 : band 33 6 6 2=true := by decide +kernel
private theorem c33_6_8 : band 33 6 8 3=true := by decide +kernel
private theorem c33_6_11 : band 33 6 11 7=true := by decide +kernel
private theorem c33_6_18 : band 33 6 18 7=true := by decide +kernel

private theorem a33_6 {b : ℕ} (lo : 1≤b) (hi : b≤24) :
    (rows 33 6 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c33_6_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c33_6_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c33_6_3 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c33_6_4 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c33_6_6 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c33_6_8 (by omega) (by omega)
  by_cases cut17 : b≤17
  · exact from_band c33_6_11 (by omega) (by omega)
  exact from_band c33_6_18 (by omega) (by omega)

private theorem c33_7_1 : band 33 7 1 1=true := by decide +kernel
private theorem c33_7_2 : band 33 7 2 1=true := by decide +kernel
private theorem c33_7_3 : band 33 7 3 2=true := by decide +kernel
private theorem c33_7_5 : band 33 7 5 2=true := by decide +kernel
private theorem c33_7_7 : band 33 7 7 3=true := by decide +kernel
private theorem c33_7_10 : band 33 7 10 7=true := by decide +kernel
private theorem c33_7_17 : band 33 7 17 7=true := by decide +kernel

private theorem a33_7 {b : ℕ} (lo : 1≤b) (hi : b≤23) :
    (rows 33 7 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c33_7_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c33_7_2 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c33_7_3 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c33_7_5 (by omega) (by omega)
  by_cases cut9 : b≤9
  · exact from_band c33_7_7 (by omega) (by omega)
  by_cases cut16 : b≤16
  · exact from_band c33_7_10 (by omega) (by omega)
  exact from_band c33_7_17 (by omega) (by omega)

private theorem c33_8_1 : band 33 8 1 1=true := by decide +kernel
private theorem c33_8_2 : band 33 8 2 2=true := by decide +kernel
private theorem c33_8_4 : band 33 8 4 2=true := by decide +kernel
private theorem c33_8_6 : band 33 8 6 3=true := by decide +kernel
private theorem c33_8_9 : band 33 8 9 7=true := by decide +kernel
private theorem c33_8_16 : band 33 8 16 7=true := by decide +kernel

private theorem a33_8 {b : ℕ} (lo : 1≤b) (hi : b≤22) :
    (rows 33 8 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c33_8_1 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c33_8_2 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c33_8_4 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c33_8_6 (by omega) (by omega)
  by_cases cut15 : b≤15
  · exact from_band c33_8_9 (by omega) (by omega)
  exact from_band c33_8_16 (by omega) (by omega)

private theorem c33_9_1 : band 33 9 1 2=true := by decide +kernel
private theorem c33_9_3 : band 33 9 3 2=true := by decide +kernel
private theorem c33_9_5 : band 33 9 5 3=true := by decide +kernel
private theorem c33_9_8 : band 33 9 8 7=true := by decide +kernel
private theorem c33_9_15 : band 33 9 15 7=true := by decide +kernel

private theorem a33_9 {b : ℕ} (lo : 1≤b) (hi : b≤21) :
    (rows 33 9 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c33_9_1 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c33_9_3 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c33_9_5 (by omega) (by omega)
  by_cases cut14 : b≤14
  · exact from_band c33_9_8 (by omega) (by omega)
  exact from_band c33_9_15 (by omega) (by omega)

private theorem c33_10_1 : band 33 10 1 2=true := by decide +kernel
private theorem c33_10_3 : band 33 10 3 3=true := by decide +kernel
private theorem c33_10_6 : band 33 10 6 5=true := by decide +kernel
private theorem c33_10_11 : band 33 10 11 10=true := by decide +kernel

private theorem a33_10 {b : ℕ} (lo : 1≤b) (hi : b≤20) :
    (rows 33 10 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c33_10_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c33_10_3 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c33_10_6 (by omega) (by omega)
  exact from_band c33_10_11 (by omega) (by omega)

private theorem c33_11_1 : band 33 11 1 2=true := by decide +kernel
private theorem c33_11_3 : band 33 11 3 3=true := by decide +kernel
private theorem c33_11_6 : band 33 11 6 7=true := by decide +kernel
private theorem c33_11_13 : band 33 11 13 7=true := by decide +kernel

private theorem a33_11 {b : ℕ} (lo : 1≤b) (hi : b≤19) :
    (rows 33 11 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c33_11_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c33_11_3 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c33_11_6 (by omega) (by omega)
  exact from_band c33_11_13 (by omega) (by omega)

private theorem c33_12_1 : band 33 12 1 3=true := by decide +kernel
private theorem c33_12_4 : band 33 12 4 5=true := by decide +kernel
private theorem c33_12_9 : band 33 12 9 10=true := by decide +kernel

private theorem a33_12 {b : ℕ} (lo : 1≤b) (hi : b≤18) :
    (rows 33 12 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c33_12_1 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c33_12_4 (by omega) (by omega)
  exact from_band c33_12_9 (by omega) (by omega)

private theorem c33_13_1 : band 33 13 1 3=true := by decide +kernel
private theorem c33_13_4 : band 33 13 4 7=true := by decide +kernel
private theorem c33_13_11 : band 33 13 11 7=true := by decide +kernel

private theorem a33_13 {b : ℕ} (lo : 1≤b) (hi : b≤17) :
    (rows 33 13 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c33_13_1 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c33_13_4 (by omega) (by omega)
  exact from_band c33_13_11 (by omega) (by omega)

private theorem c33_14_1 : band 33 14 1 4=true := by decide +kernel
private theorem c33_14_5 : band 33 14 5 12=true := by decide +kernel

private theorem a33_14 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 33 14 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c33_14_1 (by omega) (by omega)
  exact from_band c33_14_5 (by omega) (by omega)

private theorem c33_15_1 : band 33 15 1 5=true := by decide +kernel
private theorem c33_15_6 : band 33 15 6 10=true := by decide +kernel

private theorem a33_15 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 33 15 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c33_15_1 (by omega) (by omega)
  exact from_band c33_15_6 (by omega) (by omega)

private theorem c33_16_1 : band 33 16 1 7=true := by decide +kernel
private theorem c33_16_8 : band 33 16 8 7=true := by decide +kernel

private theorem a33_16 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 33 16 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c33_16_1 (by omega) (by omega)
  exact from_band c33_16_8 (by omega) (by omega)

private theorem c33_17_1 : band 33 17 1 13=true := by decide +kernel

private theorem a33_17 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 33 17 b).all (clears 6)=true := by
  exact from_band c33_17_1 (by omega) (by omega)

private theorem c33_18_1 : band 33 18 1 12=true := by decide +kernel

private theorem a33_18 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 33 18 b).all (clears 6)=true := by
  exact from_band c33_18_1 (by omega) (by omega)

private theorem c33_19_1 : band 33 19 1 11=true := by decide +kernel

private theorem a33_19 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 33 19 b).all (clears 6)=true := by
  exact from_band c33_19_1 (by omega) (by omega)

private theorem c33_20_1 : band 33 20 1 10=true := by decide +kernel

private theorem a33_20 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 33 20 b).all (clears 6)=true := by
  exact from_band c33_20_1 (by omega) (by omega)

private theorem c33_21_1 : band 33 21 1 9=true := by decide +kernel

private theorem a33_21 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 33 21 b).all (clears 6)=true := by
  exact from_band c33_21_1 (by omega) (by omega)

private theorem c33_22_1 : band 33 22 1 8=true := by decide +kernel

private theorem a33_22 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 33 22 b).all (clears 6)=true := by
  exact from_band c33_22_1 (by omega) (by omega)

private theorem c33_23_1 : band 33 23 1 7=true := by decide +kernel

private theorem a33_23 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 33 23 b).all (clears 6)=true := by
  exact from_band c33_23_1 (by omega) (by omega)

private theorem c33_24_1 : band 33 24 1 6=true := by decide +kernel

private theorem a33_24 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 33 24 b).all (clears 6)=true := by
  exact from_band c33_24_1 (by omega) (by omega)

private theorem c33_25_1 : band 33 25 1 5=true := by decide +kernel

private theorem a33_25 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 33 25 b).all (clears 6)=true := by
  exact from_band c33_25_1 (by omega) (by omega)

private theorem c33_26_1 : band 33 26 1 4=true := by decide +kernel

private theorem a33_26 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 33 26 b).all (clears 6)=true := by
  exact from_band c33_26_1 (by omega) (by omega)

private theorem c33_27_1 : band 33 27 1 3=true := by decide +kernel

private theorem a33_27 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 33 27 b).all (clears 6)=true := by
  exact from_band c33_27_1 (by omega) (by omega)

private theorem c33_28_1 : band 33 28 1 2=true := by decide +kernel

private theorem a33_28 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 33 28 b).all (clears 6)=true := by
  exact from_band c33_28_1 (by omega) (by omega)

private theorem c33_29_1 : band 33 29 1 1=true := by decide +kernel

private theorem a33_29 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 33 29 b).all (clears 6)=true := by
  exact from_band c33_29_1 (by omega) (by omega)

private theorem phase33 {a b : ℕ} (ha : 1≤a) (ua : a≤29) (hb : 1≤b) (ub : b≤33-a-3) :
    (rows 33 a b).all (clears 6)=true := by
  interval_cases a
  · exact a33_1 hb ub
  · exact a33_2 hb ub
  · exact a33_3 hb ub
  · exact a33_4 hb ub
  · exact a33_5 hb ub
  · exact a33_6 hb ub
  · exact a33_7 hb ub
  · exact a33_8 hb ub
  · exact a33_9 hb ub
  · exact a33_10 hb ub
  · exact a33_11 hb ub
  · exact a33_12 hb ub
  · exact a33_13 hb ub
  · exact a33_14 hb ub
  · exact a33_15 hb ub
  · exact a33_16 hb ub
  · exact a33_17 hb ub
  · exact a33_18 hb ub
  · exact a33_19 hb ub
  · exact a33_20 hb ub
  · exact a33_21 hb ub
  · exact a33_22 hb ub
  · exact a33_23 hb ub
  · exact a33_24 hb ub
  · exact a33_25 hb ub
  · exact a33_26 hb ub
  · exact a33_27 hb ub
  · exact a33_28 hb ub
  · exact a33_29 hb ub

theorem valid {N a b : ℕ} (lo : 33≤N) (hi : N≤33) (ha : 1≤a) (ua : a≤N-4)
    (hb : 1≤b) (ub : b≤N-a-3) : (rows N a b).all (clears 6)=true := by
  interval_cases N
  · exact phase33 ha ua hb ub

end NineEvenRangeF
