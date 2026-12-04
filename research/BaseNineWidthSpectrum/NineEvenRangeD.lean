import NineEvenCandidates

/-! Bounded kernel checks on compositions of the half-mass. -/
namespace NineEvenRangeD
open NineEvenCandidates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem c31_1_1 : band 31 1 1 1=true := by decide +kernel
private theorem c31_1_2 : band 31 1 2 1=true := by decide +kernel
private theorem c31_1_3 : band 31 1 3 1=true := by decide +kernel
private theorem c31_1_4 : band 31 1 4 1=true := by decide +kernel
private theorem c31_1_5 : band 31 1 5 1=true := by decide +kernel
private theorem c31_1_6 : band 31 1 6 1=true := by decide +kernel
private theorem c31_1_7 : band 31 1 7 2=true := by decide +kernel
private theorem c31_1_9 : band 31 1 9 2=true := by decide +kernel
private theorem c31_1_11 : band 31 1 11 3=true := by decide +kernel
private theorem c31_1_14 : band 31 1 14 7=true := by decide +kernel
private theorem c31_1_21 : band 31 1 21 7=true := by decide +kernel

private theorem a31_1 {b : ℕ} (lo : 1≤b) (hi : b≤27) :
    (rows 31 1 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c31_1_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c31_1_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c31_1_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c31_1_4 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c31_1_5 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c31_1_6 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c31_1_7 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c31_1_9 (by omega) (by omega)
  by_cases cut13 : b≤13
  · exact from_band c31_1_11 (by omega) (by omega)
  by_cases cut20 : b≤20
  · exact from_band c31_1_14 (by omega) (by omega)
  exact from_band c31_1_21 (by omega) (by omega)

private theorem c31_2_1 : band 31 2 1 1=true := by decide +kernel
private theorem c31_2_2 : band 31 2 2 1=true := by decide +kernel
private theorem c31_2_3 : band 31 2 3 1=true := by decide +kernel
private theorem c31_2_4 : band 31 2 4 1=true := by decide +kernel
private theorem c31_2_5 : band 31 2 5 1=true := by decide +kernel
private theorem c31_2_6 : band 31 2 6 2=true := by decide +kernel
private theorem c31_2_8 : band 31 2 8 2=true := by decide +kernel
private theorem c31_2_10 : band 31 2 10 3=true := by decide +kernel
private theorem c31_2_13 : band 31 2 13 7=true := by decide +kernel
private theorem c31_2_20 : band 31 2 20 7=true := by decide +kernel

private theorem a31_2 {b : ℕ} (lo : 1≤b) (hi : b≤26) :
    (rows 31 2 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c31_2_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c31_2_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c31_2_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c31_2_4 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c31_2_5 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c31_2_6 (by omega) (by omega)
  by_cases cut9 : b≤9
  · exact from_band c31_2_8 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c31_2_10 (by omega) (by omega)
  by_cases cut19 : b≤19
  · exact from_band c31_2_13 (by omega) (by omega)
  exact from_band c31_2_20 (by omega) (by omega)

private theorem c31_3_1 : band 31 3 1 1=true := by decide +kernel
private theorem c31_3_2 : band 31 3 2 1=true := by decide +kernel
private theorem c31_3_3 : band 31 3 3 1=true := by decide +kernel
private theorem c31_3_4 : band 31 3 4 1=true := by decide +kernel
private theorem c31_3_5 : band 31 3 5 2=true := by decide +kernel
private theorem c31_3_7 : band 31 3 7 2=true := by decide +kernel
private theorem c31_3_9 : band 31 3 9 3=true := by decide +kernel
private theorem c31_3_12 : band 31 3 12 7=true := by decide +kernel
private theorem c31_3_19 : band 31 3 19 7=true := by decide +kernel

private theorem a31_3 {b : ℕ} (lo : 1≤b) (hi : b≤25) :
    (rows 31 3 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c31_3_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c31_3_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c31_3_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c31_3_4 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c31_3_5 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c31_3_7 (by omega) (by omega)
  by_cases cut11 : b≤11
  · exact from_band c31_3_9 (by omega) (by omega)
  by_cases cut18 : b≤18
  · exact from_band c31_3_12 (by omega) (by omega)
  exact from_band c31_3_19 (by omega) (by omega)

private theorem c31_4_1 : band 31 4 1 1=true := by decide +kernel
private theorem c31_4_2 : band 31 4 2 1=true := by decide +kernel
private theorem c31_4_3 : band 31 4 3 1=true := by decide +kernel
private theorem c31_4_4 : band 31 4 4 2=true := by decide +kernel
private theorem c31_4_6 : band 31 4 6 2=true := by decide +kernel
private theorem c31_4_8 : band 31 4 8 3=true := by decide +kernel
private theorem c31_4_11 : band 31 4 11 7=true := by decide +kernel
private theorem c31_4_18 : band 31 4 18 7=true := by decide +kernel

private theorem a31_4 {b : ℕ} (lo : 1≤b) (hi : b≤24) :
    (rows 31 4 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c31_4_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c31_4_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c31_4_3 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c31_4_4 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c31_4_6 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c31_4_8 (by omega) (by omega)
  by_cases cut17 : b≤17
  · exact from_band c31_4_11 (by omega) (by omega)
  exact from_band c31_4_18 (by omega) (by omega)

private theorem c31_5_1 : band 31 5 1 1=true := by decide +kernel
private theorem c31_5_2 : band 31 5 2 1=true := by decide +kernel
private theorem c31_5_3 : band 31 5 3 2=true := by decide +kernel
private theorem c31_5_5 : band 31 5 5 2=true := by decide +kernel
private theorem c31_5_7 : band 31 5 7 3=true := by decide +kernel
private theorem c31_5_10 : band 31 5 10 7=true := by decide +kernel
private theorem c31_5_17 : band 31 5 17 7=true := by decide +kernel

private theorem a31_5 {b : ℕ} (lo : 1≤b) (hi : b≤23) :
    (rows 31 5 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c31_5_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c31_5_2 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c31_5_3 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c31_5_5 (by omega) (by omega)
  by_cases cut9 : b≤9
  · exact from_band c31_5_7 (by omega) (by omega)
  by_cases cut16 : b≤16
  · exact from_band c31_5_10 (by omega) (by omega)
  exact from_band c31_5_17 (by omega) (by omega)

private theorem c31_6_1 : band 31 6 1 1=true := by decide +kernel
private theorem c31_6_2 : band 31 6 2 2=true := by decide +kernel
private theorem c31_6_4 : band 31 6 4 2=true := by decide +kernel
private theorem c31_6_6 : band 31 6 6 3=true := by decide +kernel
private theorem c31_6_9 : band 31 6 9 7=true := by decide +kernel
private theorem c31_6_16 : band 31 6 16 7=true := by decide +kernel

private theorem a31_6 {b : ℕ} (lo : 1≤b) (hi : b≤22) :
    (rows 31 6 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c31_6_1 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c31_6_2 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c31_6_4 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c31_6_6 (by omega) (by omega)
  by_cases cut15 : b≤15
  · exact from_band c31_6_9 (by omega) (by omega)
  exact from_band c31_6_16 (by omega) (by omega)

private theorem c31_7_1 : band 31 7 1 2=true := by decide +kernel
private theorem c31_7_3 : band 31 7 3 2=true := by decide +kernel
private theorem c31_7_5 : band 31 7 5 3=true := by decide +kernel
private theorem c31_7_8 : band 31 7 8 7=true := by decide +kernel
private theorem c31_7_15 : band 31 7 15 7=true := by decide +kernel

private theorem a31_7 {b : ℕ} (lo : 1≤b) (hi : b≤21) :
    (rows 31 7 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c31_7_1 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c31_7_3 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c31_7_5 (by omega) (by omega)
  by_cases cut14 : b≤14
  · exact from_band c31_7_8 (by omega) (by omega)
  exact from_band c31_7_15 (by omega) (by omega)

private theorem c31_8_1 : band 31 8 1 2=true := by decide +kernel
private theorem c31_8_3 : band 31 8 3 3=true := by decide +kernel
private theorem c31_8_6 : band 31 8 6 5=true := by decide +kernel
private theorem c31_8_11 : band 31 8 11 10=true := by decide +kernel

private theorem a31_8 {b : ℕ} (lo : 1≤b) (hi : b≤20) :
    (rows 31 8 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c31_8_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c31_8_3 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c31_8_6 (by omega) (by omega)
  exact from_band c31_8_11 (by omega) (by omega)

private theorem c31_9_1 : band 31 9 1 2=true := by decide +kernel
private theorem c31_9_3 : band 31 9 3 3=true := by decide +kernel
private theorem c31_9_6 : band 31 9 6 7=true := by decide +kernel
private theorem c31_9_13 : band 31 9 13 7=true := by decide +kernel

private theorem a31_9 {b : ℕ} (lo : 1≤b) (hi : b≤19) :
    (rows 31 9 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c31_9_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c31_9_3 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c31_9_6 (by omega) (by omega)
  exact from_band c31_9_13 (by omega) (by omega)

private theorem c31_10_1 : band 31 10 1 3=true := by decide +kernel
private theorem c31_10_4 : band 31 10 4 5=true := by decide +kernel
private theorem c31_10_9 : band 31 10 9 10=true := by decide +kernel

private theorem a31_10 {b : ℕ} (lo : 1≤b) (hi : b≤18) :
    (rows 31 10 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c31_10_1 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c31_10_4 (by omega) (by omega)
  exact from_band c31_10_9 (by omega) (by omega)

private theorem c31_11_1 : band 31 11 1 3=true := by decide +kernel
private theorem c31_11_4 : band 31 11 4 7=true := by decide +kernel
private theorem c31_11_11 : band 31 11 11 7=true := by decide +kernel

private theorem a31_11 {b : ℕ} (lo : 1≤b) (hi : b≤17) :
    (rows 31 11 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c31_11_1 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c31_11_4 (by omega) (by omega)
  exact from_band c31_11_11 (by omega) (by omega)

private theorem c31_12_1 : band 31 12 1 4=true := by decide +kernel
private theorem c31_12_5 : band 31 12 5 12=true := by decide +kernel

private theorem a31_12 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 31 12 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c31_12_1 (by omega) (by omega)
  exact from_band c31_12_5 (by omega) (by omega)

private theorem c31_13_1 : band 31 13 1 5=true := by decide +kernel
private theorem c31_13_6 : band 31 13 6 10=true := by decide +kernel

private theorem a31_13 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 31 13 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c31_13_1 (by omega) (by omega)
  exact from_band c31_13_6 (by omega) (by omega)

private theorem c31_14_1 : band 31 14 1 7=true := by decide +kernel
private theorem c31_14_8 : band 31 14 8 7=true := by decide +kernel

private theorem a31_14 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 31 14 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c31_14_1 (by omega) (by omega)
  exact from_band c31_14_8 (by omega) (by omega)

private theorem c31_15_1 : band 31 15 1 13=true := by decide +kernel

private theorem a31_15 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 31 15 b).all (clears 6)=true := by
  exact from_band c31_15_1 (by omega) (by omega)

private theorem c31_16_1 : band 31 16 1 12=true := by decide +kernel

private theorem a31_16 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 31 16 b).all (clears 6)=true := by
  exact from_band c31_16_1 (by omega) (by omega)

private theorem c31_17_1 : band 31 17 1 11=true := by decide +kernel

private theorem a31_17 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 31 17 b).all (clears 6)=true := by
  exact from_band c31_17_1 (by omega) (by omega)

private theorem c31_18_1 : band 31 18 1 10=true := by decide +kernel

private theorem a31_18 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 31 18 b).all (clears 6)=true := by
  exact from_band c31_18_1 (by omega) (by omega)

private theorem c31_19_1 : band 31 19 1 9=true := by decide +kernel

private theorem a31_19 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 31 19 b).all (clears 6)=true := by
  exact from_band c31_19_1 (by omega) (by omega)

private theorem c31_20_1 : band 31 20 1 8=true := by decide +kernel

private theorem a31_20 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 31 20 b).all (clears 6)=true := by
  exact from_band c31_20_1 (by omega) (by omega)

private theorem c31_21_1 : band 31 21 1 7=true := by decide +kernel

private theorem a31_21 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 31 21 b).all (clears 6)=true := by
  exact from_band c31_21_1 (by omega) (by omega)

private theorem c31_22_1 : band 31 22 1 6=true := by decide +kernel

private theorem a31_22 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 31 22 b).all (clears 6)=true := by
  exact from_band c31_22_1 (by omega) (by omega)

private theorem c31_23_1 : band 31 23 1 5=true := by decide +kernel

private theorem a31_23 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 31 23 b).all (clears 6)=true := by
  exact from_band c31_23_1 (by omega) (by omega)

private theorem c31_24_1 : band 31 24 1 4=true := by decide +kernel

private theorem a31_24 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 31 24 b).all (clears 6)=true := by
  exact from_band c31_24_1 (by omega) (by omega)

private theorem c31_25_1 : band 31 25 1 3=true := by decide +kernel

private theorem a31_25 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 31 25 b).all (clears 6)=true := by
  exact from_band c31_25_1 (by omega) (by omega)

private theorem c31_26_1 : band 31 26 1 2=true := by decide +kernel

private theorem a31_26 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 31 26 b).all (clears 6)=true := by
  exact from_band c31_26_1 (by omega) (by omega)

private theorem c31_27_1 : band 31 27 1 1=true := by decide +kernel

private theorem a31_27 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 31 27 b).all (clears 6)=true := by
  exact from_band c31_27_1 (by omega) (by omega)

private theorem phase31 {a b : ℕ} (ha : 1≤a) (ua : a≤27) (hb : 1≤b) (ub : b≤31-a-3) :
    (rows 31 a b).all (clears 6)=true := by
  interval_cases a
  · exact a31_1 hb ub
  · exact a31_2 hb ub
  · exact a31_3 hb ub
  · exact a31_4 hb ub
  · exact a31_5 hb ub
  · exact a31_6 hb ub
  · exact a31_7 hb ub
  · exact a31_8 hb ub
  · exact a31_9 hb ub
  · exact a31_10 hb ub
  · exact a31_11 hb ub
  · exact a31_12 hb ub
  · exact a31_13 hb ub
  · exact a31_14 hb ub
  · exact a31_15 hb ub
  · exact a31_16 hb ub
  · exact a31_17 hb ub
  · exact a31_18 hb ub
  · exact a31_19 hb ub
  · exact a31_20 hb ub
  · exact a31_21 hb ub
  · exact a31_22 hb ub
  · exact a31_23 hb ub
  · exact a31_24 hb ub
  · exact a31_25 hb ub
  · exact a31_26 hb ub
  · exact a31_27 hb ub

theorem valid {N a b : ℕ} (lo : 31≤N) (hi : N≤31) (ha : 1≤a) (ua : a≤N-4)
    (hb : 1≤b) (ub : b≤N-a-3) : (rows N a b).all (clears 6)=true := by
  interval_cases N
  · exact phase31 ha ua hb ub

end NineEvenRangeD
