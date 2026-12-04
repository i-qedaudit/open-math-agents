import NineEvenCandidates

/-! Bounded kernel checks on compositions of the half-mass. -/
namespace NineEvenRangeE
open NineEvenCandidates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem c32_1_1 : band 32 1 1 1=true := by decide +kernel
private theorem c32_1_2 : band 32 1 2 1=true := by decide +kernel
private theorem c32_1_3 : band 32 1 3 1=true := by decide +kernel
private theorem c32_1_4 : band 32 1 4 1=true := by decide +kernel
private theorem c32_1_5 : band 32 1 5 1=true := by decide +kernel
private theorem c32_1_6 : band 32 1 6 1=true := by decide +kernel
private theorem c32_1_7 : band 32 1 7 1=true := by decide +kernel
private theorem c32_1_8 : band 32 1 8 2=true := by decide +kernel
private theorem c32_1_10 : band 32 1 10 2=true := by decide +kernel
private theorem c32_1_12 : band 32 1 12 3=true := by decide +kernel
private theorem c32_1_15 : band 32 1 15 7=true := by decide +kernel
private theorem c32_1_22 : band 32 1 22 7=true := by decide +kernel

private theorem a32_1 {b : ℕ} (lo : 1≤b) (hi : b≤28) :
    (rows 32 1 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c32_1_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c32_1_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c32_1_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c32_1_4 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c32_1_5 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c32_1_6 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c32_1_7 (by omega) (by omega)
  by_cases cut9 : b≤9
  · exact from_band c32_1_8 (by omega) (by omega)
  by_cases cut11 : b≤11
  · exact from_band c32_1_10 (by omega) (by omega)
  by_cases cut14 : b≤14
  · exact from_band c32_1_12 (by omega) (by omega)
  by_cases cut21 : b≤21
  · exact from_band c32_1_15 (by omega) (by omega)
  exact from_band c32_1_22 (by omega) (by omega)

private theorem c32_2_1 : band 32 2 1 1=true := by decide +kernel
private theorem c32_2_2 : band 32 2 2 1=true := by decide +kernel
private theorem c32_2_3 : band 32 2 3 1=true := by decide +kernel
private theorem c32_2_4 : band 32 2 4 1=true := by decide +kernel
private theorem c32_2_5 : band 32 2 5 1=true := by decide +kernel
private theorem c32_2_6 : band 32 2 6 1=true := by decide +kernel
private theorem c32_2_7 : band 32 2 7 2=true := by decide +kernel
private theorem c32_2_9 : band 32 2 9 2=true := by decide +kernel
private theorem c32_2_11 : band 32 2 11 3=true := by decide +kernel
private theorem c32_2_14 : band 32 2 14 7=true := by decide +kernel
private theorem c32_2_21 : band 32 2 21 7=true := by decide +kernel

private theorem a32_2 {b : ℕ} (lo : 1≤b) (hi : b≤27) :
    (rows 32 2 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c32_2_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c32_2_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c32_2_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c32_2_4 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c32_2_5 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c32_2_6 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c32_2_7 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c32_2_9 (by omega) (by omega)
  by_cases cut13 : b≤13
  · exact from_band c32_2_11 (by omega) (by omega)
  by_cases cut20 : b≤20
  · exact from_band c32_2_14 (by omega) (by omega)
  exact from_band c32_2_21 (by omega) (by omega)

private theorem c32_3_1 : band 32 3 1 1=true := by decide +kernel
private theorem c32_3_2 : band 32 3 2 1=true := by decide +kernel
private theorem c32_3_3 : band 32 3 3 1=true := by decide +kernel
private theorem c32_3_4 : band 32 3 4 1=true := by decide +kernel
private theorem c32_3_5 : band 32 3 5 1=true := by decide +kernel
private theorem c32_3_6 : band 32 3 6 2=true := by decide +kernel
private theorem c32_3_8 : band 32 3 8 2=true := by decide +kernel
private theorem c32_3_10 : band 32 3 10 3=true := by decide +kernel
private theorem c32_3_13 : band 32 3 13 7=true := by decide +kernel
private theorem c32_3_20 : band 32 3 20 7=true := by decide +kernel

private theorem a32_3 {b : ℕ} (lo : 1≤b) (hi : b≤26) :
    (rows 32 3 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c32_3_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c32_3_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c32_3_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c32_3_4 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c32_3_5 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c32_3_6 (by omega) (by omega)
  by_cases cut9 : b≤9
  · exact from_band c32_3_8 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c32_3_10 (by omega) (by omega)
  by_cases cut19 : b≤19
  · exact from_band c32_3_13 (by omega) (by omega)
  exact from_band c32_3_20 (by omega) (by omega)

private theorem c32_4_1 : band 32 4 1 1=true := by decide +kernel
private theorem c32_4_2 : band 32 4 2 1=true := by decide +kernel
private theorem c32_4_3 : band 32 4 3 1=true := by decide +kernel
private theorem c32_4_4 : band 32 4 4 1=true := by decide +kernel
private theorem c32_4_5 : band 32 4 5 2=true := by decide +kernel
private theorem c32_4_7 : band 32 4 7 2=true := by decide +kernel
private theorem c32_4_9 : band 32 4 9 3=true := by decide +kernel
private theorem c32_4_12 : band 32 4 12 7=true := by decide +kernel
private theorem c32_4_19 : band 32 4 19 7=true := by decide +kernel

private theorem a32_4 {b : ℕ} (lo : 1≤b) (hi : b≤25) :
    (rows 32 4 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c32_4_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c32_4_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c32_4_3 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c32_4_4 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c32_4_5 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c32_4_7 (by omega) (by omega)
  by_cases cut11 : b≤11
  · exact from_band c32_4_9 (by omega) (by omega)
  by_cases cut18 : b≤18
  · exact from_band c32_4_12 (by omega) (by omega)
  exact from_band c32_4_19 (by omega) (by omega)

private theorem c32_5_1 : band 32 5 1 1=true := by decide +kernel
private theorem c32_5_2 : band 32 5 2 1=true := by decide +kernel
private theorem c32_5_3 : band 32 5 3 1=true := by decide +kernel
private theorem c32_5_4 : band 32 5 4 2=true := by decide +kernel
private theorem c32_5_6 : band 32 5 6 2=true := by decide +kernel
private theorem c32_5_8 : band 32 5 8 3=true := by decide +kernel
private theorem c32_5_11 : band 32 5 11 7=true := by decide +kernel
private theorem c32_5_18 : band 32 5 18 7=true := by decide +kernel

private theorem a32_5 {b : ℕ} (lo : 1≤b) (hi : b≤24) :
    (rows 32 5 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c32_5_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c32_5_2 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c32_5_3 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c32_5_4 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c32_5_6 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c32_5_8 (by omega) (by omega)
  by_cases cut17 : b≤17
  · exact from_band c32_5_11 (by omega) (by omega)
  exact from_band c32_5_18 (by omega) (by omega)

private theorem c32_6_1 : band 32 6 1 1=true := by decide +kernel
private theorem c32_6_2 : band 32 6 2 1=true := by decide +kernel
private theorem c32_6_3 : band 32 6 3 2=true := by decide +kernel
private theorem c32_6_5 : band 32 6 5 2=true := by decide +kernel
private theorem c32_6_7 : band 32 6 7 3=true := by decide +kernel
private theorem c32_6_10 : band 32 6 10 7=true := by decide +kernel
private theorem c32_6_17 : band 32 6 17 7=true := by decide +kernel

private theorem a32_6 {b : ℕ} (lo : 1≤b) (hi : b≤23) :
    (rows 32 6 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c32_6_1 (by omega) (by omega)
  by_cases cut2 : b≤2
  · exact from_band c32_6_2 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c32_6_3 (by omega) (by omega)
  by_cases cut6 : b≤6
  · exact from_band c32_6_5 (by omega) (by omega)
  by_cases cut9 : b≤9
  · exact from_band c32_6_7 (by omega) (by omega)
  by_cases cut16 : b≤16
  · exact from_band c32_6_10 (by omega) (by omega)
  exact from_band c32_6_17 (by omega) (by omega)

private theorem c32_7_1 : band 32 7 1 1=true := by decide +kernel
private theorem c32_7_2 : band 32 7 2 2=true := by decide +kernel
private theorem c32_7_4 : band 32 7 4 2=true := by decide +kernel
private theorem c32_7_6 : band 32 7 6 3=true := by decide +kernel
private theorem c32_7_9 : band 32 7 9 7=true := by decide +kernel
private theorem c32_7_16 : band 32 7 16 7=true := by decide +kernel

private theorem a32_7 {b : ℕ} (lo : 1≤b) (hi : b≤22) :
    (rows 32 7 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c32_7_1 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c32_7_2 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c32_7_4 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c32_7_6 (by omega) (by omega)
  by_cases cut15 : b≤15
  · exact from_band c32_7_9 (by omega) (by omega)
  exact from_band c32_7_16 (by omega) (by omega)

private theorem c32_8_1 : band 32 8 1 2=true := by decide +kernel
private theorem c32_8_3 : band 32 8 3 2=true := by decide +kernel
private theorem c32_8_5 : band 32 8 5 3=true := by decide +kernel
private theorem c32_8_8 : band 32 8 8 7=true := by decide +kernel
private theorem c32_8_15 : band 32 8 15 7=true := by decide +kernel

private theorem a32_8 {b : ℕ} (lo : 1≤b) (hi : b≤21) :
    (rows 32 8 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c32_8_1 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c32_8_3 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c32_8_5 (by omega) (by omega)
  by_cases cut14 : b≤14
  · exact from_band c32_8_8 (by omega) (by omega)
  exact from_band c32_8_15 (by omega) (by omega)

private theorem c32_9_1 : band 32 9 1 2=true := by decide +kernel
private theorem c32_9_3 : band 32 9 3 3=true := by decide +kernel
private theorem c32_9_6 : band 32 9 6 5=true := by decide +kernel
private theorem c32_9_11 : band 32 9 11 10=true := by decide +kernel

private theorem a32_9 {b : ℕ} (lo : 1≤b) (hi : b≤20) :
    (rows 32 9 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c32_9_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c32_9_3 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c32_9_6 (by omega) (by omega)
  exact from_band c32_9_11 (by omega) (by omega)

private theorem c32_10_1 : band 32 10 1 2=true := by decide +kernel
private theorem c32_10_3 : band 32 10 3 3=true := by decide +kernel
private theorem c32_10_6 : band 32 10 6 7=true := by decide +kernel
private theorem c32_10_13 : band 32 10 13 7=true := by decide +kernel

private theorem a32_10 {b : ℕ} (lo : 1≤b) (hi : b≤19) :
    (rows 32 10 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c32_10_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c32_10_3 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c32_10_6 (by omega) (by omega)
  exact from_band c32_10_13 (by omega) (by omega)

private theorem c32_11_1 : band 32 11 1 3=true := by decide +kernel
private theorem c32_11_4 : band 32 11 4 5=true := by decide +kernel
private theorem c32_11_9 : band 32 11 9 10=true := by decide +kernel

private theorem a32_11 {b : ℕ} (lo : 1≤b) (hi : b≤18) :
    (rows 32 11 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c32_11_1 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c32_11_4 (by omega) (by omega)
  exact from_band c32_11_9 (by omega) (by omega)

private theorem c32_12_1 : band 32 12 1 3=true := by decide +kernel
private theorem c32_12_4 : band 32 12 4 7=true := by decide +kernel
private theorem c32_12_11 : band 32 12 11 7=true := by decide +kernel

private theorem a32_12 {b : ℕ} (lo : 1≤b) (hi : b≤17) :
    (rows 32 12 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c32_12_1 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c32_12_4 (by omega) (by omega)
  exact from_band c32_12_11 (by omega) (by omega)

private theorem c32_13_1 : band 32 13 1 4=true := by decide +kernel
private theorem c32_13_5 : band 32 13 5 12=true := by decide +kernel

private theorem a32_13 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 32 13 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c32_13_1 (by omega) (by omega)
  exact from_band c32_13_5 (by omega) (by omega)

private theorem c32_14_1 : band 32 14 1 5=true := by decide +kernel
private theorem c32_14_6 : band 32 14 6 10=true := by decide +kernel

private theorem a32_14 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 32 14 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c32_14_1 (by omega) (by omega)
  exact from_band c32_14_6 (by omega) (by omega)

private theorem c32_15_1 : band 32 15 1 7=true := by decide +kernel
private theorem c32_15_8 : band 32 15 8 7=true := by decide +kernel

private theorem a32_15 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 32 15 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c32_15_1 (by omega) (by omega)
  exact from_band c32_15_8 (by omega) (by omega)

private theorem c32_16_1 : band 32 16 1 13=true := by decide +kernel

private theorem a32_16 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 32 16 b).all (clears 6)=true := by
  exact from_band c32_16_1 (by omega) (by omega)

private theorem c32_17_1 : band 32 17 1 12=true := by decide +kernel

private theorem a32_17 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 32 17 b).all (clears 6)=true := by
  exact from_band c32_17_1 (by omega) (by omega)

private theorem c32_18_1 : band 32 18 1 11=true := by decide +kernel

private theorem a32_18 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 32 18 b).all (clears 6)=true := by
  exact from_band c32_18_1 (by omega) (by omega)

private theorem c32_19_1 : band 32 19 1 10=true := by decide +kernel

private theorem a32_19 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 32 19 b).all (clears 6)=true := by
  exact from_band c32_19_1 (by omega) (by omega)

private theorem c32_20_1 : band 32 20 1 9=true := by decide +kernel

private theorem a32_20 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 32 20 b).all (clears 6)=true := by
  exact from_band c32_20_1 (by omega) (by omega)

private theorem c32_21_1 : band 32 21 1 8=true := by decide +kernel

private theorem a32_21 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 32 21 b).all (clears 6)=true := by
  exact from_band c32_21_1 (by omega) (by omega)

private theorem c32_22_1 : band 32 22 1 7=true := by decide +kernel

private theorem a32_22 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 32 22 b).all (clears 6)=true := by
  exact from_band c32_22_1 (by omega) (by omega)

private theorem c32_23_1 : band 32 23 1 6=true := by decide +kernel

private theorem a32_23 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 32 23 b).all (clears 6)=true := by
  exact from_band c32_23_1 (by omega) (by omega)

private theorem c32_24_1 : band 32 24 1 5=true := by decide +kernel

private theorem a32_24 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 32 24 b).all (clears 6)=true := by
  exact from_band c32_24_1 (by omega) (by omega)

private theorem c32_25_1 : band 32 25 1 4=true := by decide +kernel

private theorem a32_25 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 32 25 b).all (clears 6)=true := by
  exact from_band c32_25_1 (by omega) (by omega)

private theorem c32_26_1 : band 32 26 1 3=true := by decide +kernel

private theorem a32_26 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 32 26 b).all (clears 6)=true := by
  exact from_band c32_26_1 (by omega) (by omega)

private theorem c32_27_1 : band 32 27 1 2=true := by decide +kernel

private theorem a32_27 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 32 27 b).all (clears 6)=true := by
  exact from_band c32_27_1 (by omega) (by omega)

private theorem c32_28_1 : band 32 28 1 1=true := by decide +kernel

private theorem a32_28 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 32 28 b).all (clears 6)=true := by
  exact from_band c32_28_1 (by omega) (by omega)

private theorem phase32 {a b : ℕ} (ha : 1≤a) (ua : a≤28) (hb : 1≤b) (ub : b≤32-a-3) :
    (rows 32 a b).all (clears 6)=true := by
  interval_cases a
  · exact a32_1 hb ub
  · exact a32_2 hb ub
  · exact a32_3 hb ub
  · exact a32_4 hb ub
  · exact a32_5 hb ub
  · exact a32_6 hb ub
  · exact a32_7 hb ub
  · exact a32_8 hb ub
  · exact a32_9 hb ub
  · exact a32_10 hb ub
  · exact a32_11 hb ub
  · exact a32_12 hb ub
  · exact a32_13 hb ub
  · exact a32_14 hb ub
  · exact a32_15 hb ub
  · exact a32_16 hb ub
  · exact a32_17 hb ub
  · exact a32_18 hb ub
  · exact a32_19 hb ub
  · exact a32_20 hb ub
  · exact a32_21 hb ub
  · exact a32_22 hb ub
  · exact a32_23 hb ub
  · exact a32_24 hb ub
  · exact a32_25 hb ub
  · exact a32_26 hb ub
  · exact a32_27 hb ub
  · exact a32_28 hb ub

theorem valid {N a b : ℕ} (lo : 32≤N) (hi : N≤32) (ha : 1≤a) (ua : a≤N-4)
    (hb : 1≤b) (ub : b≤N-a-3) : (rows N a b).all (clears 6)=true := by
  interval_cases N
  · exact phase32 ha ua hb ub

end NineEvenRangeE
