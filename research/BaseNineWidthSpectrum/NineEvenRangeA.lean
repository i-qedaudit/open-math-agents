import NineEvenCandidates

/-! Bounded kernel checks on compositions of the half-mass. -/
namespace NineEvenRangeA
open NineEvenCandidates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem c24_1_1 : band 24 1 1 2=true := by decide +kernel
private theorem c24_1_3 : band 24 1 3 3=true := by decide +kernel
private theorem c24_1_6 : band 24 1 6 5=true := by decide +kernel
private theorem c24_1_11 : band 24 1 11 10=true := by decide +kernel

private theorem a24_1 {b : ℕ} (lo : 1≤b) (hi : b≤20) :
    (rows 24 1 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c24_1_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c24_1_3 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c24_1_6 (by omega) (by omega)
  exact from_band c24_1_11 (by omega) (by omega)

private theorem c24_2_1 : band 24 2 1 2=true := by decide +kernel
private theorem c24_2_3 : band 24 2 3 3=true := by decide +kernel
private theorem c24_2_6 : band 24 2 6 7=true := by decide +kernel
private theorem c24_2_13 : band 24 2 13 7=true := by decide +kernel

private theorem a24_2 {b : ℕ} (lo : 1≤b) (hi : b≤19) :
    (rows 24 2 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c24_2_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c24_2_3 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c24_2_6 (by omega) (by omega)
  exact from_band c24_2_13 (by omega) (by omega)

private theorem c24_3_1 : band 24 3 1 3=true := by decide +kernel
private theorem c24_3_4 : band 24 3 4 5=true := by decide +kernel
private theorem c24_3_9 : band 24 3 9 10=true := by decide +kernel

private theorem a24_3 {b : ℕ} (lo : 1≤b) (hi : b≤18) :
    (rows 24 3 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c24_3_1 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c24_3_4 (by omega) (by omega)
  exact from_band c24_3_9 (by omega) (by omega)

private theorem c24_4_1 : band 24 4 1 3=true := by decide +kernel
private theorem c24_4_4 : band 24 4 4 7=true := by decide +kernel
private theorem c24_4_11 : band 24 4 11 7=true := by decide +kernel

private theorem a24_4 {b : ℕ} (lo : 1≤b) (hi : b≤17) :
    (rows 24 4 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c24_4_1 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c24_4_4 (by omega) (by omega)
  exact from_band c24_4_11 (by omega) (by omega)

private theorem c24_5_1 : band 24 5 1 4=true := by decide +kernel
private theorem c24_5_5 : band 24 5 5 12=true := by decide +kernel

private theorem a24_5 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 24 5 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c24_5_1 (by omega) (by omega)
  exact from_band c24_5_5 (by omega) (by omega)

private theorem c24_6_1 : band 24 6 1 5=true := by decide +kernel
private theorem c24_6_6 : band 24 6 6 10=true := by decide +kernel

private theorem a24_6 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 24 6 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c24_6_1 (by omega) (by omega)
  exact from_band c24_6_6 (by omega) (by omega)

private theorem c24_7_1 : band 24 7 1 7=true := by decide +kernel
private theorem c24_7_8 : band 24 7 8 7=true := by decide +kernel

private theorem a24_7 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 24 7 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c24_7_1 (by omega) (by omega)
  exact from_band c24_7_8 (by omega) (by omega)

private theorem c24_8_1 : band 24 8 1 13=true := by decide +kernel

private theorem a24_8 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 24 8 b).all (clears 6)=true := by
  exact from_band c24_8_1 (by omega) (by omega)

private theorem c24_9_1 : band 24 9 1 12=true := by decide +kernel

private theorem a24_9 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 24 9 b).all (clears 6)=true := by
  exact from_band c24_9_1 (by omega) (by omega)

private theorem c24_10_1 : band 24 10 1 11=true := by decide +kernel

private theorem a24_10 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 24 10 b).all (clears 6)=true := by
  exact from_band c24_10_1 (by omega) (by omega)

private theorem c24_11_1 : band 24 11 1 10=true := by decide +kernel

private theorem a24_11 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 24 11 b).all (clears 6)=true := by
  exact from_band c24_11_1 (by omega) (by omega)

private theorem c24_12_1 : band 24 12 1 9=true := by decide +kernel

private theorem a24_12 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 24 12 b).all (clears 6)=true := by
  exact from_band c24_12_1 (by omega) (by omega)

private theorem c24_13_1 : band 24 13 1 8=true := by decide +kernel

private theorem a24_13 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 24 13 b).all (clears 6)=true := by
  exact from_band c24_13_1 (by omega) (by omega)

private theorem c24_14_1 : band 24 14 1 7=true := by decide +kernel

private theorem a24_14 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 24 14 b).all (clears 6)=true := by
  exact from_band c24_14_1 (by omega) (by omega)

private theorem c24_15_1 : band 24 15 1 6=true := by decide +kernel

private theorem a24_15 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 24 15 b).all (clears 6)=true := by
  exact from_band c24_15_1 (by omega) (by omega)

private theorem c24_16_1 : band 24 16 1 5=true := by decide +kernel

private theorem a24_16 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 24 16 b).all (clears 6)=true := by
  exact from_band c24_16_1 (by omega) (by omega)

private theorem c24_17_1 : band 24 17 1 4=true := by decide +kernel

private theorem a24_17 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 24 17 b).all (clears 6)=true := by
  exact from_band c24_17_1 (by omega) (by omega)

private theorem c24_18_1 : band 24 18 1 3=true := by decide +kernel

private theorem a24_18 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 24 18 b).all (clears 6)=true := by
  exact from_band c24_18_1 (by omega) (by omega)

private theorem c24_19_1 : band 24 19 1 2=true := by decide +kernel

private theorem a24_19 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 24 19 b).all (clears 6)=true := by
  exact from_band c24_19_1 (by omega) (by omega)

private theorem c24_20_1 : band 24 20 1 1=true := by decide +kernel

private theorem a24_20 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 24 20 b).all (clears 6)=true := by
  exact from_band c24_20_1 (by omega) (by omega)

private theorem phase24 {a b : ℕ} (ha : 1≤a) (ua : a≤20) (hb : 1≤b) (ub : b≤24-a-3) :
    (rows 24 a b).all (clears 6)=true := by
  interval_cases a
  · exact a24_1 hb ub
  · exact a24_2 hb ub
  · exact a24_3 hb ub
  · exact a24_4 hb ub
  · exact a24_5 hb ub
  · exact a24_6 hb ub
  · exact a24_7 hb ub
  · exact a24_8 hb ub
  · exact a24_9 hb ub
  · exact a24_10 hb ub
  · exact a24_11 hb ub
  · exact a24_12 hb ub
  · exact a24_13 hb ub
  · exact a24_14 hb ub
  · exact a24_15 hb ub
  · exact a24_16 hb ub
  · exact a24_17 hb ub
  · exact a24_18 hb ub
  · exact a24_19 hb ub
  · exact a24_20 hb ub

private theorem c25_1_1 : band 25 1 1 2=true := by decide +kernel
private theorem c25_1_3 : band 25 1 3 2=true := by decide +kernel
private theorem c25_1_5 : band 25 1 5 3=true := by decide +kernel
private theorem c25_1_8 : band 25 1 8 7=true := by decide +kernel
private theorem c25_1_15 : band 25 1 15 7=true := by decide +kernel

private theorem a25_1 {b : ℕ} (lo : 1≤b) (hi : b≤21) :
    (rows 25 1 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c25_1_1 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c25_1_3 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c25_1_5 (by omega) (by omega)
  by_cases cut14 : b≤14
  · exact from_band c25_1_8 (by omega) (by omega)
  exact from_band c25_1_15 (by omega) (by omega)

private theorem c25_2_1 : band 25 2 1 2=true := by decide +kernel
private theorem c25_2_3 : band 25 2 3 3=true := by decide +kernel
private theorem c25_2_6 : band 25 2 6 5=true := by decide +kernel
private theorem c25_2_11 : band 25 2 11 10=true := by decide +kernel

private theorem a25_2 {b : ℕ} (lo : 1≤b) (hi : b≤20) :
    (rows 25 2 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c25_2_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c25_2_3 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c25_2_6 (by omega) (by omega)
  exact from_band c25_2_11 (by omega) (by omega)

private theorem c25_3_1 : band 25 3 1 2=true := by decide +kernel
private theorem c25_3_3 : band 25 3 3 3=true := by decide +kernel
private theorem c25_3_6 : band 25 3 6 7=true := by decide +kernel
private theorem c25_3_13 : band 25 3 13 7=true := by decide +kernel

private theorem a25_3 {b : ℕ} (lo : 1≤b) (hi : b≤19) :
    (rows 25 3 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c25_3_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c25_3_3 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c25_3_6 (by omega) (by omega)
  exact from_band c25_3_13 (by omega) (by omega)

private theorem c25_4_1 : band 25 4 1 3=true := by decide +kernel
private theorem c25_4_4 : band 25 4 4 5=true := by decide +kernel
private theorem c25_4_9 : band 25 4 9 10=true := by decide +kernel

private theorem a25_4 {b : ℕ} (lo : 1≤b) (hi : b≤18) :
    (rows 25 4 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c25_4_1 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c25_4_4 (by omega) (by omega)
  exact from_band c25_4_9 (by omega) (by omega)

private theorem c25_5_1 : band 25 5 1 3=true := by decide +kernel
private theorem c25_5_4 : band 25 5 4 7=true := by decide +kernel
private theorem c25_5_11 : band 25 5 11 7=true := by decide +kernel

private theorem a25_5 {b : ℕ} (lo : 1≤b) (hi : b≤17) :
    (rows 25 5 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c25_5_1 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c25_5_4 (by omega) (by omega)
  exact from_band c25_5_11 (by omega) (by omega)

private theorem c25_6_1 : band 25 6 1 4=true := by decide +kernel
private theorem c25_6_5 : band 25 6 5 12=true := by decide +kernel

private theorem a25_6 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 25 6 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c25_6_1 (by omega) (by omega)
  exact from_band c25_6_5 (by omega) (by omega)

private theorem c25_7_1 : band 25 7 1 5=true := by decide +kernel
private theorem c25_7_6 : band 25 7 6 10=true := by decide +kernel

private theorem a25_7 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 25 7 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c25_7_1 (by omega) (by omega)
  exact from_band c25_7_6 (by omega) (by omega)

private theorem c25_8_1 : band 25 8 1 7=true := by decide +kernel
private theorem c25_8_8 : band 25 8 8 7=true := by decide +kernel

private theorem a25_8 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 25 8 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c25_8_1 (by omega) (by omega)
  exact from_band c25_8_8 (by omega) (by omega)

private theorem c25_9_1 : band 25 9 1 13=true := by decide +kernel

private theorem a25_9 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 25 9 b).all (clears 6)=true := by
  exact from_band c25_9_1 (by omega) (by omega)

private theorem c25_10_1 : band 25 10 1 12=true := by decide +kernel

private theorem a25_10 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 25 10 b).all (clears 6)=true := by
  exact from_band c25_10_1 (by omega) (by omega)

private theorem c25_11_1 : band 25 11 1 11=true := by decide +kernel

private theorem a25_11 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 25 11 b).all (clears 6)=true := by
  exact from_band c25_11_1 (by omega) (by omega)

private theorem c25_12_1 : band 25 12 1 10=true := by decide +kernel

private theorem a25_12 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 25 12 b).all (clears 6)=true := by
  exact from_band c25_12_1 (by omega) (by omega)

private theorem c25_13_1 : band 25 13 1 9=true := by decide +kernel

private theorem a25_13 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 25 13 b).all (clears 6)=true := by
  exact from_band c25_13_1 (by omega) (by omega)

private theorem c25_14_1 : band 25 14 1 8=true := by decide +kernel

private theorem a25_14 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 25 14 b).all (clears 6)=true := by
  exact from_band c25_14_1 (by omega) (by omega)

private theorem c25_15_1 : band 25 15 1 7=true := by decide +kernel

private theorem a25_15 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 25 15 b).all (clears 6)=true := by
  exact from_band c25_15_1 (by omega) (by omega)

private theorem c25_16_1 : band 25 16 1 6=true := by decide +kernel

private theorem a25_16 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 25 16 b).all (clears 6)=true := by
  exact from_band c25_16_1 (by omega) (by omega)

private theorem c25_17_1 : band 25 17 1 5=true := by decide +kernel

private theorem a25_17 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 25 17 b).all (clears 6)=true := by
  exact from_band c25_17_1 (by omega) (by omega)

private theorem c25_18_1 : band 25 18 1 4=true := by decide +kernel

private theorem a25_18 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 25 18 b).all (clears 6)=true := by
  exact from_band c25_18_1 (by omega) (by omega)

private theorem c25_19_1 : band 25 19 1 3=true := by decide +kernel

private theorem a25_19 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 25 19 b).all (clears 6)=true := by
  exact from_band c25_19_1 (by omega) (by omega)

private theorem c25_20_1 : band 25 20 1 2=true := by decide +kernel

private theorem a25_20 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 25 20 b).all (clears 6)=true := by
  exact from_band c25_20_1 (by omega) (by omega)

private theorem c25_21_1 : band 25 21 1 1=true := by decide +kernel

private theorem a25_21 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 25 21 b).all (clears 6)=true := by
  exact from_band c25_21_1 (by omega) (by omega)

private theorem phase25 {a b : ℕ} (ha : 1≤a) (ua : a≤21) (hb : 1≤b) (ub : b≤25-a-3) :
    (rows 25 a b).all (clears 6)=true := by
  interval_cases a
  · exact a25_1 hb ub
  · exact a25_2 hb ub
  · exact a25_3 hb ub
  · exact a25_4 hb ub
  · exact a25_5 hb ub
  · exact a25_6 hb ub
  · exact a25_7 hb ub
  · exact a25_8 hb ub
  · exact a25_9 hb ub
  · exact a25_10 hb ub
  · exact a25_11 hb ub
  · exact a25_12 hb ub
  · exact a25_13 hb ub
  · exact a25_14 hb ub
  · exact a25_15 hb ub
  · exact a25_16 hb ub
  · exact a25_17 hb ub
  · exact a25_18 hb ub
  · exact a25_19 hb ub
  · exact a25_20 hb ub
  · exact a25_21 hb ub

private theorem c26_1_1 : band 26 1 1 1=true := by decide +kernel
private theorem c26_1_2 : band 26 1 2 2=true := by decide +kernel
private theorem c26_1_4 : band 26 1 4 2=true := by decide +kernel
private theorem c26_1_6 : band 26 1 6 3=true := by decide +kernel
private theorem c26_1_9 : band 26 1 9 7=true := by decide +kernel
private theorem c26_1_16 : band 26 1 16 7=true := by decide +kernel

private theorem a26_1 {b : ℕ} (lo : 1≤b) (hi : b≤22) :
    (rows 26 1 b).all (clears 6)=true := by
  by_cases cut1 : b≤1
  · exact from_band c26_1_1 (by omega) (by omega)
  by_cases cut3 : b≤3
  · exact from_band c26_1_2 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c26_1_4 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c26_1_6 (by omega) (by omega)
  by_cases cut15 : b≤15
  · exact from_band c26_1_9 (by omega) (by omega)
  exact from_band c26_1_16 (by omega) (by omega)

private theorem c26_2_1 : band 26 2 1 2=true := by decide +kernel
private theorem c26_2_3 : band 26 2 3 2=true := by decide +kernel
private theorem c26_2_5 : band 26 2 5 3=true := by decide +kernel
private theorem c26_2_8 : band 26 2 8 7=true := by decide +kernel
private theorem c26_2_15 : band 26 2 15 7=true := by decide +kernel

private theorem a26_2 {b : ℕ} (lo : 1≤b) (hi : b≤21) :
    (rows 26 2 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c26_2_1 (by omega) (by omega)
  by_cases cut4 : b≤4
  · exact from_band c26_2_3 (by omega) (by omega)
  by_cases cut7 : b≤7
  · exact from_band c26_2_5 (by omega) (by omega)
  by_cases cut14 : b≤14
  · exact from_band c26_2_8 (by omega) (by omega)
  exact from_band c26_2_15 (by omega) (by omega)

private theorem c26_3_1 : band 26 3 1 2=true := by decide +kernel
private theorem c26_3_3 : band 26 3 3 3=true := by decide +kernel
private theorem c26_3_6 : band 26 3 6 5=true := by decide +kernel
private theorem c26_3_11 : band 26 3 11 10=true := by decide +kernel

private theorem a26_3 {b : ℕ} (lo : 1≤b) (hi : b≤20) :
    (rows 26 3 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c26_3_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c26_3_3 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c26_3_6 (by omega) (by omega)
  exact from_band c26_3_11 (by omega) (by omega)

private theorem c26_4_1 : band 26 4 1 2=true := by decide +kernel
private theorem c26_4_3 : band 26 4 3 3=true := by decide +kernel
private theorem c26_4_6 : band 26 4 6 7=true := by decide +kernel
private theorem c26_4_13 : band 26 4 13 7=true := by decide +kernel

private theorem a26_4 {b : ℕ} (lo : 1≤b) (hi : b≤19) :
    (rows 26 4 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c26_4_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c26_4_3 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c26_4_6 (by omega) (by omega)
  exact from_band c26_4_13 (by omega) (by omega)

private theorem c26_5_1 : band 26 5 1 3=true := by decide +kernel
private theorem c26_5_4 : band 26 5 4 5=true := by decide +kernel
private theorem c26_5_9 : band 26 5 9 10=true := by decide +kernel

private theorem a26_5 {b : ℕ} (lo : 1≤b) (hi : b≤18) :
    (rows 26 5 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c26_5_1 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c26_5_4 (by omega) (by omega)
  exact from_band c26_5_9 (by omega) (by omega)

private theorem c26_6_1 : band 26 6 1 3=true := by decide +kernel
private theorem c26_6_4 : band 26 6 4 7=true := by decide +kernel
private theorem c26_6_11 : band 26 6 11 7=true := by decide +kernel

private theorem a26_6 {b : ℕ} (lo : 1≤b) (hi : b≤17) :
    (rows 26 6 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c26_6_1 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c26_6_4 (by omega) (by omega)
  exact from_band c26_6_11 (by omega) (by omega)

private theorem c26_7_1 : band 26 7 1 4=true := by decide +kernel
private theorem c26_7_5 : band 26 7 5 12=true := by decide +kernel

private theorem a26_7 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 26 7 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c26_7_1 (by omega) (by omega)
  exact from_band c26_7_5 (by omega) (by omega)

private theorem c26_8_1 : band 26 8 1 5=true := by decide +kernel
private theorem c26_8_6 : band 26 8 6 10=true := by decide +kernel

private theorem a26_8 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 26 8 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c26_8_1 (by omega) (by omega)
  exact from_band c26_8_6 (by omega) (by omega)

private theorem c26_9_1 : band 26 9 1 7=true := by decide +kernel
private theorem c26_9_8 : band 26 9 8 7=true := by decide +kernel

private theorem a26_9 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 26 9 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c26_9_1 (by omega) (by omega)
  exact from_band c26_9_8 (by omega) (by omega)

private theorem c26_10_1 : band 26 10 1 13=true := by decide +kernel

private theorem a26_10 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 26 10 b).all (clears 6)=true := by
  exact from_band c26_10_1 (by omega) (by omega)

private theorem c26_11_1 : band 26 11 1 12=true := by decide +kernel

private theorem a26_11 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 26 11 b).all (clears 6)=true := by
  exact from_band c26_11_1 (by omega) (by omega)

private theorem c26_12_1 : band 26 12 1 11=true := by decide +kernel

private theorem a26_12 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 26 12 b).all (clears 6)=true := by
  exact from_band c26_12_1 (by omega) (by omega)

private theorem c26_13_1 : band 26 13 1 10=true := by decide +kernel

private theorem a26_13 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 26 13 b).all (clears 6)=true := by
  exact from_band c26_13_1 (by omega) (by omega)

private theorem c26_14_1 : band 26 14 1 9=true := by decide +kernel

private theorem a26_14 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 26 14 b).all (clears 6)=true := by
  exact from_band c26_14_1 (by omega) (by omega)

private theorem c26_15_1 : band 26 15 1 8=true := by decide +kernel

private theorem a26_15 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 26 15 b).all (clears 6)=true := by
  exact from_band c26_15_1 (by omega) (by omega)

private theorem c26_16_1 : band 26 16 1 7=true := by decide +kernel

private theorem a26_16 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 26 16 b).all (clears 6)=true := by
  exact from_band c26_16_1 (by omega) (by omega)

private theorem c26_17_1 : band 26 17 1 6=true := by decide +kernel

private theorem a26_17 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 26 17 b).all (clears 6)=true := by
  exact from_band c26_17_1 (by omega) (by omega)

private theorem c26_18_1 : band 26 18 1 5=true := by decide +kernel

private theorem a26_18 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 26 18 b).all (clears 6)=true := by
  exact from_band c26_18_1 (by omega) (by omega)

private theorem c26_19_1 : band 26 19 1 4=true := by decide +kernel

private theorem a26_19 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 26 19 b).all (clears 6)=true := by
  exact from_band c26_19_1 (by omega) (by omega)

private theorem c26_20_1 : band 26 20 1 3=true := by decide +kernel

private theorem a26_20 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 26 20 b).all (clears 6)=true := by
  exact from_band c26_20_1 (by omega) (by omega)

private theorem c26_21_1 : band 26 21 1 2=true := by decide +kernel

private theorem a26_21 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 26 21 b).all (clears 6)=true := by
  exact from_band c26_21_1 (by omega) (by omega)

private theorem c26_22_1 : band 26 22 1 1=true := by decide +kernel

private theorem a26_22 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 26 22 b).all (clears 6)=true := by
  exact from_band c26_22_1 (by omega) (by omega)

private theorem phase26 {a b : ℕ} (ha : 1≤a) (ua : a≤22) (hb : 1≤b) (ub : b≤26-a-3) :
    (rows 26 a b).all (clears 6)=true := by
  interval_cases a
  · exact a26_1 hb ub
  · exact a26_2 hb ub
  · exact a26_3 hb ub
  · exact a26_4 hb ub
  · exact a26_5 hb ub
  · exact a26_6 hb ub
  · exact a26_7 hb ub
  · exact a26_8 hb ub
  · exact a26_9 hb ub
  · exact a26_10 hb ub
  · exact a26_11 hb ub
  · exact a26_12 hb ub
  · exact a26_13 hb ub
  · exact a26_14 hb ub
  · exact a26_15 hb ub
  · exact a26_16 hb ub
  · exact a26_17 hb ub
  · exact a26_18 hb ub
  · exact a26_19 hb ub
  · exact a26_20 hb ub
  · exact a26_21 hb ub
  · exact a26_22 hb ub

theorem valid {N a b : ℕ} (lo : 24≤N) (hi : N≤26) (ha : 1≤a) (ua : a≤N-4)
    (hb : 1≤b) (ub : b≤N-a-3) : (rows N a b).all (clears 6)=true := by
  interval_cases N
  · exact phase24 ha ua hb ub
  · exact phase25 ha ua hb ub
  · exact phase26 ha ua hb ub

end NineEvenRangeA
