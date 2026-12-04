import NineEvenCandidates

/-! Bounded kernel checks on compositions of the half-mass. -/
namespace NineEvenLow
open NineEvenCandidates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem c5_1_1 : band 5 1 1 1=true := by decide +kernel

private theorem a5_1 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 5 1 b).all (clears 6)=true := by
  exact from_band c5_1_1 (by omega) (by omega)

private theorem phase5 {a b : ℕ} (ha : 1≤a) (ua : a≤1) (hb : 1≤b) (ub : b≤5-a-3) :
    (rows 5 a b).all (clears 6)=true := by
  interval_cases a
  · exact a5_1 hb ub

private theorem c6_1_1 : band 6 1 1 2=true := by decide +kernel

private theorem a6_1 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 6 1 b).all (clears 6)=true := by
  exact from_band c6_1_1 (by omega) (by omega)

private theorem c6_2_1 : band 6 2 1 1=true := by decide +kernel

private theorem a6_2 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 6 2 b).all (clears 6)=true := by
  exact from_band c6_2_1 (by omega) (by omega)

private theorem phase6 {a b : ℕ} (ha : 1≤a) (ua : a≤2) (hb : 1≤b) (ub : b≤6-a-3) :
    (rows 6 a b).all (clears 6)=true := by
  interval_cases a
  · exact a6_1 hb ub
  · exact a6_2 hb ub

private theorem c7_1_1 : band 7 1 1 3=true := by decide +kernel

private theorem a7_1 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 7 1 b).all (clears 6)=true := by
  exact from_band c7_1_1 (by omega) (by omega)

private theorem c7_2_1 : band 7 2 1 2=true := by decide +kernel

private theorem a7_2 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 7 2 b).all (clears 6)=true := by
  exact from_band c7_2_1 (by omega) (by omega)

private theorem c7_3_1 : band 7 3 1 1=true := by decide +kernel

private theorem a7_3 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 7 3 b).all (clears 6)=true := by
  exact from_band c7_3_1 (by omega) (by omega)

private theorem phase7 {a b : ℕ} (ha : 1≤a) (ua : a≤3) (hb : 1≤b) (ub : b≤7-a-3) :
    (rows 7 a b).all (clears 6)=true := by
  interval_cases a
  · exact a7_1 hb ub
  · exact a7_2 hb ub
  · exact a7_3 hb ub

private theorem c8_1_1 : band 8 1 1 4=true := by decide +kernel

private theorem a8_1 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 8 1 b).all (clears 6)=true := by
  exact from_band c8_1_1 (by omega) (by omega)

private theorem c8_2_1 : band 8 2 1 3=true := by decide +kernel

private theorem a8_2 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 8 2 b).all (clears 6)=true := by
  exact from_band c8_2_1 (by omega) (by omega)

private theorem c8_3_1 : band 8 3 1 2=true := by decide +kernel

private theorem a8_3 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 8 3 b).all (clears 6)=true := by
  exact from_band c8_3_1 (by omega) (by omega)

private theorem c8_4_1 : band 8 4 1 1=true := by decide +kernel

private theorem a8_4 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 8 4 b).all (clears 6)=true := by
  exact from_band c8_4_1 (by omega) (by omega)

private theorem phase8 {a b : ℕ} (ha : 1≤a) (ua : a≤4) (hb : 1≤b) (ub : b≤8-a-3) :
    (rows 8 a b).all (clears 6)=true := by
  interval_cases a
  · exact a8_1 hb ub
  · exact a8_2 hb ub
  · exact a8_3 hb ub
  · exact a8_4 hb ub

private theorem c9_1_1 : band 9 1 1 5=true := by decide +kernel

private theorem a9_1 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 9 1 b).all (clears 6)=true := by
  exact from_band c9_1_1 (by omega) (by omega)

private theorem c9_2_1 : band 9 2 1 4=true := by decide +kernel

private theorem a9_2 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 9 2 b).all (clears 6)=true := by
  exact from_band c9_2_1 (by omega) (by omega)

private theorem c9_3_1 : band 9 3 1 3=true := by decide +kernel

private theorem a9_3 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 9 3 b).all (clears 6)=true := by
  exact from_band c9_3_1 (by omega) (by omega)

private theorem c9_4_1 : band 9 4 1 2=true := by decide +kernel

private theorem a9_4 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 9 4 b).all (clears 6)=true := by
  exact from_band c9_4_1 (by omega) (by omega)

private theorem c9_5_1 : band 9 5 1 1=true := by decide +kernel

private theorem a9_5 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 9 5 b).all (clears 6)=true := by
  exact from_band c9_5_1 (by omega) (by omega)

private theorem phase9 {a b : ℕ} (ha : 1≤a) (ua : a≤5) (hb : 1≤b) (ub : b≤9-a-3) :
    (rows 9 a b).all (clears 6)=true := by
  interval_cases a
  · exact a9_1 hb ub
  · exact a9_2 hb ub
  · exact a9_3 hb ub
  · exact a9_4 hb ub
  · exact a9_5 hb ub

private theorem c10_1_1 : band 10 1 1 6=true := by decide +kernel

private theorem a10_1 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 10 1 b).all (clears 6)=true := by
  exact from_band c10_1_1 (by omega) (by omega)

private theorem c10_2_1 : band 10 2 1 5=true := by decide +kernel

private theorem a10_2 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 10 2 b).all (clears 6)=true := by
  exact from_band c10_2_1 (by omega) (by omega)

private theorem c10_3_1 : band 10 3 1 4=true := by decide +kernel

private theorem a10_3 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 10 3 b).all (clears 6)=true := by
  exact from_band c10_3_1 (by omega) (by omega)

private theorem c10_4_1 : band 10 4 1 3=true := by decide +kernel

private theorem a10_4 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 10 4 b).all (clears 6)=true := by
  exact from_band c10_4_1 (by omega) (by omega)

private theorem c10_5_1 : band 10 5 1 2=true := by decide +kernel

private theorem a10_5 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 10 5 b).all (clears 6)=true := by
  exact from_band c10_5_1 (by omega) (by omega)

private theorem c10_6_1 : band 10 6 1 1=true := by decide +kernel

private theorem a10_6 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 10 6 b).all (clears 6)=true := by
  exact from_band c10_6_1 (by omega) (by omega)

private theorem phase10 {a b : ℕ} (ha : 1≤a) (ua : a≤6) (hb : 1≤b) (ub : b≤10-a-3) :
    (rows 10 a b).all (clears 6)=true := by
  interval_cases a
  · exact a10_1 hb ub
  · exact a10_2 hb ub
  · exact a10_3 hb ub
  · exact a10_4 hb ub
  · exact a10_5 hb ub
  · exact a10_6 hb ub

private theorem c11_1_1 : band 11 1 1 7=true := by decide +kernel

private theorem a11_1 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 11 1 b).all (clears 6)=true := by
  exact from_band c11_1_1 (by omega) (by omega)

private theorem c11_2_1 : band 11 2 1 6=true := by decide +kernel

private theorem a11_2 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 11 2 b).all (clears 6)=true := by
  exact from_band c11_2_1 (by omega) (by omega)

private theorem c11_3_1 : band 11 3 1 5=true := by decide +kernel

private theorem a11_3 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 11 3 b).all (clears 6)=true := by
  exact from_band c11_3_1 (by omega) (by omega)

private theorem c11_4_1 : band 11 4 1 4=true := by decide +kernel

private theorem a11_4 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 11 4 b).all (clears 6)=true := by
  exact from_band c11_4_1 (by omega) (by omega)

private theorem c11_5_1 : band 11 5 1 3=true := by decide +kernel

private theorem a11_5 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 11 5 b).all (clears 6)=true := by
  exact from_band c11_5_1 (by omega) (by omega)

private theorem c11_6_1 : band 11 6 1 2=true := by decide +kernel

private theorem a11_6 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 11 6 b).all (clears 6)=true := by
  exact from_band c11_6_1 (by omega) (by omega)

private theorem c11_7_1 : band 11 7 1 1=true := by decide +kernel

private theorem a11_7 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 11 7 b).all (clears 6)=true := by
  exact from_band c11_7_1 (by omega) (by omega)

private theorem phase11 {a b : ℕ} (ha : 1≤a) (ua : a≤7) (hb : 1≤b) (ub : b≤11-a-3) :
    (rows 11 a b).all (clears 6)=true := by
  interval_cases a
  · exact a11_1 hb ub
  · exact a11_2 hb ub
  · exact a11_3 hb ub
  · exact a11_4 hb ub
  · exact a11_5 hb ub
  · exact a11_6 hb ub
  · exact a11_7 hb ub

private theorem c12_1_1 : band 12 1 1 8=true := by decide +kernel

private theorem a12_1 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 12 1 b).all (clears 6)=true := by
  exact from_band c12_1_1 (by omega) (by omega)

private theorem c12_2_1 : band 12 2 1 7=true := by decide +kernel

private theorem a12_2 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 12 2 b).all (clears 6)=true := by
  exact from_band c12_2_1 (by omega) (by omega)

private theorem c12_3_1 : band 12 3 1 6=true := by decide +kernel

private theorem a12_3 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 12 3 b).all (clears 6)=true := by
  exact from_band c12_3_1 (by omega) (by omega)

private theorem c12_4_1 : band 12 4 1 5=true := by decide +kernel

private theorem a12_4 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 12 4 b).all (clears 6)=true := by
  exact from_band c12_4_1 (by omega) (by omega)

private theorem c12_5_1 : band 12 5 1 4=true := by decide +kernel

private theorem a12_5 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 12 5 b).all (clears 6)=true := by
  exact from_band c12_5_1 (by omega) (by omega)

private theorem c12_6_1 : band 12 6 1 3=true := by decide +kernel

private theorem a12_6 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 12 6 b).all (clears 6)=true := by
  exact from_band c12_6_1 (by omega) (by omega)

private theorem c12_7_1 : band 12 7 1 2=true := by decide +kernel

private theorem a12_7 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 12 7 b).all (clears 6)=true := by
  exact from_band c12_7_1 (by omega) (by omega)

private theorem c12_8_1 : band 12 8 1 1=true := by decide +kernel

private theorem a12_8 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 12 8 b).all (clears 6)=true := by
  exact from_band c12_8_1 (by omega) (by omega)

private theorem phase12 {a b : ℕ} (ha : 1≤a) (ua : a≤8) (hb : 1≤b) (ub : b≤12-a-3) :
    (rows 12 a b).all (clears 6)=true := by
  interval_cases a
  · exact a12_1 hb ub
  · exact a12_2 hb ub
  · exact a12_3 hb ub
  · exact a12_4 hb ub
  · exact a12_5 hb ub
  · exact a12_6 hb ub
  · exact a12_7 hb ub
  · exact a12_8 hb ub

private theorem c13_1_1 : band 13 1 1 9=true := by decide +kernel

private theorem a13_1 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 13 1 b).all (clears 6)=true := by
  exact from_band c13_1_1 (by omega) (by omega)

private theorem c13_2_1 : band 13 2 1 8=true := by decide +kernel

private theorem a13_2 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 13 2 b).all (clears 6)=true := by
  exact from_band c13_2_1 (by omega) (by omega)

private theorem c13_3_1 : band 13 3 1 7=true := by decide +kernel

private theorem a13_3 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 13 3 b).all (clears 6)=true := by
  exact from_band c13_3_1 (by omega) (by omega)

private theorem c13_4_1 : band 13 4 1 6=true := by decide +kernel

private theorem a13_4 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 13 4 b).all (clears 6)=true := by
  exact from_band c13_4_1 (by omega) (by omega)

private theorem c13_5_1 : band 13 5 1 5=true := by decide +kernel

private theorem a13_5 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 13 5 b).all (clears 6)=true := by
  exact from_band c13_5_1 (by omega) (by omega)

private theorem c13_6_1 : band 13 6 1 4=true := by decide +kernel

private theorem a13_6 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 13 6 b).all (clears 6)=true := by
  exact from_band c13_6_1 (by omega) (by omega)

private theorem c13_7_1 : band 13 7 1 3=true := by decide +kernel

private theorem a13_7 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 13 7 b).all (clears 6)=true := by
  exact from_band c13_7_1 (by omega) (by omega)

private theorem c13_8_1 : band 13 8 1 2=true := by decide +kernel

private theorem a13_8 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 13 8 b).all (clears 6)=true := by
  exact from_band c13_8_1 (by omega) (by omega)

private theorem c13_9_1 : band 13 9 1 1=true := by decide +kernel

private theorem a13_9 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 13 9 b).all (clears 6)=true := by
  exact from_band c13_9_1 (by omega) (by omega)

private theorem phase13 {a b : ℕ} (ha : 1≤a) (ua : a≤9) (hb : 1≤b) (ub : b≤13-a-3) :
    (rows 13 a b).all (clears 6)=true := by
  interval_cases a
  · exact a13_1 hb ub
  · exact a13_2 hb ub
  · exact a13_3 hb ub
  · exact a13_4 hb ub
  · exact a13_5 hb ub
  · exact a13_6 hb ub
  · exact a13_7 hb ub
  · exact a13_8 hb ub
  · exact a13_9 hb ub

private theorem c14_1_1 : band 14 1 1 10=true := by decide +kernel

private theorem a14_1 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 14 1 b).all (clears 6)=true := by
  exact from_band c14_1_1 (by omega) (by omega)

private theorem c14_2_1 : band 14 2 1 9=true := by decide +kernel

private theorem a14_2 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 14 2 b).all (clears 6)=true := by
  exact from_band c14_2_1 (by omega) (by omega)

private theorem c14_3_1 : band 14 3 1 8=true := by decide +kernel

private theorem a14_3 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 14 3 b).all (clears 6)=true := by
  exact from_band c14_3_1 (by omega) (by omega)

private theorem c14_4_1 : band 14 4 1 7=true := by decide +kernel

private theorem a14_4 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 14 4 b).all (clears 6)=true := by
  exact from_band c14_4_1 (by omega) (by omega)

private theorem c14_5_1 : band 14 5 1 6=true := by decide +kernel

private theorem a14_5 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 14 5 b).all (clears 6)=true := by
  exact from_band c14_5_1 (by omega) (by omega)

private theorem c14_6_1 : band 14 6 1 5=true := by decide +kernel

private theorem a14_6 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 14 6 b).all (clears 6)=true := by
  exact from_band c14_6_1 (by omega) (by omega)

private theorem c14_7_1 : band 14 7 1 4=true := by decide +kernel

private theorem a14_7 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 14 7 b).all (clears 6)=true := by
  exact from_band c14_7_1 (by omega) (by omega)

private theorem c14_8_1 : band 14 8 1 3=true := by decide +kernel

private theorem a14_8 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 14 8 b).all (clears 6)=true := by
  exact from_band c14_8_1 (by omega) (by omega)

private theorem c14_9_1 : band 14 9 1 2=true := by decide +kernel

private theorem a14_9 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 14 9 b).all (clears 6)=true := by
  exact from_band c14_9_1 (by omega) (by omega)

private theorem c14_10_1 : band 14 10 1 1=true := by decide +kernel

private theorem a14_10 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 14 10 b).all (clears 6)=true := by
  exact from_band c14_10_1 (by omega) (by omega)

private theorem phase14 {a b : ℕ} (ha : 1≤a) (ua : a≤10) (hb : 1≤b) (ub : b≤14-a-3) :
    (rows 14 a b).all (clears 6)=true := by
  interval_cases a
  · exact a14_1 hb ub
  · exact a14_2 hb ub
  · exact a14_3 hb ub
  · exact a14_4 hb ub
  · exact a14_5 hb ub
  · exact a14_6 hb ub
  · exact a14_7 hb ub
  · exact a14_8 hb ub
  · exact a14_9 hb ub
  · exact a14_10 hb ub

private theorem c15_1_1 : band 15 1 1 11=true := by decide +kernel

private theorem a15_1 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 15 1 b).all (clears 6)=true := by
  exact from_band c15_1_1 (by omega) (by omega)

private theorem c15_2_1 : band 15 2 1 10=true := by decide +kernel

private theorem a15_2 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 15 2 b).all (clears 6)=true := by
  exact from_band c15_2_1 (by omega) (by omega)

private theorem c15_3_1 : band 15 3 1 9=true := by decide +kernel

private theorem a15_3 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 15 3 b).all (clears 6)=true := by
  exact from_band c15_3_1 (by omega) (by omega)

private theorem c15_4_1 : band 15 4 1 8=true := by decide +kernel

private theorem a15_4 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 15 4 b).all (clears 6)=true := by
  exact from_band c15_4_1 (by omega) (by omega)

private theorem c15_5_1 : band 15 5 1 7=true := by decide +kernel

private theorem a15_5 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 15 5 b).all (clears 6)=true := by
  exact from_band c15_5_1 (by omega) (by omega)

private theorem c15_6_1 : band 15 6 1 6=true := by decide +kernel

private theorem a15_6 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 15 6 b).all (clears 6)=true := by
  exact from_band c15_6_1 (by omega) (by omega)

private theorem c15_7_1 : band 15 7 1 5=true := by decide +kernel

private theorem a15_7 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 15 7 b).all (clears 6)=true := by
  exact from_band c15_7_1 (by omega) (by omega)

private theorem c15_8_1 : band 15 8 1 4=true := by decide +kernel

private theorem a15_8 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 15 8 b).all (clears 6)=true := by
  exact from_band c15_8_1 (by omega) (by omega)

private theorem c15_9_1 : band 15 9 1 3=true := by decide +kernel

private theorem a15_9 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 15 9 b).all (clears 6)=true := by
  exact from_band c15_9_1 (by omega) (by omega)

private theorem c15_10_1 : band 15 10 1 2=true := by decide +kernel

private theorem a15_10 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 15 10 b).all (clears 6)=true := by
  exact from_band c15_10_1 (by omega) (by omega)

private theorem c15_11_1 : band 15 11 1 1=true := by decide +kernel

private theorem a15_11 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 15 11 b).all (clears 6)=true := by
  exact from_band c15_11_1 (by omega) (by omega)

private theorem phase15 {a b : ℕ} (ha : 1≤a) (ua : a≤11) (hb : 1≤b) (ub : b≤15-a-3) :
    (rows 15 a b).all (clears 6)=true := by
  interval_cases a
  · exact a15_1 hb ub
  · exact a15_2 hb ub
  · exact a15_3 hb ub
  · exact a15_4 hb ub
  · exact a15_5 hb ub
  · exact a15_6 hb ub
  · exact a15_7 hb ub
  · exact a15_8 hb ub
  · exact a15_9 hb ub
  · exact a15_10 hb ub
  · exact a15_11 hb ub

private theorem c16_1_1 : band 16 1 1 12=true := by decide +kernel

private theorem a16_1 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 16 1 b).all (clears 6)=true := by
  exact from_band c16_1_1 (by omega) (by omega)

private theorem c16_2_1 : band 16 2 1 11=true := by decide +kernel

private theorem a16_2 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 16 2 b).all (clears 6)=true := by
  exact from_band c16_2_1 (by omega) (by omega)

private theorem c16_3_1 : band 16 3 1 10=true := by decide +kernel

private theorem a16_3 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 16 3 b).all (clears 6)=true := by
  exact from_band c16_3_1 (by omega) (by omega)

private theorem c16_4_1 : band 16 4 1 9=true := by decide +kernel

private theorem a16_4 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 16 4 b).all (clears 6)=true := by
  exact from_band c16_4_1 (by omega) (by omega)

private theorem c16_5_1 : band 16 5 1 8=true := by decide +kernel

private theorem a16_5 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 16 5 b).all (clears 6)=true := by
  exact from_band c16_5_1 (by omega) (by omega)

private theorem c16_6_1 : band 16 6 1 7=true := by decide +kernel

private theorem a16_6 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 16 6 b).all (clears 6)=true := by
  exact from_band c16_6_1 (by omega) (by omega)

private theorem c16_7_1 : band 16 7 1 6=true := by decide +kernel

private theorem a16_7 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 16 7 b).all (clears 6)=true := by
  exact from_band c16_7_1 (by omega) (by omega)

private theorem c16_8_1 : band 16 8 1 5=true := by decide +kernel

private theorem a16_8 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 16 8 b).all (clears 6)=true := by
  exact from_band c16_8_1 (by omega) (by omega)

private theorem c16_9_1 : band 16 9 1 4=true := by decide +kernel

private theorem a16_9 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 16 9 b).all (clears 6)=true := by
  exact from_band c16_9_1 (by omega) (by omega)

private theorem c16_10_1 : band 16 10 1 3=true := by decide +kernel

private theorem a16_10 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 16 10 b).all (clears 6)=true := by
  exact from_band c16_10_1 (by omega) (by omega)

private theorem c16_11_1 : band 16 11 1 2=true := by decide +kernel

private theorem a16_11 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 16 11 b).all (clears 6)=true := by
  exact from_band c16_11_1 (by omega) (by omega)

private theorem c16_12_1 : band 16 12 1 1=true := by decide +kernel

private theorem a16_12 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 16 12 b).all (clears 6)=true := by
  exact from_band c16_12_1 (by omega) (by omega)

private theorem phase16 {a b : ℕ} (ha : 1≤a) (ua : a≤12) (hb : 1≤b) (ub : b≤16-a-3) :
    (rows 16 a b).all (clears 6)=true := by
  interval_cases a
  · exact a16_1 hb ub
  · exact a16_2 hb ub
  · exact a16_3 hb ub
  · exact a16_4 hb ub
  · exact a16_5 hb ub
  · exact a16_6 hb ub
  · exact a16_7 hb ub
  · exact a16_8 hb ub
  · exact a16_9 hb ub
  · exact a16_10 hb ub
  · exact a16_11 hb ub
  · exact a16_12 hb ub

private theorem c17_1_1 : band 17 1 1 13=true := by decide +kernel

private theorem a17_1 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 17 1 b).all (clears 6)=true := by
  exact from_band c17_1_1 (by omega) (by omega)

private theorem c17_2_1 : band 17 2 1 12=true := by decide +kernel

private theorem a17_2 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 17 2 b).all (clears 6)=true := by
  exact from_band c17_2_1 (by omega) (by omega)

private theorem c17_3_1 : band 17 3 1 11=true := by decide +kernel

private theorem a17_3 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 17 3 b).all (clears 6)=true := by
  exact from_band c17_3_1 (by omega) (by omega)

private theorem c17_4_1 : band 17 4 1 10=true := by decide +kernel

private theorem a17_4 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 17 4 b).all (clears 6)=true := by
  exact from_band c17_4_1 (by omega) (by omega)

private theorem c17_5_1 : band 17 5 1 9=true := by decide +kernel

private theorem a17_5 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 17 5 b).all (clears 6)=true := by
  exact from_band c17_5_1 (by omega) (by omega)

private theorem c17_6_1 : band 17 6 1 8=true := by decide +kernel

private theorem a17_6 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 17 6 b).all (clears 6)=true := by
  exact from_band c17_6_1 (by omega) (by omega)

private theorem c17_7_1 : band 17 7 1 7=true := by decide +kernel

private theorem a17_7 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 17 7 b).all (clears 6)=true := by
  exact from_band c17_7_1 (by omega) (by omega)

private theorem c17_8_1 : band 17 8 1 6=true := by decide +kernel

private theorem a17_8 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 17 8 b).all (clears 6)=true := by
  exact from_band c17_8_1 (by omega) (by omega)

private theorem c17_9_1 : band 17 9 1 5=true := by decide +kernel

private theorem a17_9 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 17 9 b).all (clears 6)=true := by
  exact from_band c17_9_1 (by omega) (by omega)

private theorem c17_10_1 : band 17 10 1 4=true := by decide +kernel

private theorem a17_10 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 17 10 b).all (clears 6)=true := by
  exact from_band c17_10_1 (by omega) (by omega)

private theorem c17_11_1 : band 17 11 1 3=true := by decide +kernel

private theorem a17_11 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 17 11 b).all (clears 6)=true := by
  exact from_band c17_11_1 (by omega) (by omega)

private theorem c17_12_1 : band 17 12 1 2=true := by decide +kernel

private theorem a17_12 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 17 12 b).all (clears 6)=true := by
  exact from_band c17_12_1 (by omega) (by omega)

private theorem c17_13_1 : band 17 13 1 1=true := by decide +kernel

private theorem a17_13 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 17 13 b).all (clears 6)=true := by
  exact from_band c17_13_1 (by omega) (by omega)

private theorem phase17 {a b : ℕ} (ha : 1≤a) (ua : a≤13) (hb : 1≤b) (ub : b≤17-a-3) :
    (rows 17 a b).all (clears 6)=true := by
  interval_cases a
  · exact a17_1 hb ub
  · exact a17_2 hb ub
  · exact a17_3 hb ub
  · exact a17_4 hb ub
  · exact a17_5 hb ub
  · exact a17_6 hb ub
  · exact a17_7 hb ub
  · exact a17_8 hb ub
  · exact a17_9 hb ub
  · exact a17_10 hb ub
  · exact a17_11 hb ub
  · exact a17_12 hb ub
  · exact a17_13 hb ub

private theorem c18_1_1 : band 18 1 1 7=true := by decide +kernel
private theorem c18_1_8 : band 18 1 8 7=true := by decide +kernel

private theorem a18_1 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 18 1 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c18_1_1 (by omega) (by omega)
  exact from_band c18_1_8 (by omega) (by omega)

private theorem c18_2_1 : band 18 2 1 13=true := by decide +kernel

private theorem a18_2 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 18 2 b).all (clears 6)=true := by
  exact from_band c18_2_1 (by omega) (by omega)

private theorem c18_3_1 : band 18 3 1 12=true := by decide +kernel

private theorem a18_3 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 18 3 b).all (clears 6)=true := by
  exact from_band c18_3_1 (by omega) (by omega)

private theorem c18_4_1 : band 18 4 1 11=true := by decide +kernel

private theorem a18_4 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 18 4 b).all (clears 6)=true := by
  exact from_band c18_4_1 (by omega) (by omega)

private theorem c18_5_1 : band 18 5 1 10=true := by decide +kernel

private theorem a18_5 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 18 5 b).all (clears 6)=true := by
  exact from_band c18_5_1 (by omega) (by omega)

private theorem c18_6_1 : band 18 6 1 9=true := by decide +kernel

private theorem a18_6 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 18 6 b).all (clears 6)=true := by
  exact from_band c18_6_1 (by omega) (by omega)

private theorem c18_7_1 : band 18 7 1 8=true := by decide +kernel

private theorem a18_7 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 18 7 b).all (clears 6)=true := by
  exact from_band c18_7_1 (by omega) (by omega)

private theorem c18_8_1 : band 18 8 1 7=true := by decide +kernel

private theorem a18_8 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 18 8 b).all (clears 6)=true := by
  exact from_band c18_8_1 (by omega) (by omega)

private theorem c18_9_1 : band 18 9 1 6=true := by decide +kernel

private theorem a18_9 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 18 9 b).all (clears 6)=true := by
  exact from_band c18_9_1 (by omega) (by omega)

private theorem c18_10_1 : band 18 10 1 5=true := by decide +kernel

private theorem a18_10 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 18 10 b).all (clears 6)=true := by
  exact from_band c18_10_1 (by omega) (by omega)

private theorem c18_11_1 : band 18 11 1 4=true := by decide +kernel

private theorem a18_11 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 18 11 b).all (clears 6)=true := by
  exact from_band c18_11_1 (by omega) (by omega)

private theorem c18_12_1 : band 18 12 1 3=true := by decide +kernel

private theorem a18_12 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 18 12 b).all (clears 6)=true := by
  exact from_band c18_12_1 (by omega) (by omega)

private theorem c18_13_1 : band 18 13 1 2=true := by decide +kernel

private theorem a18_13 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 18 13 b).all (clears 6)=true := by
  exact from_band c18_13_1 (by omega) (by omega)

private theorem c18_14_1 : band 18 14 1 1=true := by decide +kernel

private theorem a18_14 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 18 14 b).all (clears 6)=true := by
  exact from_band c18_14_1 (by omega) (by omega)

private theorem phase18 {a b : ℕ} (ha : 1≤a) (ua : a≤14) (hb : 1≤b) (ub : b≤18-a-3) :
    (rows 18 a b).all (clears 6)=true := by
  interval_cases a
  · exact a18_1 hb ub
  · exact a18_2 hb ub
  · exact a18_3 hb ub
  · exact a18_4 hb ub
  · exact a18_5 hb ub
  · exact a18_6 hb ub
  · exact a18_7 hb ub
  · exact a18_8 hb ub
  · exact a18_9 hb ub
  · exact a18_10 hb ub
  · exact a18_11 hb ub
  · exact a18_12 hb ub
  · exact a18_13 hb ub
  · exact a18_14 hb ub

private theorem c19_1_1 : band 19 1 1 5=true := by decide +kernel
private theorem c19_1_6 : band 19 1 6 10=true := by decide +kernel

private theorem a19_1 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 19 1 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c19_1_1 (by omega) (by omega)
  exact from_band c19_1_6 (by omega) (by omega)

private theorem c19_2_1 : band 19 2 1 7=true := by decide +kernel
private theorem c19_2_8 : band 19 2 8 7=true := by decide +kernel

private theorem a19_2 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 19 2 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c19_2_1 (by omega) (by omega)
  exact from_band c19_2_8 (by omega) (by omega)

private theorem c19_3_1 : band 19 3 1 13=true := by decide +kernel

private theorem a19_3 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 19 3 b).all (clears 6)=true := by
  exact from_band c19_3_1 (by omega) (by omega)

private theorem c19_4_1 : band 19 4 1 12=true := by decide +kernel

private theorem a19_4 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 19 4 b).all (clears 6)=true := by
  exact from_band c19_4_1 (by omega) (by omega)

private theorem c19_5_1 : band 19 5 1 11=true := by decide +kernel

private theorem a19_5 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 19 5 b).all (clears 6)=true := by
  exact from_band c19_5_1 (by omega) (by omega)

private theorem c19_6_1 : band 19 6 1 10=true := by decide +kernel

private theorem a19_6 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 19 6 b).all (clears 6)=true := by
  exact from_band c19_6_1 (by omega) (by omega)

private theorem c19_7_1 : band 19 7 1 9=true := by decide +kernel

private theorem a19_7 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 19 7 b).all (clears 6)=true := by
  exact from_band c19_7_1 (by omega) (by omega)

private theorem c19_8_1 : band 19 8 1 8=true := by decide +kernel

private theorem a19_8 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 19 8 b).all (clears 6)=true := by
  exact from_band c19_8_1 (by omega) (by omega)

private theorem c19_9_1 : band 19 9 1 7=true := by decide +kernel

private theorem a19_9 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 19 9 b).all (clears 6)=true := by
  exact from_band c19_9_1 (by omega) (by omega)

private theorem c19_10_1 : band 19 10 1 6=true := by decide +kernel

private theorem a19_10 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 19 10 b).all (clears 6)=true := by
  exact from_band c19_10_1 (by omega) (by omega)

private theorem c19_11_1 : band 19 11 1 5=true := by decide +kernel

private theorem a19_11 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 19 11 b).all (clears 6)=true := by
  exact from_band c19_11_1 (by omega) (by omega)

private theorem c19_12_1 : band 19 12 1 4=true := by decide +kernel

private theorem a19_12 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 19 12 b).all (clears 6)=true := by
  exact from_band c19_12_1 (by omega) (by omega)

private theorem c19_13_1 : band 19 13 1 3=true := by decide +kernel

private theorem a19_13 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 19 13 b).all (clears 6)=true := by
  exact from_band c19_13_1 (by omega) (by omega)

private theorem c19_14_1 : band 19 14 1 2=true := by decide +kernel

private theorem a19_14 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 19 14 b).all (clears 6)=true := by
  exact from_band c19_14_1 (by omega) (by omega)

private theorem c19_15_1 : band 19 15 1 1=true := by decide +kernel

private theorem a19_15 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 19 15 b).all (clears 6)=true := by
  exact from_band c19_15_1 (by omega) (by omega)

private theorem phase19 {a b : ℕ} (ha : 1≤a) (ua : a≤15) (hb : 1≤b) (ub : b≤19-a-3) :
    (rows 19 a b).all (clears 6)=true := by
  interval_cases a
  · exact a19_1 hb ub
  · exact a19_2 hb ub
  · exact a19_3 hb ub
  · exact a19_4 hb ub
  · exact a19_5 hb ub
  · exact a19_6 hb ub
  · exact a19_7 hb ub
  · exact a19_8 hb ub
  · exact a19_9 hb ub
  · exact a19_10 hb ub
  · exact a19_11 hb ub
  · exact a19_12 hb ub
  · exact a19_13 hb ub
  · exact a19_14 hb ub
  · exact a19_15 hb ub

private theorem c20_1_1 : band 20 1 1 4=true := by decide +kernel
private theorem c20_1_5 : band 20 1 5 12=true := by decide +kernel

private theorem a20_1 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 20 1 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c20_1_1 (by omega) (by omega)
  exact from_band c20_1_5 (by omega) (by omega)

private theorem c20_2_1 : band 20 2 1 5=true := by decide +kernel
private theorem c20_2_6 : band 20 2 6 10=true := by decide +kernel

private theorem a20_2 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 20 2 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c20_2_1 (by omega) (by omega)
  exact from_band c20_2_6 (by omega) (by omega)

private theorem c20_3_1 : band 20 3 1 7=true := by decide +kernel
private theorem c20_3_8 : band 20 3 8 7=true := by decide +kernel

private theorem a20_3 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 20 3 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c20_3_1 (by omega) (by omega)
  exact from_band c20_3_8 (by omega) (by omega)

private theorem c20_4_1 : band 20 4 1 13=true := by decide +kernel

private theorem a20_4 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 20 4 b).all (clears 6)=true := by
  exact from_band c20_4_1 (by omega) (by omega)

private theorem c20_5_1 : band 20 5 1 12=true := by decide +kernel

private theorem a20_5 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 20 5 b).all (clears 6)=true := by
  exact from_band c20_5_1 (by omega) (by omega)

private theorem c20_6_1 : band 20 6 1 11=true := by decide +kernel

private theorem a20_6 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 20 6 b).all (clears 6)=true := by
  exact from_band c20_6_1 (by omega) (by omega)

private theorem c20_7_1 : band 20 7 1 10=true := by decide +kernel

private theorem a20_7 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 20 7 b).all (clears 6)=true := by
  exact from_band c20_7_1 (by omega) (by omega)

private theorem c20_8_1 : band 20 8 1 9=true := by decide +kernel

private theorem a20_8 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 20 8 b).all (clears 6)=true := by
  exact from_band c20_8_1 (by omega) (by omega)

private theorem c20_9_1 : band 20 9 1 8=true := by decide +kernel

private theorem a20_9 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 20 9 b).all (clears 6)=true := by
  exact from_band c20_9_1 (by omega) (by omega)

private theorem c20_10_1 : band 20 10 1 7=true := by decide +kernel

private theorem a20_10 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 20 10 b).all (clears 6)=true := by
  exact from_band c20_10_1 (by omega) (by omega)

private theorem c20_11_1 : band 20 11 1 6=true := by decide +kernel

private theorem a20_11 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 20 11 b).all (clears 6)=true := by
  exact from_band c20_11_1 (by omega) (by omega)

private theorem c20_12_1 : band 20 12 1 5=true := by decide +kernel

private theorem a20_12 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 20 12 b).all (clears 6)=true := by
  exact from_band c20_12_1 (by omega) (by omega)

private theorem c20_13_1 : band 20 13 1 4=true := by decide +kernel

private theorem a20_13 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 20 13 b).all (clears 6)=true := by
  exact from_band c20_13_1 (by omega) (by omega)

private theorem c20_14_1 : band 20 14 1 3=true := by decide +kernel

private theorem a20_14 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 20 14 b).all (clears 6)=true := by
  exact from_band c20_14_1 (by omega) (by omega)

private theorem c20_15_1 : band 20 15 1 2=true := by decide +kernel

private theorem a20_15 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 20 15 b).all (clears 6)=true := by
  exact from_band c20_15_1 (by omega) (by omega)

private theorem c20_16_1 : band 20 16 1 1=true := by decide +kernel

private theorem a20_16 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 20 16 b).all (clears 6)=true := by
  exact from_band c20_16_1 (by omega) (by omega)

private theorem phase20 {a b : ℕ} (ha : 1≤a) (ua : a≤16) (hb : 1≤b) (ub : b≤20-a-3) :
    (rows 20 a b).all (clears 6)=true := by
  interval_cases a
  · exact a20_1 hb ub
  · exact a20_2 hb ub
  · exact a20_3 hb ub
  · exact a20_4 hb ub
  · exact a20_5 hb ub
  · exact a20_6 hb ub
  · exact a20_7 hb ub
  · exact a20_8 hb ub
  · exact a20_9 hb ub
  · exact a20_10 hb ub
  · exact a20_11 hb ub
  · exact a20_12 hb ub
  · exact a20_13 hb ub
  · exact a20_14 hb ub
  · exact a20_15 hb ub
  · exact a20_16 hb ub

private theorem c21_1_1 : band 21 1 1 3=true := by decide +kernel
private theorem c21_1_4 : band 21 1 4 7=true := by decide +kernel
private theorem c21_1_11 : band 21 1 11 7=true := by decide +kernel

private theorem a21_1 {b : ℕ} (lo : 1≤b) (hi : b≤17) :
    (rows 21 1 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c21_1_1 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c21_1_4 (by omega) (by omega)
  exact from_band c21_1_11 (by omega) (by omega)

private theorem c21_2_1 : band 21 2 1 4=true := by decide +kernel
private theorem c21_2_5 : band 21 2 5 12=true := by decide +kernel

private theorem a21_2 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 21 2 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c21_2_1 (by omega) (by omega)
  exact from_band c21_2_5 (by omega) (by omega)

private theorem c21_3_1 : band 21 3 1 5=true := by decide +kernel
private theorem c21_3_6 : band 21 3 6 10=true := by decide +kernel

private theorem a21_3 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 21 3 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c21_3_1 (by omega) (by omega)
  exact from_band c21_3_6 (by omega) (by omega)

private theorem c21_4_1 : band 21 4 1 7=true := by decide +kernel
private theorem c21_4_8 : band 21 4 8 7=true := by decide +kernel

private theorem a21_4 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 21 4 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c21_4_1 (by omega) (by omega)
  exact from_band c21_4_8 (by omega) (by omega)

private theorem c21_5_1 : band 21 5 1 13=true := by decide +kernel

private theorem a21_5 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 21 5 b).all (clears 6)=true := by
  exact from_band c21_5_1 (by omega) (by omega)

private theorem c21_6_1 : band 21 6 1 12=true := by decide +kernel

private theorem a21_6 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 21 6 b).all (clears 6)=true := by
  exact from_band c21_6_1 (by omega) (by omega)

private theorem c21_7_1 : band 21 7 1 11=true := by decide +kernel

private theorem a21_7 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 21 7 b).all (clears 6)=true := by
  exact from_band c21_7_1 (by omega) (by omega)

private theorem c21_8_1 : band 21 8 1 10=true := by decide +kernel

private theorem a21_8 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 21 8 b).all (clears 6)=true := by
  exact from_band c21_8_1 (by omega) (by omega)

private theorem c21_9_1 : band 21 9 1 9=true := by decide +kernel

private theorem a21_9 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 21 9 b).all (clears 6)=true := by
  exact from_band c21_9_1 (by omega) (by omega)

private theorem c21_10_1 : band 21 10 1 8=true := by decide +kernel

private theorem a21_10 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 21 10 b).all (clears 6)=true := by
  exact from_band c21_10_1 (by omega) (by omega)

private theorem c21_11_1 : band 21 11 1 7=true := by decide +kernel

private theorem a21_11 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 21 11 b).all (clears 6)=true := by
  exact from_band c21_11_1 (by omega) (by omega)

private theorem c21_12_1 : band 21 12 1 6=true := by decide +kernel

private theorem a21_12 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 21 12 b).all (clears 6)=true := by
  exact from_band c21_12_1 (by omega) (by omega)

private theorem c21_13_1 : band 21 13 1 5=true := by decide +kernel

private theorem a21_13 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 21 13 b).all (clears 6)=true := by
  exact from_band c21_13_1 (by omega) (by omega)

private theorem c21_14_1 : band 21 14 1 4=true := by decide +kernel

private theorem a21_14 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 21 14 b).all (clears 6)=true := by
  exact from_band c21_14_1 (by omega) (by omega)

private theorem c21_15_1 : band 21 15 1 3=true := by decide +kernel

private theorem a21_15 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 21 15 b).all (clears 6)=true := by
  exact from_band c21_15_1 (by omega) (by omega)

private theorem c21_16_1 : band 21 16 1 2=true := by decide +kernel

private theorem a21_16 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 21 16 b).all (clears 6)=true := by
  exact from_band c21_16_1 (by omega) (by omega)

private theorem c21_17_1 : band 21 17 1 1=true := by decide +kernel

private theorem a21_17 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 21 17 b).all (clears 6)=true := by
  exact from_band c21_17_1 (by omega) (by omega)

private theorem phase21 {a b : ℕ} (ha : 1≤a) (ua : a≤17) (hb : 1≤b) (ub : b≤21-a-3) :
    (rows 21 a b).all (clears 6)=true := by
  interval_cases a
  · exact a21_1 hb ub
  · exact a21_2 hb ub
  · exact a21_3 hb ub
  · exact a21_4 hb ub
  · exact a21_5 hb ub
  · exact a21_6 hb ub
  · exact a21_7 hb ub
  · exact a21_8 hb ub
  · exact a21_9 hb ub
  · exact a21_10 hb ub
  · exact a21_11 hb ub
  · exact a21_12 hb ub
  · exact a21_13 hb ub
  · exact a21_14 hb ub
  · exact a21_15 hb ub
  · exact a21_16 hb ub
  · exact a21_17 hb ub

private theorem c22_1_1 : band 22 1 1 3=true := by decide +kernel
private theorem c22_1_4 : band 22 1 4 5=true := by decide +kernel
private theorem c22_1_9 : band 22 1 9 10=true := by decide +kernel

private theorem a22_1 {b : ℕ} (lo : 1≤b) (hi : b≤18) :
    (rows 22 1 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c22_1_1 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c22_1_4 (by omega) (by omega)
  exact from_band c22_1_9 (by omega) (by omega)

private theorem c22_2_1 : band 22 2 1 3=true := by decide +kernel
private theorem c22_2_4 : band 22 2 4 7=true := by decide +kernel
private theorem c22_2_11 : band 22 2 11 7=true := by decide +kernel

private theorem a22_2 {b : ℕ} (lo : 1≤b) (hi : b≤17) :
    (rows 22 2 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c22_2_1 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c22_2_4 (by omega) (by omega)
  exact from_band c22_2_11 (by omega) (by omega)

private theorem c22_3_1 : band 22 3 1 4=true := by decide +kernel
private theorem c22_3_5 : band 22 3 5 12=true := by decide +kernel

private theorem a22_3 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 22 3 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c22_3_1 (by omega) (by omega)
  exact from_band c22_3_5 (by omega) (by omega)

private theorem c22_4_1 : band 22 4 1 5=true := by decide +kernel
private theorem c22_4_6 : band 22 4 6 10=true := by decide +kernel

private theorem a22_4 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 22 4 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c22_4_1 (by omega) (by omega)
  exact from_band c22_4_6 (by omega) (by omega)

private theorem c22_5_1 : band 22 5 1 7=true := by decide +kernel
private theorem c22_5_8 : band 22 5 8 7=true := by decide +kernel

private theorem a22_5 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 22 5 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c22_5_1 (by omega) (by omega)
  exact from_band c22_5_8 (by omega) (by omega)

private theorem c22_6_1 : band 22 6 1 13=true := by decide +kernel

private theorem a22_6 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 22 6 b).all (clears 6)=true := by
  exact from_band c22_6_1 (by omega) (by omega)

private theorem c22_7_1 : band 22 7 1 12=true := by decide +kernel

private theorem a22_7 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 22 7 b).all (clears 6)=true := by
  exact from_band c22_7_1 (by omega) (by omega)

private theorem c22_8_1 : band 22 8 1 11=true := by decide +kernel

private theorem a22_8 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 22 8 b).all (clears 6)=true := by
  exact from_band c22_8_1 (by omega) (by omega)

private theorem c22_9_1 : band 22 9 1 10=true := by decide +kernel

private theorem a22_9 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 22 9 b).all (clears 6)=true := by
  exact from_band c22_9_1 (by omega) (by omega)

private theorem c22_10_1 : band 22 10 1 9=true := by decide +kernel

private theorem a22_10 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 22 10 b).all (clears 6)=true := by
  exact from_band c22_10_1 (by omega) (by omega)

private theorem c22_11_1 : band 22 11 1 8=true := by decide +kernel

private theorem a22_11 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 22 11 b).all (clears 6)=true := by
  exact from_band c22_11_1 (by omega) (by omega)

private theorem c22_12_1 : band 22 12 1 7=true := by decide +kernel

private theorem a22_12 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 22 12 b).all (clears 6)=true := by
  exact from_band c22_12_1 (by omega) (by omega)

private theorem c22_13_1 : band 22 13 1 6=true := by decide +kernel

private theorem a22_13 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 22 13 b).all (clears 6)=true := by
  exact from_band c22_13_1 (by omega) (by omega)

private theorem c22_14_1 : band 22 14 1 5=true := by decide +kernel

private theorem a22_14 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 22 14 b).all (clears 6)=true := by
  exact from_band c22_14_1 (by omega) (by omega)

private theorem c22_15_1 : band 22 15 1 4=true := by decide +kernel

private theorem a22_15 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 22 15 b).all (clears 6)=true := by
  exact from_band c22_15_1 (by omega) (by omega)

private theorem c22_16_1 : band 22 16 1 3=true := by decide +kernel

private theorem a22_16 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 22 16 b).all (clears 6)=true := by
  exact from_band c22_16_1 (by omega) (by omega)

private theorem c22_17_1 : band 22 17 1 2=true := by decide +kernel

private theorem a22_17 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 22 17 b).all (clears 6)=true := by
  exact from_band c22_17_1 (by omega) (by omega)

private theorem c22_18_1 : band 22 18 1 1=true := by decide +kernel

private theorem a22_18 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 22 18 b).all (clears 6)=true := by
  exact from_band c22_18_1 (by omega) (by omega)

private theorem phase22 {a b : ℕ} (ha : 1≤a) (ua : a≤18) (hb : 1≤b) (ub : b≤22-a-3) :
    (rows 22 a b).all (clears 6)=true := by
  interval_cases a
  · exact a22_1 hb ub
  · exact a22_2 hb ub
  · exact a22_3 hb ub
  · exact a22_4 hb ub
  · exact a22_5 hb ub
  · exact a22_6 hb ub
  · exact a22_7 hb ub
  · exact a22_8 hb ub
  · exact a22_9 hb ub
  · exact a22_10 hb ub
  · exact a22_11 hb ub
  · exact a22_12 hb ub
  · exact a22_13 hb ub
  · exact a22_14 hb ub
  · exact a22_15 hb ub
  · exact a22_16 hb ub
  · exact a22_17 hb ub
  · exact a22_18 hb ub

private theorem c23_1_1 : band 23 1 1 2=true := by decide +kernel
private theorem c23_1_3 : band 23 1 3 3=true := by decide +kernel
private theorem c23_1_6 : band 23 1 6 7=true := by decide +kernel
private theorem c23_1_13 : band 23 1 13 7=true := by decide +kernel

private theorem a23_1 {b : ℕ} (lo : 1≤b) (hi : b≤19) :
    (rows 23 1 b).all (clears 6)=true := by
  by_cases cut2 : b≤2
  · exact from_band c23_1_1 (by omega) (by omega)
  by_cases cut5 : b≤5
  · exact from_band c23_1_3 (by omega) (by omega)
  by_cases cut12 : b≤12
  · exact from_band c23_1_6 (by omega) (by omega)
  exact from_band c23_1_13 (by omega) (by omega)

private theorem c23_2_1 : band 23 2 1 3=true := by decide +kernel
private theorem c23_2_4 : band 23 2 4 5=true := by decide +kernel
private theorem c23_2_9 : band 23 2 9 10=true := by decide +kernel

private theorem a23_2 {b : ℕ} (lo : 1≤b) (hi : b≤18) :
    (rows 23 2 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c23_2_1 (by omega) (by omega)
  by_cases cut8 : b≤8
  · exact from_band c23_2_4 (by omega) (by omega)
  exact from_band c23_2_9 (by omega) (by omega)

private theorem c23_3_1 : band 23 3 1 3=true := by decide +kernel
private theorem c23_3_4 : band 23 3 4 7=true := by decide +kernel
private theorem c23_3_11 : band 23 3 11 7=true := by decide +kernel

private theorem a23_3 {b : ℕ} (lo : 1≤b) (hi : b≤17) :
    (rows 23 3 b).all (clears 6)=true := by
  by_cases cut3 : b≤3
  · exact from_band c23_3_1 (by omega) (by omega)
  by_cases cut10 : b≤10
  · exact from_band c23_3_4 (by omega) (by omega)
  exact from_band c23_3_11 (by omega) (by omega)

private theorem c23_4_1 : band 23 4 1 4=true := by decide +kernel
private theorem c23_4_5 : band 23 4 5 12=true := by decide +kernel

private theorem a23_4 {b : ℕ} (lo : 1≤b) (hi : b≤16) :
    (rows 23 4 b).all (clears 6)=true := by
  by_cases cut4 : b≤4
  · exact from_band c23_4_1 (by omega) (by omega)
  exact from_band c23_4_5 (by omega) (by omega)

private theorem c23_5_1 : band 23 5 1 5=true := by decide +kernel
private theorem c23_5_6 : band 23 5 6 10=true := by decide +kernel

private theorem a23_5 {b : ℕ} (lo : 1≤b) (hi : b≤15) :
    (rows 23 5 b).all (clears 6)=true := by
  by_cases cut5 : b≤5
  · exact from_band c23_5_1 (by omega) (by omega)
  exact from_band c23_5_6 (by omega) (by omega)

private theorem c23_6_1 : band 23 6 1 7=true := by decide +kernel
private theorem c23_6_8 : band 23 6 8 7=true := by decide +kernel

private theorem a23_6 {b : ℕ} (lo : 1≤b) (hi : b≤14) :
    (rows 23 6 b).all (clears 6)=true := by
  by_cases cut7 : b≤7
  · exact from_band c23_6_1 (by omega) (by omega)
  exact from_band c23_6_8 (by omega) (by omega)

private theorem c23_7_1 : band 23 7 1 13=true := by decide +kernel

private theorem a23_7 {b : ℕ} (lo : 1≤b) (hi : b≤13) :
    (rows 23 7 b).all (clears 6)=true := by
  exact from_band c23_7_1 (by omega) (by omega)

private theorem c23_8_1 : band 23 8 1 12=true := by decide +kernel

private theorem a23_8 {b : ℕ} (lo : 1≤b) (hi : b≤12) :
    (rows 23 8 b).all (clears 6)=true := by
  exact from_band c23_8_1 (by omega) (by omega)

private theorem c23_9_1 : band 23 9 1 11=true := by decide +kernel

private theorem a23_9 {b : ℕ} (lo : 1≤b) (hi : b≤11) :
    (rows 23 9 b).all (clears 6)=true := by
  exact from_band c23_9_1 (by omega) (by omega)

private theorem c23_10_1 : band 23 10 1 10=true := by decide +kernel

private theorem a23_10 {b : ℕ} (lo : 1≤b) (hi : b≤10) :
    (rows 23 10 b).all (clears 6)=true := by
  exact from_band c23_10_1 (by omega) (by omega)

private theorem c23_11_1 : band 23 11 1 9=true := by decide +kernel

private theorem a23_11 {b : ℕ} (lo : 1≤b) (hi : b≤9) :
    (rows 23 11 b).all (clears 6)=true := by
  exact from_band c23_11_1 (by omega) (by omega)

private theorem c23_12_1 : band 23 12 1 8=true := by decide +kernel

private theorem a23_12 {b : ℕ} (lo : 1≤b) (hi : b≤8) :
    (rows 23 12 b).all (clears 6)=true := by
  exact from_band c23_12_1 (by omega) (by omega)

private theorem c23_13_1 : band 23 13 1 7=true := by decide +kernel

private theorem a23_13 {b : ℕ} (lo : 1≤b) (hi : b≤7) :
    (rows 23 13 b).all (clears 6)=true := by
  exact from_band c23_13_1 (by omega) (by omega)

private theorem c23_14_1 : band 23 14 1 6=true := by decide +kernel

private theorem a23_14 {b : ℕ} (lo : 1≤b) (hi : b≤6) :
    (rows 23 14 b).all (clears 6)=true := by
  exact from_band c23_14_1 (by omega) (by omega)

private theorem c23_15_1 : band 23 15 1 5=true := by decide +kernel

private theorem a23_15 {b : ℕ} (lo : 1≤b) (hi : b≤5) :
    (rows 23 15 b).all (clears 6)=true := by
  exact from_band c23_15_1 (by omega) (by omega)

private theorem c23_16_1 : band 23 16 1 4=true := by decide +kernel

private theorem a23_16 {b : ℕ} (lo : 1≤b) (hi : b≤4) :
    (rows 23 16 b).all (clears 6)=true := by
  exact from_band c23_16_1 (by omega) (by omega)

private theorem c23_17_1 : band 23 17 1 3=true := by decide +kernel

private theorem a23_17 {b : ℕ} (lo : 1≤b) (hi : b≤3) :
    (rows 23 17 b).all (clears 6)=true := by
  exact from_band c23_17_1 (by omega) (by omega)

private theorem c23_18_1 : band 23 18 1 2=true := by decide +kernel

private theorem a23_18 {b : ℕ} (lo : 1≤b) (hi : b≤2) :
    (rows 23 18 b).all (clears 6)=true := by
  exact from_band c23_18_1 (by omega) (by omega)

private theorem c23_19_1 : band 23 19 1 1=true := by decide +kernel

private theorem a23_19 {b : ℕ} (lo : 1≤b) (hi : b≤1) :
    (rows 23 19 b).all (clears 6)=true := by
  exact from_band c23_19_1 (by omega) (by omega)

private theorem phase23 {a b : ℕ} (ha : 1≤a) (ua : a≤19) (hb : 1≤b) (ub : b≤23-a-3) :
    (rows 23 a b).all (clears 6)=true := by
  interval_cases a
  · exact a23_1 hb ub
  · exact a23_2 hb ub
  · exact a23_3 hb ub
  · exact a23_4 hb ub
  · exact a23_5 hb ub
  · exact a23_6 hb ub
  · exact a23_7 hb ub
  · exact a23_8 hb ub
  · exact a23_9 hb ub
  · exact a23_10 hb ub
  · exact a23_11 hb ub
  · exact a23_12 hb ub
  · exact a23_13 hb ub
  · exact a23_14 hb ub
  · exact a23_15 hb ub
  · exact a23_16 hb ub
  · exact a23_17 hb ub
  · exact a23_18 hb ub
  · exact a23_19 hb ub

theorem valid {N a b : ℕ} (lo : 5≤N) (hi : N≤23) (ha : 1≤a) (ua : a≤N-4)
    (hb : 1≤b) (ub : b≤N-a-3) : (rows N a b).all (clears 6)=true := by
  interval_cases N
  · exact phase5 ha ua hb ub
  · exact phase6 ha ua hb ub
  · exact phase7 ha ua hb ub
  · exact phase8 ha ua hb ub
  · exact phase9 ha ua hb ub
  · exact phase10 ha ua hb ub
  · exact phase11 ha ua hb ub
  · exact phase12 ha ua hb ub
  · exact phase13 ha ua hb ub
  · exact phase14 ha ua hb ub
  · exact phase15 ha ua hb ub
  · exact phase16 ha ua hb ub
  · exact phase17 ha ua hb ub
  · exact phase18 ha ua hb ub
  · exact phase19 ha ua hb ub
  · exact phase20 ha ua hb ub
  · exact phase21 ha ua hb ub
  · exact phase22 ha ua hb ub
  · exact phase23 ha ua hb ub

end NineEvenLow
