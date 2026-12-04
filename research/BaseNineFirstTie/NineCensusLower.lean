import NineCensusCheck

/-! Kernel evaluations of the height certificate for core masses 8 through 25. -/
namespace NineCensusLower
open NineCensusCheck NineCensusTable

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem band8_1 : (rowsPart 8 1).all localCheck=true := by decide +kernel

private theorem mass8 {a : ℕ} (lo : 1≤a) (hi : a≤1) : (rowsPart 8 a).all localCheck=true := by
  interval_cases a
  · exact band8_1

private theorem band9_1 : (rowsPart 9 1).all localCheck=true := by decide +kernel

private theorem mass9 {a : ℕ} (lo : 1≤a) (hi : a≤1) : (rowsPart 9 a).all localCheck=true := by
  interval_cases a
  · exact band9_1

private theorem band10_1 : (rowsPart 10 1).all localCheck=true := by decide +kernel
private theorem band10_2 : (rowsPart 10 2).all localCheck=true := by decide +kernel

private theorem mass10 {a : ℕ} (lo : 1≤a) (hi : a≤2) : (rowsPart 10 a).all localCheck=true := by
  interval_cases a
  · exact band10_1
  · exact band10_2

private theorem band11_1 : (rowsPart 11 1).all localCheck=true := by decide +kernel
private theorem band11_2 : (rowsPart 11 2).all localCheck=true := by decide +kernel

private theorem mass11 {a : ℕ} (lo : 1≤a) (hi : a≤2) : (rowsPart 11 a).all localCheck=true := by
  interval_cases a
  · exact band11_1
  · exact band11_2

private theorem band12_1 : (rowsPart 12 1).all localCheck=true := by decide +kernel
private theorem band12_2 : (rowsPart 12 2).all localCheck=true := by decide +kernel
private theorem band12_3 : (rowsPart 12 3).all localCheck=true := by decide +kernel

private theorem mass12 {a : ℕ} (lo : 1≤a) (hi : a≤3) : (rowsPart 12 a).all localCheck=true := by
  interval_cases a
  · exact band12_1
  · exact band12_2
  · exact band12_3

private theorem band13_1 : (rowsPart 13 1).all localCheck=true := by decide +kernel
private theorem band13_2 : (rowsPart 13 2).all localCheck=true := by decide +kernel
private theorem band13_3 : (rowsPart 13 3).all localCheck=true := by decide +kernel

private theorem mass13 {a : ℕ} (lo : 1≤a) (hi : a≤3) : (rowsPart 13 a).all localCheck=true := by
  interval_cases a
  · exact band13_1
  · exact band13_2
  · exact band13_3

private theorem band14_1 : (rowsPart 14 1).all localCheck=true := by decide +kernel
private theorem band14_2 : (rowsPart 14 2).all localCheck=true := by decide +kernel
private theorem band14_3 : (rowsPart 14 3).all localCheck=true := by decide +kernel
private theorem band14_4 : (rowsPart 14 4).all localCheck=true := by decide +kernel

private theorem mass14 {a : ℕ} (lo : 1≤a) (hi : a≤4) : (rowsPart 14 a).all localCheck=true := by
  interval_cases a
  · exact band14_1
  · exact band14_2
  · exact band14_3
  · exact band14_4

private theorem band15_1 : (rowsPart 15 1).all localCheck=true := by decide +kernel
private theorem band15_2 : (rowsPart 15 2).all localCheck=true := by decide +kernel
private theorem band15_3 : (rowsPart 15 3).all localCheck=true := by decide +kernel
private theorem band15_4 : (rowsPart 15 4).all localCheck=true := by decide +kernel

private theorem mass15 {a : ℕ} (lo : 1≤a) (hi : a≤4) : (rowsPart 15 a).all localCheck=true := by
  interval_cases a
  · exact band15_1
  · exact band15_2
  · exact band15_3
  · exact band15_4

private theorem band16_1 : (rowsPart 16 1).all localCheck=true := by decide +kernel
private theorem band16_2 : (rowsPart 16 2).all localCheck=true := by decide +kernel
private theorem band16_3 : (rowsPart 16 3).all localCheck=true := by decide +kernel
private theorem band16_4 : (rowsPart 16 4).all localCheck=true := by decide +kernel
private theorem band16_5 : (rowsPart 16 5).all localCheck=true := by decide +kernel

private theorem mass16 {a : ℕ} (lo : 1≤a) (hi : a≤5) : (rowsPart 16 a).all localCheck=true := by
  interval_cases a
  · exact band16_1
  · exact band16_2
  · exact band16_3
  · exact band16_4
  · exact band16_5

private theorem band17_1 : (rowsPart 17 1).all localCheck=true := by decide +kernel
private theorem band17_2 : (rowsPart 17 2).all localCheck=true := by decide +kernel
private theorem band17_3 : (rowsPart 17 3).all localCheck=true := by decide +kernel
private theorem band17_4 : (rowsPart 17 4).all localCheck=true := by decide +kernel
private theorem band17_5 : (rowsPart 17 5).all localCheck=true := by decide +kernel

private theorem mass17 {a : ℕ} (lo : 1≤a) (hi : a≤5) : (rowsPart 17 a).all localCheck=true := by
  interval_cases a
  · exact band17_1
  · exact band17_2
  · exact band17_3
  · exact band17_4
  · exact band17_5

private theorem band18_1 : (rowsPart 18 1).all localCheck=true := by decide +kernel
private theorem band18_2 : (rowsPart 18 2).all localCheck=true := by decide +kernel
private theorem band18_3 : (rowsPart 18 3).all localCheck=true := by decide +kernel
private theorem band18_4 : (rowsPart 18 4).all localCheck=true := by decide +kernel
private theorem band18_5 : (rowsPart 18 5).all localCheck=true := by decide +kernel
private theorem band18_6 : (rowsPart 18 6).all localCheck=true := by decide +kernel

private theorem mass18 {a : ℕ} (lo : 1≤a) (hi : a≤6) : (rowsPart 18 a).all localCheck=true := by
  interval_cases a
  · exact band18_1
  · exact band18_2
  · exact band18_3
  · exact band18_4
  · exact band18_5
  · exact band18_6

private theorem band19_1 : (rowsPart 19 1).all localCheck=true := by decide +kernel
private theorem band19_2 : (rowsPart 19 2).all localCheck=true := by decide +kernel
private theorem band19_3 : (rowsPart 19 3).all localCheck=true := by decide +kernel
private theorem band19_4 : (rowsPart 19 4).all localCheck=true := by decide +kernel
private theorem band19_5 : (rowsPart 19 5).all localCheck=true := by decide +kernel
private theorem band19_6 : (rowsPart 19 6).all localCheck=true := by decide +kernel

private theorem mass19 {a : ℕ} (lo : 1≤a) (hi : a≤6) : (rowsPart 19 a).all localCheck=true := by
  interval_cases a
  · exact band19_1
  · exact band19_2
  · exact band19_3
  · exact band19_4
  · exact band19_5
  · exact band19_6

private theorem band20_1 : (rowsPart 20 1).all localCheck=true := by decide +kernel
private theorem band20_2 : (rowsPart 20 2).all localCheck=true := by decide +kernel
private theorem band20_3 : (rowsPart 20 3).all localCheck=true := by decide +kernel
private theorem band20_4 : (rowsPart 20 4).all localCheck=true := by decide +kernel
private theorem band20_5 : (rowsPart 20 5).all localCheck=true := by decide +kernel
private theorem band20_6 : (rowsPart 20 6).all localCheck=true := by decide +kernel
private theorem band20_7 : (rowsPart 20 7).all localCheck=true := by decide +kernel

private theorem mass20 {a : ℕ} (lo : 1≤a) (hi : a≤7) : (rowsPart 20 a).all localCheck=true := by
  interval_cases a
  · exact band20_1
  · exact band20_2
  · exact band20_3
  · exact band20_4
  · exact band20_5
  · exact band20_6
  · exact band20_7

private theorem band21_1 : (rowsPart 21 1).all localCheck=true := by decide +kernel
private theorem band21_2 : (rowsPart 21 2).all localCheck=true := by decide +kernel
private theorem band21_3 : (rowsPart 21 3).all localCheck=true := by decide +kernel
private theorem band21_4 : (rowsPart 21 4).all localCheck=true := by decide +kernel
private theorem band21_5 : (rowsPart 21 5).all localCheck=true := by decide +kernel
private theorem band21_6 : (rowsPart 21 6).all localCheck=true := by decide +kernel
private theorem band21_7 : (rowsPart 21 7).all localCheck=true := by decide +kernel

private theorem mass21 {a : ℕ} (lo : 1≤a) (hi : a≤7) : (rowsPart 21 a).all localCheck=true := by
  interval_cases a
  · exact band21_1
  · exact band21_2
  · exact band21_3
  · exact band21_4
  · exact band21_5
  · exact band21_6
  · exact band21_7

private theorem band22_1 : (rowsPart 22 1).all localCheck=true := by decide +kernel
private theorem band22_2 : (rowsPart 22 2).all localCheck=true := by decide +kernel
private theorem band22_3 : (rowsPart 22 3).all localCheck=true := by decide +kernel
private theorem band22_4 : (rowsPart 22 4).all localCheck=true := by decide +kernel
private theorem band22_5 : (rowsPart 22 5).all localCheck=true := by decide +kernel
private theorem band22_6 : (rowsPart 22 6).all localCheck=true := by decide +kernel
private theorem band22_7 : (rowsPart 22 7).all localCheck=true := by decide +kernel
private theorem band22_8 : (rowsPart 22 8).all localCheck=true := by decide +kernel

private theorem mass22 {a : ℕ} (lo : 1≤a) (hi : a≤8) : (rowsPart 22 a).all localCheck=true := by
  interval_cases a
  · exact band22_1
  · exact band22_2
  · exact band22_3
  · exact band22_4
  · exact band22_5
  · exact band22_6
  · exact band22_7
  · exact band22_8

private theorem band23_1 : (rowsPart 23 1).all localCheck=true := by decide +kernel
private theorem band23_2 : (rowsPart 23 2).all localCheck=true := by decide +kernel
private theorem band23_3 : (rowsPart 23 3).all localCheck=true := by decide +kernel
private theorem band23_4 : (rowsPart 23 4).all localCheck=true := by decide +kernel
private theorem band23_5 : (rowsPart 23 5).all localCheck=true := by decide +kernel
private theorem band23_6 : (rowsPart 23 6).all localCheck=true := by decide +kernel
private theorem band23_7 : (rowsPart 23 7).all localCheck=true := by decide +kernel
private theorem band23_8 : (rowsPart 23 8).all localCheck=true := by decide +kernel

private theorem mass23 {a : ℕ} (lo : 1≤a) (hi : a≤8) : (rowsPart 23 a).all localCheck=true := by
  interval_cases a
  · exact band23_1
  · exact band23_2
  · exact band23_3
  · exact band23_4
  · exact band23_5
  · exact band23_6
  · exact band23_7
  · exact band23_8

private theorem band24_1 : (rowsPart 24 1).all localCheck=true := by decide +kernel
private theorem band24_2 : (rowsPart 24 2).all localCheck=true := by decide +kernel
private theorem band24_3 : (rowsPart 24 3).all localCheck=true := by decide +kernel
private theorem band24_4 : (rowsPart 24 4).all localCheck=true := by decide +kernel
private theorem band24_5 : (rowsPart 24 5).all localCheck=true := by decide +kernel
private theorem band24_6 : (rowsPart 24 6).all localCheck=true := by decide +kernel
private theorem band24_7 : (rowsPart 24 7).all localCheck=true := by decide +kernel
private theorem band24_8 : (rowsPart 24 8).all localCheck=true := by decide +kernel
private theorem band24_9 : (rowsPart 24 9).all localCheck=true := by decide +kernel

private theorem mass24 {a : ℕ} (lo : 1≤a) (hi : a≤9) : (rowsPart 24 a).all localCheck=true := by
  interval_cases a
  · exact band24_1
  · exact band24_2
  · exact band24_3
  · exact band24_4
  · exact band24_5
  · exact band24_6
  · exact band24_7
  · exact band24_8
  · exact band24_9

private theorem band25_1 : (rowsPart 25 1).all localCheck=true := by decide +kernel
private theorem band25_2 : (rowsPart 25 2).all localCheck=true := by decide +kernel
private theorem band25_3 : (rowsPart 25 3).all localCheck=true := by decide +kernel
private theorem band25_4 : (rowsPart 25 4).all localCheck=true := by decide +kernel
private theorem band25_5 : (rowsPart 25 5).all localCheck=true := by decide +kernel
private theorem band25_6 : (rowsPart 25 6).all localCheck=true := by decide +kernel
private theorem band25_7 : (rowsPart 25 7).all localCheck=true := by decide +kernel
private theorem band25_8 : (rowsPart 25 8).all localCheck=true := by decide +kernel
private theorem band25_9 : (rowsPart 25 9).all localCheck=true := by decide +kernel

private theorem mass25 {a : ℕ} (lo : 1≤a) (hi : a≤9) : (rowsPart 25 a).all localCheck=true := by
  interval_cases a
  · exact band25_1
  · exact band25_2
  · exact band25_3
  · exact band25_4
  · exact band25_5
  · exact band25_6
  · exact band25_7
  · exact band25_8
  · exact band25_9

theorem bands {M a : ℕ} (lo : 8≤M) (hi : M≤25) (ha : a∈List.range' 1 ((M-6)/2)) :
    (rowsPart M a).all localCheck=true := by
  simp only [List.mem_range'_1] at ha
  have lower : 1≤a := by omega
  have upper : a≤(M-6)/2 := by omega
  interval_cases M
  · exact mass8 lower upper
  · exact mass9 lower upper
  · exact mass10 lower upper
  · exact mass11 lower upper
  · exact mass12 lower upper
  · exact mass13 lower upper
  · exact mass14 lower upper
  · exact mass15 lower upper
  · exact mass16 lower upper
  · exact mass17 lower upper
  · exact mass18 lower upper
  · exact mass19 lower upper
  · exact mass20 lower upper
  · exact mass21 lower upper
  · exact mass22 lower upper
  · exact mass23 lower upper
  · exact mass24 lower upper
  · exact mass25 lower upper

end NineCensusLower
