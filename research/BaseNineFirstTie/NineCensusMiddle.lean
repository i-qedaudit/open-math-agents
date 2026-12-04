import NineCensusCheck

/-! Kernel evaluations of the height certificate for core masses 26 through 30. -/
namespace NineCensusMiddle
open NineCensusCheck NineCensusTable

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem band26_1 : (rowsPart 26 1).all localCheck=true := by decide +kernel
private theorem band26_2 : (rowsPart 26 2).all localCheck=true := by decide +kernel
private theorem band26_3 : (rowsPart 26 3).all localCheck=true := by decide +kernel
private theorem band26_4 : (rowsPart 26 4).all localCheck=true := by decide +kernel
private theorem band26_5 : (rowsPart 26 5).all localCheck=true := by decide +kernel
private theorem band26_6 : (rowsPart 26 6).all localCheck=true := by decide +kernel
private theorem band26_7 : (rowsPart 26 7).all localCheck=true := by decide +kernel
private theorem band26_8 : (rowsPart 26 8).all localCheck=true := by decide +kernel
private theorem band26_9 : (rowsPart 26 9).all localCheck=true := by decide +kernel
private theorem band26_10 : (rowsPart 26 10).all localCheck=true := by decide +kernel

private theorem mass26 {a : ℕ} (lo : 1≤a) (hi : a≤10) : (rowsPart 26 a).all localCheck=true := by
  interval_cases a
  · exact band26_1
  · exact band26_2
  · exact band26_3
  · exact band26_4
  · exact band26_5
  · exact band26_6
  · exact band26_7
  · exact band26_8
  · exact band26_9
  · exact band26_10

private theorem band27_1 : (rowsPart 27 1).all localCheck=true := by decide +kernel
private theorem band27_2 : (rowsPart 27 2).all localCheck=true := by decide +kernel
private theorem band27_3 : (rowsPart 27 3).all localCheck=true := by decide +kernel
private theorem band27_4 : (rowsPart 27 4).all localCheck=true := by decide +kernel
private theorem band27_5 : (rowsPart 27 5).all localCheck=true := by decide +kernel
private theorem band27_6 : (rowsPart 27 6).all localCheck=true := by decide +kernel
private theorem band27_7 : (rowsPart 27 7).all localCheck=true := by decide +kernel
private theorem band27_8 : (rowsPart 27 8).all localCheck=true := by decide +kernel
private theorem band27_9 : (rowsPart 27 9).all localCheck=true := by decide +kernel
private theorem band27_10 : (rowsPart 27 10).all localCheck=true := by decide +kernel

private theorem mass27 {a : ℕ} (lo : 1≤a) (hi : a≤10) : (rowsPart 27 a).all localCheck=true := by
  interval_cases a
  · exact band27_1
  · exact band27_2
  · exact band27_3
  · exact band27_4
  · exact band27_5
  · exact band27_6
  · exact band27_7
  · exact band27_8
  · exact band27_9
  · exact band27_10

private theorem band28_1 : (rowsPart 28 1).all localCheck=true := by decide +kernel
private theorem band28_2 : (rowsPart 28 2).all localCheck=true := by decide +kernel
private theorem band28_3 : (rowsPart 28 3).all localCheck=true := by decide +kernel
private theorem band28_4 : (rowsPart 28 4).all localCheck=true := by decide +kernel
private theorem band28_5 : (rowsPart 28 5).all localCheck=true := by decide +kernel
private theorem band28_6 : (rowsPart 28 6).all localCheck=true := by decide +kernel
private theorem band28_7 : (rowsPart 28 7).all localCheck=true := by decide +kernel
private theorem band28_8 : (rowsPart 28 8).all localCheck=true := by decide +kernel
private theorem band28_9 : (rowsPart 28 9).all localCheck=true := by decide +kernel
private theorem band28_10 : (rowsPart 28 10).all localCheck=true := by decide +kernel
private theorem band28_11 : (rowsPart 28 11).all localCheck=true := by decide +kernel

private theorem mass28 {a : ℕ} (lo : 1≤a) (hi : a≤11) : (rowsPart 28 a).all localCheck=true := by
  interval_cases a
  · exact band28_1
  · exact band28_2
  · exact band28_3
  · exact band28_4
  · exact band28_5
  · exact band28_6
  · exact band28_7
  · exact band28_8
  · exact band28_9
  · exact band28_10
  · exact band28_11

private theorem band29_1 : (rowsPart 29 1).all localCheck=true := by decide +kernel
private theorem band29_2 : (rowsPart 29 2).all localCheck=true := by decide +kernel
private theorem band29_3 : (rowsPart 29 3).all localCheck=true := by decide +kernel
private theorem band29_4 : (rowsPart 29 4).all localCheck=true := by decide +kernel
private theorem band29_5 : (rowsPart 29 5).all localCheck=true := by decide +kernel
private theorem band29_6 : (rowsPart 29 6).all localCheck=true := by decide +kernel
private theorem band29_7 : (rowsPart 29 7).all localCheck=true := by decide +kernel
private theorem band29_8 : (rowsPart 29 8).all localCheck=true := by decide +kernel
private theorem band29_9 : (rowsPart 29 9).all localCheck=true := by decide +kernel
private theorem band29_10 : (rowsPart 29 10).all localCheck=true := by decide +kernel
private theorem band29_11 : (rowsPart 29 11).all localCheck=true := by decide +kernel

private theorem mass29 {a : ℕ} (lo : 1≤a) (hi : a≤11) : (rowsPart 29 a).all localCheck=true := by
  interval_cases a
  · exact band29_1
  · exact band29_2
  · exact band29_3
  · exact band29_4
  · exact band29_5
  · exact band29_6
  · exact band29_7
  · exact band29_8
  · exact band29_9
  · exact band29_10
  · exact band29_11

private theorem band30_1 : (rowsPart 30 1).all localCheck=true := by decide +kernel
private theorem band30_2 : (rowsPart 30 2).all localCheck=true := by decide +kernel
private theorem band30_3 : (rowsPart 30 3).all localCheck=true := by decide +kernel
private theorem band30_4 : (rowsPart 30 4).all localCheck=true := by decide +kernel
private theorem band30_5 : (rowsPart 30 5).all localCheck=true := by decide +kernel
private theorem band30_6 : (rowsPart 30 6).all localCheck=true := by decide +kernel
private theorem band30_7 : (rowsPart 30 7).all localCheck=true := by decide +kernel
private theorem band30_8 : (rowsPart 30 8).all localCheck=true := by decide +kernel
private theorem band30_9 : (rowsPart 30 9).all localCheck=true := by decide +kernel
private theorem band30_10 : (rowsPart 30 10).all localCheck=true := by decide +kernel
private theorem band30_11 : (rowsPart 30 11).all localCheck=true := by decide +kernel
private theorem band30_12 : (rowsPart 30 12).all localCheck=true := by decide +kernel

private theorem mass30 {a : ℕ} (lo : 1≤a) (hi : a≤12) : (rowsPart 30 a).all localCheck=true := by
  interval_cases a
  · exact band30_1
  · exact band30_2
  · exact band30_3
  · exact band30_4
  · exact band30_5
  · exact band30_6
  · exact band30_7
  · exact band30_8
  · exact band30_9
  · exact band30_10
  · exact band30_11
  · exact band30_12

theorem bands {M a : ℕ} (lo : 26≤M) (hi : M≤30) (ha : a∈List.range' 1 ((M-6)/2)) :
    (rowsPart M a).all localCheck=true := by
  simp only [List.mem_range'_1] at ha
  have lower : 1≤a := by omega
  have upper : a≤(M-6)/2 := by omega
  interval_cases M
  · exact mass26 lower upper
  · exact mass27 lower upper
  · exact mass28 lower upper
  · exact mass29 lower upper
  · exact mass30 lower upper

end NineCensusMiddle
