import NineCensusCheck

/-! Kernel evaluations of the height certificate for core masses 31 through 33. -/
namespace NineCensusUpper
open NineCensusCheck NineCensusTable

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem band31_1 : (rowsPart 31 1).all localCheck=true := by decide +kernel
private theorem band31_2 : (rowsPart 31 2).all localCheck=true := by decide +kernel
private theorem band31_3 : (rowsPart 31 3).all localCheck=true := by decide +kernel
private theorem band31_4 : (rowsPart 31 4).all localCheck=true := by decide +kernel
private theorem band31_5 : (rowsPart 31 5).all localCheck=true := by decide +kernel
private theorem band31_6 : (rowsPart 31 6).all localCheck=true := by decide +kernel
private theorem band31_7 : (rowsPart 31 7).all localCheck=true := by decide +kernel
private theorem band31_8 : (rowsPart 31 8).all localCheck=true := by decide +kernel
private theorem band31_9 : (rowsPart 31 9).all localCheck=true := by decide +kernel
private theorem band31_10 : (rowsPart 31 10).all localCheck=true := by decide +kernel
private theorem band31_11 : (rowsPart 31 11).all localCheck=true := by decide +kernel
private theorem band31_12 : (rowsPart 31 12).all localCheck=true := by decide +kernel

private theorem mass31 {a : ℕ} (lo : 1≤a) (hi : a≤12) : (rowsPart 31 a).all localCheck=true := by
  interval_cases a
  · exact band31_1
  · exact band31_2
  · exact band31_3
  · exact band31_4
  · exact band31_5
  · exact band31_6
  · exact band31_7
  · exact band31_8
  · exact band31_9
  · exact band31_10
  · exact band31_11
  · exact band31_12

private theorem band32_1 : (rowsPart 32 1).all localCheck=true := by decide +kernel
private theorem band32_2 : (rowsPart 32 2).all localCheck=true := by decide +kernel
private theorem band32_3 : (rowsPart 32 3).all localCheck=true := by decide +kernel
private theorem band32_4 : (rowsPart 32 4).all localCheck=true := by decide +kernel
private theorem band32_5 : (rowsPart 32 5).all localCheck=true := by decide +kernel
private theorem band32_6 : (rowsPart 32 6).all localCheck=true := by decide +kernel
private theorem band32_7 : (rowsPart 32 7).all localCheck=true := by decide +kernel
private theorem band32_8 : (rowsPart 32 8).all localCheck=true := by decide +kernel
private theorem band32_9 : (rowsPart 32 9).all localCheck=true := by decide +kernel
private theorem band32_10 : (rowsPart 32 10).all localCheck=true := by decide +kernel
private theorem band32_11 : (rowsPart 32 11).all localCheck=true := by decide +kernel
private theorem band32_12 : (rowsPart 32 12).all localCheck=true := by decide +kernel
private theorem band32_13 : (rowsPart 32 13).all localCheck=true := by decide +kernel

private theorem mass32 {a : ℕ} (lo : 1≤a) (hi : a≤13) : (rowsPart 32 a).all localCheck=true := by
  interval_cases a
  · exact band32_1
  · exact band32_2
  · exact band32_3
  · exact band32_4
  · exact band32_5
  · exact band32_6
  · exact band32_7
  · exact band32_8
  · exact band32_9
  · exact band32_10
  · exact band32_11
  · exact band32_12
  · exact band32_13

private theorem band33_1 : (rowsPart 33 1).all localCheck=true := by decide +kernel
private theorem band33_2 : (rowsPart 33 2).all localCheck=true := by decide +kernel
private theorem band33_3 : (rowsPart 33 3).all localCheck=true := by decide +kernel
private theorem band33_4 : (rowsPart 33 4).all localCheck=true := by decide +kernel
private theorem band33_5 : (rowsPart 33 5).all localCheck=true := by decide +kernel
private theorem band33_6 : (rowsPart 33 6).all localCheck=true := by decide +kernel
private theorem band33_7 : (rowsPart 33 7).all localCheck=true := by decide +kernel
private theorem band33_8 : (rowsPart 33 8).all localCheck=true := by decide +kernel
private theorem band33_9 : (rowsPart 33 9).all localCheck=true := by decide +kernel
private theorem band33_10 : (rowsPart 33 10).all localCheck=true := by decide +kernel
private theorem band33_11 : (rowsPart 33 11).all localCheck=true := by decide +kernel
private theorem band33_12 : (rowsPart 33 12).all localCheck=true := by decide +kernel
private theorem band33_13 : (rowsPart 33 13).all localCheck=true := by decide +kernel

private theorem mass33 {a : ℕ} (lo : 1≤a) (hi : a≤13) : (rowsPart 33 a).all localCheck=true := by
  interval_cases a
  · exact band33_1
  · exact band33_2
  · exact band33_3
  · exact band33_4
  · exact band33_5
  · exact band33_6
  · exact band33_7
  · exact band33_8
  · exact band33_9
  · exact band33_10
  · exact band33_11
  · exact band33_12
  · exact band33_13

theorem bands {M a : ℕ} (lo : 31≤M) (hi : M≤33) (ha : a∈List.range' 1 ((M-6)/2)) :
    (rowsPart M a).all localCheck=true := by
  simp only [List.mem_range'_1] at ha
  have lower : 1≤a := by omega
  have upper : a≤(M-6)/2 := by omega
  interval_cases M
  · exact mass31 lower upper
  · exact mass32 lower upper
  · exact mass33 lower upper

end NineCensusUpper
