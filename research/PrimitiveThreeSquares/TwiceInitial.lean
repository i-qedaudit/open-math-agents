import OMAReductions.R_oeis_a223733_R1
import research.PrimitiveThreeSquares.Multiplicity

/-! Direct verification of the 147 A223733 terms up to 1885 and its two triples. -/

namespace ThreeSquareTwiceInitial
open ThreeSquareMultiplicity
set_option Elab.async false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1_64 : census 2 1 64=8 :=
  certify 2 1 64 8 8 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_65_128 : census 2 65 128=20 :=
  certify 2 65 128 11 20 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_129_192 : census 2 129 192=15 :=
  certify 2 129 192 13 15 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_193_256 : census 2 193 256=15 :=
  certify 2 193 256 16 15 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_257_320 : census 2 257 320=14 :=
  certify 2 257 320 17 14 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_321_384 : census 2 321 384=15 :=
  certify 2 321 384 19 15 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_385_448 : census 2 385 448=4 :=
  certify 2 385 448 21 4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_449_512 : census 2 449 512=9 :=
  certify 2 449 512 22 9 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_513_576 : census 2 513 576=9 :=
  certify 2 513 576 24 9 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_577_640 : census 2 577 640=6 :=
  certify 2 577 640 25 6 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_641_704 : census 2 641 704=5 :=
  certify 2 641 704 26 5 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_705_768 : census 2 705 768=6 :=
  certify 2 705 768 27 6 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_769_832 : census 2 769 832=1 :=
  certify 2 769 832 28 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_833_896 : census 2 833 896=4 :=
  certify 2 833 896 29 4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_897_960 : census 2 897 960=4 :=
  certify 2 897 960 30 4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_961_1024 : census 2 961 1024=1 :=
  certify 2 961 1024 32 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1025_1088 : census 2 1025 1088=1 :=
  certify 2 1025 1088 32 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1089_1152 : census 2 1089 1152=3 :=
  certify 2 1089 1152 33 3 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1153_1216 : census 2 1153 1216=1 :=
  certify 2 1153 1216 34 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1217_1280 : census 2 1217 1280=1 :=
  certify 2 1217 1280 35 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1281_1344 : census 2 1281 1344=1 :=
  certify 2 1281 1344 36 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1345_1408 : census 2 1345 1408=0 :=
  certify 2 1345 1408 37 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1409_1472 : census 2 1409 1472=2 :=
  certify 2 1409 1472 38 2 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1473_1536 : census 2 1473 1536=0 :=
  certify 2 1473 1536 39 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1537_1600 : census 2 1537 1600=1 :=
  certify 2 1537 1600 40 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1601_1664 : census 2 1601 1664=0 :=
  certify 2 1601 1664 40 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1665_1728 : census 2 1665 1728=0 :=
  certify 2 1665 1728 41 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1729_1792 : census 2 1729 1792=0 :=
  certify 2 1729 1792 42 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1793_1856 : census 2 1793 1856=0 :=
  certify 2 1793 1856 43 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem count_1857_1885 : census 2 1857 1885=1 :=
  certify 2 1857 1885 43 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem joined_65_192 : census 2 65 192=35 :=
  combine 2 65 128 192 20 15 (by decide) (by decide) count_65_128 count_129_192

private theorem joined_1_192 : census 2 1 192=43 :=
  combine 2 1 64 192 8 35 (by decide) (by decide) count_1_64 joined_65_192

private theorem joined_193_320 : census 2 193 320=29 :=
  combine 2 193 256 320 15 14 (by decide) (by decide) count_193_256 count_257_320

private theorem joined_321_448 : census 2 321 448=19 :=
  combine 2 321 384 448 15 4 (by decide) (by decide) count_321_384 count_385_448

private theorem joined_193_448 : census 2 193 448=48 :=
  combine 2 193 320 448 29 19 (by decide) (by decide) joined_193_320 joined_321_448

private theorem joined_1_448 : census 2 1 448=91 :=
  combine 2 1 192 448 43 48 (by decide) (by decide) joined_1_192 joined_193_448

private theorem joined_449_576 : census 2 449 576=18 :=
  combine 2 449 512 576 9 9 (by decide) (by decide) count_449_512 count_513_576

private theorem joined_577_704 : census 2 577 704=11 :=
  combine 2 577 640 704 6 5 (by decide) (by decide) count_577_640 count_641_704

private theorem joined_449_704 : census 2 449 704=29 :=
  combine 2 449 576 704 18 11 (by decide) (by decide) joined_449_576 joined_577_704

private theorem joined_705_832 : census 2 705 832=7 :=
  combine 2 705 768 832 6 1 (by decide) (by decide) count_705_768 count_769_832

private theorem joined_833_960 : census 2 833 960=8 :=
  combine 2 833 896 960 4 4 (by decide) (by decide) count_833_896 count_897_960

private theorem joined_705_960 : census 2 705 960=15 :=
  combine 2 705 832 960 7 8 (by decide) (by decide) joined_705_832 joined_833_960

private theorem joined_449_960 : census 2 449 960=44 :=
  combine 2 449 704 960 29 15 (by decide) (by decide) joined_449_704 joined_705_960

private theorem joined_1_960 : census 2 1 960=135 :=
  combine 2 1 448 960 91 44 (by decide) (by decide) joined_1_448 joined_449_960

private theorem joined_1025_1152 : census 2 1025 1152=4 :=
  combine 2 1025 1088 1152 1 3 (by decide) (by decide) count_1025_1088 count_1089_1152

private theorem joined_961_1152 : census 2 961 1152=5 :=
  combine 2 961 1024 1152 1 4 (by decide) (by decide) count_961_1024 joined_1025_1152

private theorem joined_1153_1280 : census 2 1153 1280=2 :=
  combine 2 1153 1216 1280 1 1 (by decide) (by decide) count_1153_1216 count_1217_1280

private theorem joined_1281_1408 : census 2 1281 1408=1 :=
  combine 2 1281 1344 1408 1 0 (by decide) (by decide) count_1281_1344 count_1345_1408

private theorem joined_1153_1408 : census 2 1153 1408=3 :=
  combine 2 1153 1280 1408 2 1 (by decide) (by decide) joined_1153_1280 joined_1281_1408

private theorem joined_961_1408 : census 2 961 1408=8 :=
  combine 2 961 1152 1408 5 3 (by decide) (by decide) joined_961_1152 joined_1153_1408

private theorem joined_1409_1536 : census 2 1409 1536=2 :=
  combine 2 1409 1472 1536 2 0 (by decide) (by decide) count_1409_1472 count_1473_1536

private theorem joined_1537_1664 : census 2 1537 1664=1 :=
  combine 2 1537 1600 1664 1 0 (by decide) (by decide) count_1537_1600 count_1601_1664

private theorem joined_1409_1664 : census 2 1409 1664=3 :=
  combine 2 1409 1536 1664 2 1 (by decide) (by decide) joined_1409_1536 joined_1537_1664

private theorem joined_1665_1792 : census 2 1665 1792=0 :=
  combine 2 1665 1728 1792 0 0 (by decide) (by decide) count_1665_1728 count_1729_1792

private theorem joined_1793_1885 : census 2 1793 1885=1 :=
  combine 2 1793 1856 1885 0 1 (by decide) (by decide) count_1793_1856 count_1857_1885

private theorem joined_1665_1885 : census 2 1665 1885=1 :=
  combine 2 1665 1792 1885 0 1 (by decide) (by decide) joined_1665_1792 joined_1793_1885

private theorem joined_1409_1885 : census 2 1409 1885=4 :=
  combine 2 1409 1664 1885 3 1 (by decide) (by decide) joined_1409_1664 joined_1665_1885

private theorem joined_961_1885 : census 2 961 1885=12 :=
  combine 2 961 1408 1885 8 4 (by decide) (by decide) joined_961_1408 joined_1409_1885

private theorem joined_1_1885 : census 2 1 1885=147 :=
  combine 2 1 960 1885 135 12 (by decide) (by decide) joined_1_960 joined_961_1885

theorem exactly_147 :
    {n : ℕ | n≤1885 ∧ OMA.S_oeis_a223733.IsTerm n}.ncard=147 := by
  have eq : {n : ℕ | n≤1885 ∧ OMA.S_oeis_a223733.IsTerm n} =
      {n : ℕ | 1≤n ∧ n≤1885 ∧ hasCount 2 n} := by
    ext n
    constructor
    · rintro ⟨hi,term⟩
      exact ⟨term.1,hi,term⟩
    · rintro ⟨_,hi,term⟩
      exact ⟨hi,term⟩
  rw [eq]
  exact joined_1_1885

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem endpoint_count : (OMA.S_oeis_a223733.reps 1885).encard=2 := by
  have entry : (ThreeSquareRanges.windowArray 1885 1885 43)[1885-1885]?.getD 0=2 := by decide +kernel
  have h := ThreeSquareRanges.window_at 1885 1885 43 1885 (by decide) (by decide)
  have count := ThreeSquareRanges.reps_count 1885 43 1885 (by decide) (by decide)
  change (OMA.S_oeis_a223733.reps 1885).encard=_ at count
  rw [←h,entry] at count
  exact count

theorem endpoint_term : OMA.S_oeis_a223733.IsTerm 1885 := ⟨by decide,endpoint_count⟩

theorem endpoint_representations : OMA.S_oeis_a223733.reps 1885 =
    {(12,29,30),(16,27,30)} := by
  let s : Finset ThreeSquareRanges.Triple := {(12,29,30),(16,27,30)}
  have coe : (↑s : Set ThreeSquareRanges.Triple)={(12,29,30),(16,27,30)} := by simp [s]
  rw [←coe]
  apply Eq.symm
  apply s.finite_toSet.eq_of_subset_of_encard_le
  · intro t ht
    change t ∈ s at ht
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp only [OMA.S_oeis_a223733.reps,Set.mem_ofPred_eq] <;> decide +kernel
  · rw [endpoint_count,Set.encard_coe_eq_coe_finsetCard]
    decide

end ThreeSquareTwiceInitial
