import research.PrimitiveThreeSquares.Census

/-! The three primitive representations of 4075. -/

namespace ThreeSquareRanges

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_count : (OMA.S_oeis_a223734.reps 4075).encard=3 := by
  have entry : (windowArray 4075 4075 63)[4075-4075]?.getD 0=3 := by decide +kernel
  have h := window_at 4075 4075 63 4075 (by decide) (by decide)
  have count := reps_count 4075 63 4075 (by decide) (by decide)
  change (OMA.S_oeis_a223734.reps 4075).encard=_ at count
  rw [←h,entry] at count
  exact count

theorem endpoint_term : OMA.S_oeis_a223734.IsTerm 4075 := ⟨by decide,endpoint_count⟩

theorem endpoint_representations : OMA.S_oeis_a223734.reps 4075 =
    {(5,9,63), (23,39,45), (31,33,45)} := by
  let s : Finset Triple := {(5,9,63),(23,39,45),(31,33,45)}
  have coe : (↑s : Set Triple)={(5,9,63),(23,39,45),(31,33,45)} := by simp [s]
  rw [←coe]
  apply Eq.symm
  apply s.finite_toSet.eq_of_subset_of_encard_le
  · intro t ht
    change t ∈ s at ht
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp only [OMA.S_oeis_a223734.reps,Set.mem_ofPred_eq] <;> decide +kernel
  · rw [endpoint_count,Set.encard_coe_eq_coe_finsetCard]
    decide

end ThreeSquareRanges
