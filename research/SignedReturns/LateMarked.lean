import MarkedReturns

namespace SignedReturns

open Equiv SignedBallot
open scoped BigOperators Classical

theorem cutTimes_le (ds : List ℕ) {k : ℕ} (hk : k ∈ cutTimes ds) : k ≤ ds.sum := by
  induction ds generalizing k with
  | nil => simpa [cutTimes] using hk
  | cons d ds ih =>
    rcases Finset.mem_insert.mp hk with rfl | hm
    · exact Nat.zero_le _
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
      exact Nat.add_le_add_left (ih hj) d

/-- Prescribed prefix equalities for the original positive labels of the permutation. -/
def lateMarked (ds : List ℕ) (σ : Perm (Fin ds.sum)) : Prop :=
  lateGrowing σ ∧ ∀ k ∈ cutTimes ds,
    (∑ i : Fin ds.sum, if i.val < k then ((σ i).val : ℝ)+1 else 0) = (k : ℝ)*((ds.sum : ℝ)+1)/2

theorem late_marked_iff (ds : List ℕ) (σ : Perm (Fin ds.sum)) :
    lateMarked ds σ ↔ marked ds (centered ds.sum ∘ σ) := by
  unfold lateMarked marked
  rw [late_iff_legal]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  let j : Fin (ds.sum+1) := ⟨k, Nat.lt_succ_of_le (cutTimes_le ds hk)⟩
  change _ ↔ prefixSum (centered ds.sum ∘ σ) j = 0
  rw [centered_prefix, mul_comm ((ds.sum : ℝ)+1)]
  change _ ↔ 2*(∑ i : Fin ds.sum, if i.val < k then ((σ i).val : ℝ)+1 else 0) - (k : ℝ)*((ds.sum : ℝ)+1) = 0
  constructor <;> intro h <;> linarith

noncomputable def lateMarkedCount (ds : List ℕ) (s : ℤ) : ℕ :=
  (Finset.univ.filter (fun σ : Perm (Fin ds.sum) => lateMarked ds σ ∧ (Perm.sign σ : ℤ) = s)).card

theorem late_marked_signed (ds : List ℕ) :
    (lateMarkedCount ds 1 : ℤ) - lateMarkedCount ds (-1) = signedFor (marked ds) (centered ds.sum) := by
  unfold lateMarkedCount signedFor
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : lateMarked ds σ
  · rcases Int.units_eq_one_or (Perm.sign σ) with hp | hp <;> simp only [h, (late_marked_iff ds σ).mp h, hp,
      true_and, if_true, Units.val_one, Units.val_neg] <;> decide
  · simp only [h, mt (late_marked_iff ds σ).mpr h, false_and, if_false, sub_zero]

theorem late_marked_formula (ds : List ℕ) :
    (lateMarkedCount ds 1 : ℤ) - lateMarkedCount ds (-1) =
      if oddBlocks ds = ds.sum%2 then orientation ds.sum * (((ds.sum/2).factorial / denominator ds : ℕ) : ℤ) else 0 := by
  rw [late_marked_signed,marked_formula ds _ (centered_strict _)]
  simp [centered_symmetric]

end SignedReturns
