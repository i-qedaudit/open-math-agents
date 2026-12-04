import KaprekarBoundaryFormula

/-! Only two short diagonals and, in even bases, one unrestricted diagonal can contribute. -/
namespace KaprekarBoundaryGeometry
open Finset KaprekarMomentTerms KaprekarMomentWindows KaprekarLevelGeometry KaprekarImageCodes
open KaprekarBoundaryFormula

theorem broad_deficit {b a d : ℕ} (hb : 2≤b) (pa : 1≤a) (ah : a≤half b) (dh : d≤half b) :
    deficit b a d broad=if rank b=half b ∧ a=d+1 then half b-d else 0 := by
  obtain ⟨ac,fr⟩ := broad_dims hb ah dh
  have en : enabled b a d broad := by simp [enabled,broad]
  simp only [deficit,en,true_and,ac,fr]
  unfold half rank at *
  split_ifs <;> omega

theorem low_deficit {b a d : ℕ} (hb : 4≤b) (pa : 1≤a) (ah : a≤half b) (pd : 1≤d) :
    deficit b a d low=
      (if d=a ∧ a<half b then 1 else 0) + (if a=d+1 ∧ a<half b then 2 else 0) := by
  have en : enabled b a d low ↔ a<b-a ∧ d≤a := by simp [enabled,low]
  simp only [deficit,en,free,axes_eq (by omega : 2≤b)]
  unfold width stop start lower low half rank at *
  simp only [Bool.false_eq_true,if_false,if_true] at *
  split_ifs <;> omega

end KaprekarBoundaryGeometry
