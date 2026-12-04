import SixFoldCenterCases

/-! The last folded column accounts for the white run that crosses the midpoint in each row. -/
namespace SixFoldCenter
open SixFoldCenterCases SixFoldColumns SixFoldWords SixFoldState SixFoldLines SixFoldSteps SixFoldArcs

theorem center_check {s : ℕ} (bound : s<4096) (o : Bool) (m : ℕ) : centered s o m=true ↔ centerRule s o m := by
  by_cases eligible : m=0 ∨ m=30 ∨ m=63
  · rcases eligible with rfl|rfl|rfl
    · exact center_cases ⟨s,bound⟩ o 0
    · exact center_cases ⟨s,bound⟩ o 1
    · exact center_cases ⟨s,bound⟩ o 2
  · have bad : m ∉ options o := by cases o <;> simp [options] at * <;> tauto
    exact ⟨fun h => False.elim (bad (centered_option h)),fun h => False.elim (bad h.1)⟩

def neighbor (l : List ℕ) (o : Bool) (m : ℕ) := if o then m else rotate (lastMask l)
def seam (l : List ℕ) (o : Bool) (m : ℕ) := ∀ i : Fin 6,
  tailRule o (m.testBit i) (tailAge 0 (row i l)) (tailAge 0 (row (5-i.val) l))

theorem contact_iff (l : List ℕ) (bounds : ∀ m ∈ l,m<64) (o : Bool) (m : ℕ) :
    contact (state l) o m ↔ bridge (lastMask l) (neighbor l o m) := by
  unfold contact bridge touch
  rw [state_empty l bounds]
  apply or_congr_right
  apply exists_congr
  intro i
  rw [last_white]
  cases o with
  | true => rfl
  | false =>
    have rev := last_white l (⟨5-i.val,by omega⟩ : Fin 6)
    simp only [rightBit,neighbor,Bool.false_eq_true,if_false,rotate_color]
    exact and_congr_right fun _ => iff_of_eq (congrArg (·=true) rev)

theorem ending (l : List ℕ) (bounds : ∀ m ∈ l,m<64) (o : Bool) (m : ℕ) : centered (state l) o m=true ↔
    m ∈ options o ∧ bridge (lastMask l) (neighbor l o m) ∧ seam l o m := by
  rw [center_check (state_small l)]
  unfold centerRule seam
  rw [contact_iff l bounds]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  have other := age_suffix l (⟨5-i.val,by omega⟩ : Fin 6)
  change age (state l) (5-i.val)=_ at other
  rw [age_suffix,other]
  cases o <;> cases m.testBit i <;> simp [tailRule,cap_long,cap_center,cap_both]

theorem row_rules (l : List ℕ) (o : Bool) (m : ℕ) :
    (∀ i<6, RectLines.Minimum 3 (folded o l m).length (grid (folded o l m) i)) ↔
      (∀ i : Fin 6,passed 0 (row i l)) ∧ seam l o m := by
  have per (i : Fin 6) : RectLines.Minimum 3 (folded o l m).length (grid (folded o l m) i) ↔
      passed 0 (row i l) ∧ passed 0 (row (5-i.val) l) ∧
      tailRule o (m.testBit i) (tailAge 0 (row i l)) (tailAge 0 (row (5-i.val) l)) := by
    rw [show (folded o l m).length=(row i (folded o l m)).length by simp [row]]
    change RectLines.Minimum 3 _ (SixFoldRead.cell (row i (folded o l m))) ↔ _
    rw [←SixFoldRead.minimum,folded_row l m i.isLt o]
    cases o with
    | false => simpa [tailRule] using even_seam (row i l) (row (5-i.val) l)
    | true =>
      simpa only [tailRule,if_true,List.append_assoc,List.cons_append,List.nil_append] using odd_seam (row i l) (row (5-i.val) l) (m.testBit i)
  constructor
  · intro h
    exact ⟨fun i => ((per i).mp (h i i.isLt)).1,fun i => ((per i).mp (h i i.isLt)).2.2⟩
  · rintro ⟨a,b⟩ i hi
    exact (per ⟨i,hi⟩).mpr ⟨a ⟨i,hi⟩,a ⟨5-i,by omega⟩,b ⟨i,hi⟩⟩

end SixFoldCenter
