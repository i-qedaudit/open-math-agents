import SixWhiteColumns

/-! A six-cell column has a direct description in terms of its two middle cells. -/
namespace SixRowIntervals
open SixWhiteColumns WeakLines
open WeakGrid (Board transpose)

def valid (v : Column) := (∀ i, v i=false) ∨ test v
instance (v : Column) : Decidable (valid v) := by unfold valid; infer_instance

def live (v : Column) := v 2=true ∨ v 3=true
def top (v : Column) := v 2=true ∧ v 3=false
def bottom (v : Column) := v 2=false ∧ v 3=true
def chain (a b c : Bool) := (a=true → b=true) ∧ (b=true → c=true)
def shape (v : Column) :=
  chain (v 0) (v 1) (v 2) ∧ chain (v 5) (v 4) (v 3) ∧
  (top v → v 0=true) ∧ (bottom v → v 5=true) ∧
  (v 2=true → v 3=true → v 1=true ∨ v 4=true)
def compatible (v w : Column) := ¬(top v ∧ bottom w) ∧ ¬(bottom v ∧ top w)
instance (v : Column) : Decidable (live v) := by unfold live; infer_instance
instance (v : Column) : Decidable (top v) := by unfold top; infer_instance
instance (v : Column) : Decidable (bottom v) := by unfold bottom; infer_instance
instance (a b c : Bool) : Decidable (chain a b c) := by unfold chain; infer_instance
instance (v : Column) : Decidable (shape v) := by unfold shape; infer_instance
instance (v w : Column) : Decidable (compatible v w) := by unfold compatible; infer_instance

theorem column_shape : ∀ v : Column, valid v ↔ shape v := by decide +kernel
theorem occupied : ∀ v : Column, valid v → (live v ↔ ∃ i, v i=true) := by decide +kernel
theorem join : ∀ v w : Column, valid v → valid w → live v → live w →
    (compatible v w ↔ ∃ i, v i=true ∧ w i=true) := by decide +kernel

theorem minimum_iff (w : Line) : RectLines.Minimum 3 6 w ↔ valid (fun i => w i) := by
  constructor
  · intro h
    by_cases ex : ∃ i<6, w i=true
    · exact Or.inr ((line_test w).mp ⟨h,ex⟩)
    · exact Or.inl (fun i => Bool.eq_false_iff.mpr (fun white => ex ⟨i,i.isLt,white⟩))
  · rintro (empty|real)
    · intro s hs
      obtain ⟨bound,white,_⟩ := mem_starts.mp hs
      exact False.elim (by have eq := empty ⟨s,bound⟩; simp [white] at eq)
    · exact ((line_test w).mpr real).1

theorem count_iff (w : Line) (ok : RectLines.Minimum 3 6 w) :
    count 6 w=if live (fun i => w i) then 1 else 0 := by
  have legal := (minimum_iff w).mp ok
  split_ifs with yes
  · obtain ⟨i,h⟩ := (occupied _ legal).mp yes
    exact one ((line_test w).mp ⟨ok,i,i.isLt,h⟩)
  · have empty : starts 6 w=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨bound,white,_⟩ := mem_starts.mp hs
      exact yes ((occupied _ legal).mpr ⟨⟨s,bound⟩,white⟩)
    simp [count,empty]

end SixRowIntervals
