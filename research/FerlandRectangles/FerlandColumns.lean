import FerlandBounds

/-! Connecting all columns by overlapping white intervals and neighboring horizontal steps. -/
namespace FerlandColumns
open FerlandWalks FerlandBounds
open WeakLines (Line count starts)
open WeakGrid (Board)

def band (top bottom : Bool) : Line := fun i => if i<3 then top else bottom

theorem band_profile (top bottom : Bool) (live : top=true ∨ bottom=true) :
    RectLines.Minimum 3 6 (band top bottom) ∧ count 6 (band top bottom)=1 := by
  cases top <;> cases bottom
  · simp at live
  all_goals constructor
  · have shape : starts 6 (band false true)={3} := by decide
    intro s hs
    rw [shape,Finset.mem_singleton] at hs
    subst s
    exact ⟨by decide,fun i lo _ => by simp [band,show ¬i<3 by omega]⟩
  · decide
  · have shape : starts 6 (band true false)={0} := by decide
    intro s hs
    rw [shape,Finset.mem_singleton] at hs
    subst s
    exact ⟨by decide,fun i _ hi => by simp [band,show i<3 by omega]⟩
  · decide
  · have shape : starts 6 (band true true)={0} := by decide
    intro s hs
    rw [shape,Finset.mem_singleton] at hs
    subst s
    exact ⟨by decide,fun _ _ _ => by simp [band]⟩
  · decide

theorem column_chain {h w : ℕ} {g : Board} (origin : cell h w g (0,0))
    (interval : ∀ i j k, cell h w g (i,k) → cell h w g (j,k) →
      Walk (cell h w g) (i,k) (j,k))
    (bridge : ∀ j, j+1<w → ∃ i, cell h w g (i,j) ∧ cell h w g (i,j+1)) :
    Connected (cell h w g) := by
  apply connected_of_anchor (0,0)
  rintro ⟨i,j⟩ hj
  induction j generalizing i with
  | zero => exact interval _ _ _ origin hj
  | succ j ih =>
    obtain ⟨x,hl,hr⟩ := bridge j hj.2.1
    have cross : Walk (cell h w g) (0,0) (x,j+1) := .step (ih x hl) (Or.inl ⟨rfl,Or.inl rfl⟩) hr
    exact cross.append (interval x i (j+1) hr hj)

end FerlandColumns
