import SixConnected

/-! A kernel-checkable certificate for each small exceptional grid, read in printed row order. -/
namespace SixFinite
open FerlandBounds FerlandColumns RectLines RectGrid SixConnected
open WeakGrid (Board transpose)
open WeakLines (Line starts mem_starts)

def diagram (rows : List String) : Board := fun i j => decide (((rows[i]?.getD "").toList[j]?)=some '.')

def checkLine (n : ℕ) (w : Line) : Prop :=
  ∀ s : Fin n, w s=true → (s.val=0 ∨ w (s.val-1)=false) →
    s.val+3 ≤ n ∧ w (s.val+1)=true ∧ w (s.val+2)=true

instance (n : ℕ) (w : Line) : Decidable (checkLine n w) := by unfold checkLine; infer_instance

theorem line_ok {n : ℕ} {w : Line} (h : checkLine n w) : Minimum 3 n w := by
  intro s hs
  obtain ⟨fit,white,start⟩ := mem_starts.mp hs
  obtain ⟨room,next,last⟩ := h ⟨s,fit⟩ white start
  refine ⟨room,?_⟩
  intro i low high
  rcases (show i=s ∨ i=s+1 ∨ i=s+2 by omega) with rfl|rfl|rfl
  · exact white
  · exact next
  · exact last

theorem certify (n value : ℕ) (g : Board) (hn : 0<n) (first : g 0 0=true)
    (rows : ∀ i : Fin 6, checkLine n (g i)) (cols : ∀ j : Fin n, checkLine 6 (transpose g j))
    (turn : ∀ i : Fin 6, ∀ j : Fin n, g (5-i.val) (n-1-j.val)=g i j)
    (cross : ∀ j : Fin n, j.val+1<n → ∃ i : Fin 6, g i j=true ∧ g i (j.val+1)=true)
    (counted : clues 6 n g=value) : value ∈ scores 6 n := by
  have col (j : ℕ) (hj : j<n) := line_ok (cols ⟨j,hj⟩)
  refine ⟨g,⟨⟨fun i hi => line_ok (rows ⟨i,hi⟩),col⟩,fun i hi j hj => turn ⟨i,hi⟩ ⟨j,hj⟩,?_⟩,counted⟩
  apply by_columns col ⟨by decide,hn,first⟩
  intro j hj
  obtain ⟨i,w,w'⟩ := cross ⟨j,by omega⟩ hj
  exact ⟨i,i.isLt,w,w'⟩

end SixFinite
