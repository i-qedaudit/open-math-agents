import SixBlackUpper
import SixConnected

/-! The ten permitted columns in a saturated six-row rectangle and a local test for connectivity. -/
namespace SixWhiteColumns
open Finset WeakLines FerlandWalks FerlandBounds RectGrid BlackBands
open WeakGrid (Board transpose)
abbrev Column := Fin 6 → Bool
def columns : List ℕ := [7,14,28,56,15,30,60,31,62,63]
def prev (i : Fin 6) : Fin 6 := ⟨i-1,by have := i.isLt; omega⟩

def test (v : Column) := (∃ i, v i=true) ∧ ∀ i : Fin 6, v i=true → ((i:ℕ)=0 ∨ v (prev i)=false) →
  (i:ℕ)+3 ≤ 6 ∧ ∀ j : Fin 6, i ≤ j → (j:ℕ)<(i:ℕ)+3 → v j=true
instance (v : Column) : Decidable (test v) := by unfold test; infer_instance

def paints (m : ℕ) (v : Column) := ∀ i : Fin 6, v i=m.testBit i
instance (m : ℕ) (v : Column) : Decidable (paints m v) := by unfold paints; infer_instance

set_option maxRecDepth 10000 in
theorem mask_table : ∀ v : Column, test v ↔ ∃ m ∈ columns, paints m v := by decide +kernel

theorem line_test (w : Line) : (RectLines.Minimum 3 6 w ∧ ∃ i<6, w i=true) ↔ test (fun i => w i) := by
  constructor
  · rintro ⟨valid,i,hi,live⟩
    refine ⟨⟨⟨i,hi⟩,live⟩,?_⟩
    intro z white start
    have right := valid z (mem_starts.mpr ⟨z.isLt,white,start⟩)
    exact ⟨right.1,fun j lo up => right.2 j lo up⟩
  · rintro ⟨⟨i,white⟩,valid⟩
    refine ⟨?_,⟨i,i.isLt,white⟩⟩
    intro z start
    obtain ⟨bound,live,edge⟩ := mem_starts.mp start
    have ok := valid ⟨z,bound⟩ live edge
    have fits : z+3 ≤ 6 := ok.1
    exact ⟨fits,fun j lo up => ok.2 ⟨j,by omega⟩ lo up⟩

theorem one {w : Line} (admissible : test (fun i => w i)) : count 6 w=1 := by
  obtain ⟨valid,i,hi,white⟩ := (line_test w).mpr admissible
  obtain ⟨j,hj,_,_⟩ := SixColumnShape.covering hi white
  have pos : 0<count 6 w := card_pos.mpr ⟨j,hj⟩
  have cap := line_bound (t:=1) valid
  change count 6 w ≤ 1 at cap
  omega

theorem intersections {n : ℕ} {g : Board} (hn : 0<n)
    (col : ∀ j<n, test (fun i => g i j)) :
    Connected (cell 6 n g) ↔ ∀ j, j+1<n → ∃ i<6, g i j=true ∧ g i (j+1)=true := by
  have origin := (col 0 hn).1
  obtain ⟨root,wroot⟩ := origin
  constructor
  · intro conn j hj
    obtain ⟨last,endW⟩ := (col (n-1) (by omega)).1
    obtain ⟨i,left,right⟩ := SixCrossings.walk_crosses
      (conn (root,0) (last,n-1) ⟨root.isLt,hn,wroot⟩ ⟨last.isLt,by omega,endW⟩) j (by omega) (by dsimp; omega)
    exact ⟨i,left.1,left.2.2,right.2.2⟩
  · intro through
    have verticalWalk {a b j : ℕ} (wa : cell 6 n g (a,j)) (wb : cell 6 n g (b,j)) :
        Walk (cell 6 n g) (a,j) (b,j) := by
      apply vertical
      intro i lo up
      obtain ⟨ar,jb,aw⟩ := wa
      obtain ⟨br,_,bw⟩ := wb
      have legal := ((line_test (transpose g j)).mpr (col j jb)).1
      refine ⟨by dsimp at *; omega,jb,?_⟩
      rcases le_total a b with ab|ba
      · exact SixColumnShape.convex legal ar br aw bw (by omega) (by omega)
      · exact SixColumnShape.convex legal br ar bw aw (by omega) (by omega)
    apply connected_of_anchor (root,0)
    rintro ⟨i,j⟩ live
    induction j generalizing i with
    | zero => exact verticalWalk ⟨root.isLt,hn,wroot⟩ live
    | succ j ih =>
      obtain ⟨z,hz,left,right⟩ := through j live.2.1
      have hr : cell 6 n g (z,j+1) := ⟨hz,live.2.1,right⟩
      have edge : Adj (z,j) (z,j+1) := Or.inl ⟨rfl,Or.inl rfl⟩
      have reach : Walk (cell 6 n g) (root,0) (z,j+1) :=
        .step (ih z ⟨hz,by have := live.2.1; dsimp at *; omega,left⟩) edge hr
      exact reach.append (verticalWalk hr live)

end SixWhiteColumns
