import FerlandColumns
import SixColumnShape

/-! In six rows, occupied columns are intervals. Common white rows connect consecutive columns. -/
namespace SixConnected
open FerlandWalks FerlandBounds SixColumnShape
open WeakGrid (Board transpose)

theorem by_columns {n : ℕ} {g : Board} (minimum : ∀ k<n, RectLines.Minimum 3 6 (transpose g k))
    (origin : cell 6 n g (0,0)) (bridge : ∀ j, j+1<n → ∃ i<6, g i j=true ∧ g i (j+1)=true) :
    Connected (cell 6 n g) := by
  apply FerlandColumns.column_chain origin
  · intro i j k a b
    apply vertical
    intro t low high
    obtain ⟨ai,ak,aw⟩ := a
    obtain ⟨bj,_,bw⟩ := b
    change i<6 at ai
    change j<6 at bj
    refine ⟨by dsimp; omega,ak,?_⟩
    rcases le_total i j with ord|ord
    · exact convex (minimum k ak) ai bj aw bw (by omega) (by omega)
    · exact convex (minimum k ak) bj ai bw aw (by omega) (by omega)
  · intro j hj
    obtain ⟨i,hi,a,b⟩ := bridge j hj
    exact ⟨i,⟨hi,by dsimp; omega,a⟩,⟨hi,hj,b⟩⟩

end SixConnected
