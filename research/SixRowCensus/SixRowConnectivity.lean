import SixRowIntervals

/-! Connectivity of six-row boards, including boards with empty exterior columns. -/
namespace SixRowConnectivity
open FerlandBounds FerlandWalks SixRowIntervals
open WeakGrid (Board transpose)

def column (g : Board) (j : ℕ) : SixWhiteColumns.Column := fun i => g i j
def contiguous (n : ℕ) (g : Board) := ∀ x<n, ∀ y<n, live (column g x) → live (column g y) →
  ∀ j, x ≤ j → j ≤ y → live (column g j)
def adjacentColumns (n : ℕ) (g : Board) :=
  ∀ j, j+1<n → compatible (column g j) (column g (j+1))

theorem vertical_walk {n j a b : ℕ} {g : Board} (minimum : RectLines.Minimum 3 6 (transpose g j))
    (wa : cell 6 n g (a,j)) (wb : cell 6 n g (b,j)) : Walk (cell 6 n g) (a,j) (b,j) := by
  apply vertical
  intro i low high
  obtain ⟨ar,jb,aw⟩ := wa
  obtain ⟨br,_,bw⟩ := wb
  refine ⟨by dsimp at *; omega,jb,?_⟩
  rcases le_total a b with ab|ba
  · exact SixColumnShape.convex minimum ar br aw bw (by omega) (by omega)
  · exact SixColumnShape.convex minimum br ar bw aw (by omega) (by omega)

theorem connection {n : ℕ} {g : Board} (validCols : ∀ j<n, RectLines.Minimum 3 6 (transpose g j)) :
    Connected (cell 6 n g) ↔ contiguous n g ∧ adjacentColumns n g := by
  have legal (j : ℕ) (hj : j<n) : valid (column g j) := (minimum_iff _).mp (validCols j hj)
  have hit {j : ℕ} (hj : j<n) : live (column g j) ↔ ∃ i, cell 6 n g (i,j) := by
    rw [occupied _ (legal j hj)]
    exact ⟨fun ⟨i,white⟩ => ⟨i,i.isLt,hj,white⟩,fun ⟨i,hi,_,white⟩ => ⟨⟨i,hi⟩,white⟩⟩
  constructor
  · intro conn
    constructor
    · intro x hx y hy lx ly j xj jy
      rcases eq_or_lt_of_le jy with rfl|strict
      · exact ly
      obtain ⟨a,wa⟩ := (hit hx).mp lx
      obtain ⟨b,wb⟩ := (hit hy).mp ly
      obtain ⟨i,left,_⟩ := SixCrossings.walk_crosses (conn _ _ wa wb) j xj strict
      exact (hit (by omega)).mpr ⟨i,left⟩
    · intro j hj
      by_cases a : live (column g j)
      · by_cases b : live (column g (j+1))
        · obtain ⟨u,wu⟩ := (hit (by omega)).mp a
          obtain ⟨v,wv⟩ := (hit hj).mp b
          obtain ⟨i,wi,vi⟩ := SixCrossings.walk_crosses (conn _ _ wu wv) j (by dsimp; omega) (by dsimp; omega)
          exact (join _ _ (legal j (by omega)) (legal _ hj) a b).mpr ⟨⟨i,wi.1⟩,wi.2.2,vi.2.2⟩
        · unfold compatible top bottom live at *
          tauto
      · unfold compatible top bottom live at *
        tauto
  · rintro ⟨interval,edges⟩
    have forward (x d : ℕ) (a b : ℕ) (wa : cell 6 n g (a,x)) (wb : cell 6 n g (b,x+d)) :
        Walk (cell 6 n g) (a,x) (b,x+d) := by
      induction d generalizing b with
      | zero => exact vertical_walk (validCols x wa.2.1) wa wb
      | succ d ih =>
        have endLive := (hit wb.2.1).mpr ⟨b,wb⟩
        have mid := interval x wa.2.1 (x+(d+1)) wb.2.1 ((hit wa.2.1).mpr ⟨a,wa⟩) endLive (x+d) (by omega) (by omega)
        have right : x+d+1<n := wb.2.1
        obtain ⟨i,left,next⟩ := (join _ _ (legal (x+d) (by omega)) (legal _ right) mid endLive).mp (edges _ right)
        have wl : cell 6 n g (i,x+d) := ⟨i.isLt,by dsimp; omega,left⟩
        have wr : cell 6 n g (i,x+d+1) := ⟨i.isLt,right,next⟩
        have across : Adj ((i:ℕ),x+d) ((i:ℕ),x+d+1) := Or.inl ⟨rfl,Or.inl rfl⟩
        exact ((ih i wl).step across wr).append (vertical_walk (validCols _ right) wr wb)
    rintro ⟨a,x⟩ ⟨b,y⟩ wa wb
    rcases le_total x y with xy|yx
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le xy
      exact forward x d a b wa wb
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le yx
      exact (forward y d b a wb wa).reverse

end SixRowConnectivity
