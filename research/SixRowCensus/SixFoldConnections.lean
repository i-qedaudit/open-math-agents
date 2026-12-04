import SixRowConnectivity

/-! On a half-turn grid, connectivity can be tested from the left edge up to the middle. -/
namespace SixFoldConnections
open FerlandBounds FerlandWalks SixRowConnectivity SixRowIntervals
open WeakGrid (Board transpose)

def toMiddle (n : ℕ) (g : Board) := ∀ j, 2*j+1<n → live (column g j) →
  ∃ i<6, g i j=true ∧ g i (j+1)=true

theorem midpoint {n : ℕ} {g : Board} (cols : ∀ j<n, RectLines.Minimum 3 6 (transpose g j))
    (rot : Symmetric 6 n g) : Connected (cell 6 n g) ↔ toMiddle n g := by
  have active {j i : ℕ} (w : cell 6 n g (i,j)) : live (column g j) :=
    (occupied _ ((minimum_iff _).mp (cols _ w.2.1))).mpr ⟨⟨i,w.1⟩,w.2.2⟩
  have turnCell {i j : ℕ} (w : cell 6 n g (i,j)) : cell 6 n g (5-i,n-1-j) :=
    ⟨by dsimp; omega,by have := w.2.1; dsimp at *; omega,(rot i w.1 j w.2.1).trans w.2.2⟩
  constructor
  · intro conn j hj alive
    have ok := (minimum_iff _).mp (cols j (by omega))
    obtain ⟨i,white⟩ := (occupied _ ok).mp alive
    have w : cell 6 n g (i,j) := ⟨i.isLt,by dsimp; omega,white⟩
    obtain ⟨r,wa,wb⟩ := SixCrossings.walk_crosses (conn _ _ w (turnCell w)) j (by rfl) (by dsimp; omega)
    exact ⟨r,wa.1,wa.2.2,wb.2.2⟩
  · intro bridge
    have forward (d j a : ℕ) (eq : j+d=n/2) (w : cell 6 n g (a,j)) :
        ∃ r, Walk (cell 6 n g) (a,j) (r,n/2) := by
      induction d generalizing j a with
      | zero =>
        rw [←eq]
        exact ⟨a,.start _ w⟩
      | succ d ih =>
        obtain ⟨i,hi,left,right⟩ := bridge j (by omega) (active w)
        have wl : cell 6 n g (i,j) := ⟨hi,w.2.1,left⟩
        have wr : cell 6 n g (i,j+1) := ⟨hi,by dsimp; omega,right⟩
        have h := (vertical_walk (cols j w.2.1) w wl).step (show Adj (i,j) (i,j+1) from Or.inl ⟨rfl,Or.inl rfl⟩) wr
        obtain ⟨r,tail⟩ := ih (j+1) i (by omega) wr
        exact ⟨r,h.append tail⟩
    have backward (d j a : ℕ) (eq : n/2+d=j) (w : cell 6 n g (a,j)) :
        ∃ r, Walk (cell 6 n g) (a,j) (r,n/2) := by
      induction d generalizing j a with
      | zero =>
        change n/2=j at eq
        rw [eq]
        exact ⟨a,.start _ w⟩
      | succ d ih =>
        have bound : j<n := w.2.1
        obtain ⟨i,hi,left,right⟩ := bridge (n-1-j) (by omega) (active (turnCell w))
        have wl : cell 6 n g (i,n-1-j) := ⟨hi,by dsimp; omega,left⟩
        have wr : cell 6 n g (i,n-1-j+1) := ⟨hi,by dsimp; omega,right⟩
        have a₀ := turnCell wl
        have a₁ := turnCell wr
        rw [show n-1-(n-1-j)=j by omega] at a₀
        rw [show n-1-(n-1-j+1)=j-1 by omega] at a₁
        have e : Adj (5-i,j) (5-i,j-1) := Or.inl ⟨rfl,Or.inr (by dsimp; omega)⟩
        have h := (vertical_walk (cols j bound) w a₀).step e a₁
        obtain ⟨r,tail⟩ := ih (j-1) (5-i) (by omega) a₁
        exact ⟨r,h.append tail⟩
    have reaches (a j : ℕ) (w : cell 6 n g (a,j)) : ∃ r, Walk (cell 6 n g) (a,j) (r,n/2) := by
      by_cases le : j ≤ n/2
      · exact forward (n/2-j) j a (by omega) w
      · exact backward (j-n/2) j a (by omega) w
    rintro ⟨a,j⟩ ⟨b,k⟩ left right
    obtain ⟨r,p⟩ := reaches a j left
    obtain ⟨z,q⟩ := reaches b k right
    exact (p.append (vertical_walk (cols _ p.finish.2.1) p.finish q.finish)).append q.reverse

end SixFoldConnections
