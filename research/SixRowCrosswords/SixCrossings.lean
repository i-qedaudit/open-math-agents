import FerlandBounds

/-! A white path joining opposite sides of a cut crosses through two adjacent white cells. -/
namespace SixCrossings
open FerlandWalks FerlandBounds
open WeakGrid (Board)

theorem walk_crosses {live : Point → Prop} {p q : Point} (path : Walk live p q) (k : ℕ)
    (left : p.2 ≤ k) (right : k<q.2) : ∃ i, live (i,k) ∧ live (i,k+1) := by
  induction path with
  | start => omega
  | @step a b earlier edge wb ih =>
    by_cases beyond : k<a.2
    · exact ih beyond
    · have same : a.1=b.1 ∧ a.2=k ∧ b.2=k+1 := by unfold Adj at edge; omega
      obtain ⟨hr,ca,cb⟩ := same
      have eqA : (a.1,k)=a := Prod.ext rfl ca.symm
      have eqB : (a.1,k+1)=b := Prod.ext hr cb.symm
      exact ⟨a.1,eqA ▸ earlier.finish,eqB ▸ wb⟩

theorem board_crosses {h w k i j x y : ℕ} {g : Board} (ok : Rules h w g)
    (p : cell h w g (i,x)) (q : cell h w g (j,y)) (lo : x ≤ k) (hi : k<y) :
    ∃ r<h, g r k=true ∧ g r (k+1)=true := by
  obtain ⟨r,a,b⟩ := walk_crosses (ok.connected _ _ p q) k lo hi
  exact ⟨r,a.1,a.2.2,b.2.2⟩

end SixCrossings
