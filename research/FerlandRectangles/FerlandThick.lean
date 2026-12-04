import FerlandExpansion
import FerlandTiling

/-! The expanded periodic board meets all rules and saturates every line. -/
namespace FerlandThick
open FerlandBounds FerlandWalks FerlandExpansion FerlandTile FerlandTiling
open FerlandPeriodic RectGrid
open WeakGrid (Board transpose)

def limit (r : ℕ) := 4*(r+1)+1
def grid (r c : ℕ) : Board := expand (limit r) (limit c) core

theorem dimension (r : ℕ) : extent (limit r)=side (r+2) := by unfold extent limit side; omega
theorem core_size (r : ℕ) : limit r+1=4*r+6 := by unfold limit; omega

theorem row_eq (r c i : ℕ) : grid r c i=stripe (limit c) (phase (clip (limit r) i)) := rfl

theorem col_eq (r c j : ℕ) : transpose (grid r c) j=stripe (limit r) (inversePhase (clip (limit c) j)) := by
  funext i
  exact inverse_color _ _

theorem thick_rules (r c : ℕ) : Rules (side (r+2)) (side (c+2)) (grid r c) := by
  rw [←dimension r,←dimension c]
  constructor
  · constructor
    · intro i _; rw [row_eq]; exact stripe_minimum _ _
    · intro j _; rw [col_eq]; exact stripe_minimum _ _
  · apply expand_symmetric
    rw [core_size,core_size]
    exact core_turn _ _
  · apply expand_connected
    rw [core_size,core_size]
    exact core_connected _ _

theorem thick_score (r c : ℕ) : clues (side (r+2)) (side (c+2)) (grid r c)=target (r+2) (c+2) := by
  apply attains
  · intro i _
    rw [row_eq,←dimension]
    exact stripe_count (phase_bound _) (c+1)
  · intro j _
    rw [col_eq,←dimension]
    exact stripe_count (inverse_bound _) (r+1)

end FerlandThick
