import CrosswordStripes

/-! A crossword attaining the upper bound. Its black cells have slope two modulo five
on the compressed coordinates. -/
namespace CrosswordPattern
open Finset CrosswordLines CrosswordGrid CrosswordStripes

def phase (x : ℕ) : ℕ := (2*x+1)%5

def inversePhase (y : ℕ) : ℕ := (3*y+2)%5

def pattern (i j : ℕ) : Bool := decide (j%5 ≠ phase i)

def grid (k : ℕ) : Board := fun r c => pattern (clip k r) (clip k c)

theorem inverse_iff (i j : ℕ) : j%5 = phase i ↔ i%5 = inversePhase j := by
  unfold phase inversePhase
  omega

theorem row_eq (k r : ℕ) : grid k r = stripe k (phase (clip k r)) := rfl

theorem column_eq (k c : ℕ) : transpose (grid k) c = stripe k (inversePhase (clip k c)) := by
  funext r
  simp only [grid, transpose, stripe, pattern]
  exact Bool.decide_congr (not_congr (inverse_iff (clip k r) (clip k c)))

theorem valid_lengths (k : ℕ) : fourGrid (side k) (grid k) := by
  constructor
  · intro r _; rw [row_eq]; exact stripe_four _ _
  · intro c _; rw [column_eq]; exact stripe_four _ _

theorem half_turn (k : ℕ) : SymmetricBoard (side k) (grid k) := by
  intro r hr c hc
  simp only [grid, pattern, reflected_clip hr, reflected_clip hc, phase]
  have hi : clip k r ≤ limit k := min_le_right ..
  have hj : clip k c ≤ limit k := min_le_right ..
  unfold limit at *
  apply Bool.decide_congr
  omega

def lineValue (k t : ℕ) : ℕ := if t=0 ∨ t=3 then k+2 else k+1

theorem row_count (k i : ℕ) :
    count (side k) (grid k i) = lineValue k (clip k i%5) := by
  rw [row_eq, stripe_count k (phase (clip k i)) (Nat.mod_lt _ (by decide : 0<5))]
  unfold lineValue phase
  split_ifs <;> omega

theorem column_count (k i : ℕ) :
    count (side k) (transpose (grid k) i) = lineValue k (clip k i%5) := by
  rw [column_eq, stripe_count k (inversePhase (clip k i)) (Nat.mod_lt _ (by decide : 0<5))]
  unfold lineValue inversePhase
  split_ifs <;> omega

theorem one_direction (k : ℕ) :
    (∑ i ∈ range (side k), lineValue k (clip k i%5)) = 5*k*k+17*k+18 := by
  rw [clip_sum]
  simp [sum_range_succ, lineValue]
  ring

theorem grid_score (k : ℕ) : clues (side k) (grid k) = 10*k*k+34*k+36 := by
  simp only [clues, rowTotal, row_count, column_count, one_direction]
  ring

end CrosswordPattern
