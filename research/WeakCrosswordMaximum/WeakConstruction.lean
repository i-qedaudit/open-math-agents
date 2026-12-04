import WeakStripes
import WeakGrid

/-! A symmetric residue permutation on compressed coordinates gives an attaining grid. -/
namespace WeakConstruction
open Finset WeakLines WeakGrid WeakStripes

def phase (i : ℕ) : ℕ := if i%4=0 then 1 else if i%4=1 then 0 else i%4

def grid (k : ℕ) : Board := fun r c => decide (clip k c % 4 ≠ phase (clip k r))

theorem phase_lt (i : ℕ) : phase i < 4 := by unfold phase; split_ifs <;> omega

theorem phase_comm (i j : ℕ) : i%4=phase j ↔ j%4=phase i := by
  unfold phase
  split_ifs <;> omega

theorem transpose_grid (k : ℕ) : transpose (grid k) = grid k := by
  funext r c
  exact Bool.decide_congr (not_congr (phase_comm _ _))

theorem row_eq (k r : ℕ) : grid k r = stripe k (phase (clip k r)) := rfl

theorem grid_legal (k : ℕ) : Legal (side k) (grid k) := by
  have rows : ∀ i < side k, Three (side k) (grid k i) := fun i _ =>
    stripe_three k (phase (clip k i))
  exact ⟨rows,by rwa [transpose_grid]⟩

def lineValue (k t : ℕ) : ℕ := if t=0 then k+2 else k+1

theorem row_count (k i : ℕ) : count (side k) (grid k i) = lineValue k (clip k i%4) := by
  rw [row_eq,stripe_count k _ (phase_lt _)]
  have phase_one (t : ℕ) : phase t = 1 ↔ t%4=0 := by
    by_cases z : t%4=0
    · simp [phase,z]
    · by_cases o : t%4=1 <;> simp [phase,z,o]
  simp only [phase_one,lineValue]

theorem row_total (k : ℕ) : rowTotal (side k) (grid k) = 4*k*k+12*k+10 := by
  unfold rowTotal
  simp_rw [row_count]
  rw [clip_sum]
  simp [sum_range_succ,lineValue]
  ring

theorem grid_score (k : ℕ) : clues (side k) (grid k) = 8*k*k+24*k+20 := by
  rw [clues, transpose_grid, row_total]
  ring

end WeakConstruction
