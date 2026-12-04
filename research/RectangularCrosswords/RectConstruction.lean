import RectStripeCount
import RectGrid

/-! The construction works in both directions for independently sized rectangles. -/
namespace RectConstruction
open Finset RectResidues RectLines RectStripes RectStripeCount RectGrid
open WeakLines (count)
open WeakGrid (Board transpose)

def phase (k i : ℕ) : ℕ := if i%(k+1)=0 then 1 else if i%(k+1)=1 then 0 else i%(k+1)

def grid (k u v : ℕ) : Board := fun i j => decide (clip k v j%(k+1) ≠ phase k (clip k u i))

theorem phase_lt {k : ℕ} (hk : 2 ≤ k) (i : ℕ) : phase k i<k+1 := by
  have lt : i%(k+1)<k+1 := Nat.mod_lt i (Nat.succ_pos k)
  unfold phase
  split_ifs <;> omega

theorem phase_comm (k i j : ℕ) : i%(k+1)=phase k j ↔ j%(k+1)=phase k i := by
  unfold phase
  split_ifs <;> omega

theorem phase_one (k i : ℕ) : phase k i=1 ↔ i%(k+1)=0 := by
  by_cases zero : i%(k+1)=0
  · simp [phase,zero]
  · by_cases one : i%(k+1)=1 <;> simp [phase,zero,one]

theorem transpose_grid (k u v : ℕ) : transpose (grid k u v)=grid k v u := by
  funext i j
  exact Bool.decide_congr (not_congr (phase_comm _ _ _))

theorem row_eq (k u v i : ℕ) : grid k u v i=stripe k v (phase k (clip k u i)) := rfl

theorem grid_legal {k : ℕ} (hk : 2 ≤ k) (u v : ℕ) :
    Legal k (span k (u+1)) (span k (v+1)) (grid k u v) := by
  constructor
  · intro i _
    exact stripe_minimum hk v (phase k (clip k u i))
  · intro j _
    rw [transpose_grid]
    exact stripe_minimum hk u (phase k (clip k v j))

theorem row_count {k : ℕ} (hk : 2 ≤ k) (u v i : ℕ) :
    count (span k (v+1)) (grid k u v i)=(v+1)+(if clip k u i%(k+1)=0 then 1 else 0) := by
  rw [row_eq,stripe_count hk (phase_lt hk _)]
  simp only [phase_one]

theorem row_total {k : ℕ} (hk : 2 ≤ k) (u v : ℕ) :
    rowScore (span k (u+1)) (span k (v+1)) (grid k u v)=span k (u+1)*(v+1)+(u+k) := by
  unfold rowScore
  simp_rw [row_count hk]
  rw [sum_add_distrib,←card_filter,zero_indices hk]
  simp

theorem grid_score {k : ℕ} (hk : 2 ≤ k) (u v : ℕ) :
    clues (span k (u+1)) (span k (v+1)) (grid k u v)=
      span k (u+1)*(v+1)+span k (v+1)*(u+1)+(u+k)+(v+k) := by
  rw [clues,transpose_grid,row_total hk,row_total hk]
  omega

end RectConstruction
