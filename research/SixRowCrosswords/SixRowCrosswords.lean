import SixUpper
import SixConstruction
import SixExceptions

/-! Ferland's rectangular Question 4 for all six-row and six-column grids. -/
namespace SixRowCrosswords
open FerlandBounds SixUpper SixExceptions RectGrid
open WeakGrid (transpose)

theorem attained {n : ℕ} (hn : 3 ≤ n) : answer n ∈ scores 6 n := by
  by_cases a : n=3 ∨ n=4
  · rcases a with rfl|rfl
    · exact width_3
    · exact width_4
  by_cases b : n=8 ∨ n=12
  · rcases b with rfl|rfl
    · exact width_8
    · exact width_12
  by_cases c : n=7 ∨ n=16 ∨ n=20
  · rcases c with rfl|rfl|rfl
    · exact width_7
    · exact width_16
    · exact width_20
  simpa [answer,bonus,a,b,c] using SixConstruction.baseline (n:=n) (by omega)

/-- Maximum number of Across and Down clues under minimum length, half-turn and white connectivity. -/
theorem exact_six_rows {n : ℕ} (hn : 3 ≤ n) : IsGreatest (scores 6 n) (answer n) := by
  refine ⟨attained hn,?_⟩
  rintro v ⟨g,ok,rfl⟩
  exact SixUpper.upper hn ok

theorem transpose_scores (h w : ℕ) : scores h w=scores w h := by
  have sub (i j : ℕ) : scores i j ⊆ scores j i := by
    rintro v ⟨g,ok,rfl⟩
    exact ⟨transpose g,rules_transpose ok,Nat.add_comm _ _⟩
  exact Set.Subset.antisymm (sub h w) (sub w h)

theorem exact_six_columns {n : ℕ} (hn : 3 ≤ n) : IsGreatest (scores n 6) (answer n) := by
  rw [transpose_scores n 6]
  exact exact_six_rows hn

theorem from_twenty_one {n : ℕ} (hn : 21 ≤ n) : IsGreatest (scores 6 n) (n+6*((n-1)/4)) := by
  have b : bonus n=0 := by unfold bonus; split_ifs <;> omega
  simpa [answer,b] using exact_six_rows (n:=n) (by omega)

theorem six_by_twenty : IsGreatest (scores 6 20) 46 := exact_six_rows (by decide)
theorem six_by_twenty_one : IsGreatest (scores 6 21) 51 := exact_six_rows (by decide)
theorem six_by_fifty : IsGreatest (scores 6 50) 122 := exact_six_rows (by decide)

end SixRowCrosswords
