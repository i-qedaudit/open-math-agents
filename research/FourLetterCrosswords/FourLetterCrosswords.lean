import CrosswordConnected
import CrosswordEquality

/-! The exact extremum, including the full multiple-of-five conjecture of Isham and Schnitzer. -/
namespace FourLetterCrosswords
open CrosswordGrid CrosswordStripes CrosswordPattern CrosswordConnected CrosswordUpper

def attainable (n : ℕ) : Set ℕ := {v | ∃ g : Board, Admissible n g ∧ clues n g = v}

theorem maximum (m : ℕ) (hm : 2 ≤ m) :
    IsGreatest (attainable (5*m)) (10*m*m-6*m+8) := by
  let k := m-2
  have base : m = k+2 := by dsimp [k]; omega
  have dims : side k = 5*m := by unfold side; omega
  have positive : 6*m ≤ 10*m*m := by nlinarith only [hm, Nat.mul_le_mul_right m (show 6 ≤ 10*m by omega)]
  constructor
  · refine ⟨grid k, dims ▸ admissible k, ?_⟩
    rw [← dims, grid_score]
    have algebra : 10*k*k+34*k+36 + 6*m = 10*m*m + 8 := by rw [base]; ring
    omega
  · rintro v ⟨g, valid, rfl⟩
    have bound := upper hm valid.1
    omega

theorem relaxed_maximum (m : ℕ) (hm : 2 ≤ m) :
    IsGreatest {v : ℕ | ∃ g : Board, fourGrid (5*m) g ∧ clues (5*m) g = v}
      (10*m*m-6*m+8) := by
  obtain ⟨g, admissible, value⟩ := (maximum m hm).1
  refine ⟨⟨g, admissible.1, value⟩, ?_⟩
  rintro v ⟨board, four, rfl⟩
  have h := upper hm four
  omega

theorem thirty_five : IsGreatest (attainable 35) 456 := by
  simpa using maximum 7 (by decide)

/-- Conjecture 1.4 of arXiv:2611.03364, with the formula in the paper's side-length convention. -/
theorem conjecture {n : ℕ} (large : 30 < n) (multiple : 5 ∣ n) :
    IsGreatest (attainable n) (2 * (n^2-3*n+20) / 5) := by
  obtain ⟨m, rfl⟩ := multiple
  have hm : 2 ≤ m := by omega
  have a : 3*(5*m) ≤ (5*m)^2 := by nlinarith only [hm, Nat.mul_le_mul_right m (show 15 ≤ 25*m by omega)]
  have b : 6*m ≤ 10*m*m := by nlinarith only [hm, Nat.mul_le_mul_right m (show 6 ≤ 10*m by omega)]
  have raw : 2 * ((5*m)^2-3*(5*m)+20) = 5*(10*m*m-6*m+8) := by
    have left := Nat.sub_add_cancel a
    have right := Nat.sub_add_cancel b
    nlinarith only [left, right]
  rw [raw, Nat.mul_div_cancel_left _ (by decide : 0<5)]
  exact maximum m hm

end FourLetterCrosswords
