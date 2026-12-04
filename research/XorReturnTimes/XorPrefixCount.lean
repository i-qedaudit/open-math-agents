import XorCopies
import XorLengths

/-! Exact low-vertex counts in the first 4^m terms, with the sharp three-quarter bound. -/
namespace XorPrefixCount
open XorFlags XorWalk XorReturns XorDyadic XorCopies XorLengths

theorem frozen (m : ℕ) {x t : ℕ} (hx : x < 2 ^ m) (ht : t ≤ stamp (2 ^ m) + 1) :
    count (shift m + t) x = cap (2 ^ m) x + mark 0 x := by
  induction t with
  | zero => simp only [shift, Nat.add_zero, count_succ, (terminal _).1, (terminal _).2]
  | succ t ih =>
    have small : t ≤ stamp (2 ^ m) := by omega
    have upper := (copy m small).1
    rw [high_xor (inside m small)] at upper
    rw [← Nat.add_assoc, count_succ, ih (by omega), upper]
    simp only [mark, if_neg (by omega : 2 ^ m + value t ≠ x), Nat.add_zero]

theorem four_pow (m : ℕ) : 4 ^ m = (2 ^ m) ^ 2 := by
  calc 4 ^ m = (2 * 2) ^ m := rfl
       _ = (2 ^ m) ^ 2 := by rw [mul_pow, pow_two]

theorem square_profile (h : ℕ) {x : ℕ} (hx : x < 2 ^ (h + 2)) :
    count (4 ^ (h + 2)) x = cap (2 ^ (h + 2)) x + mark 0 x := by
  let M := 2 ^ (h + 2)
  have form : 6 * stamp M = 5 * M ^ 2 + 4 := closed_time (h + 1)
  have p := Nat.two_pow_pos h
  have large : 4 ≤ M := by dsimp [M]; rw [pow_add]; omega
  have sq : 16 ≤ M ^ 2 := by nlinarith only [large]
  have low : shift (h + 2) ≤ 4 ^ (h + 2) := by rw [four_pow]; change stamp M + 1 ≤ M ^ 2; omega
  have hi : 4 ^ (h + 2) - shift (h + 2) ≤ stamp (2 ^ (h + 2)) + 1 := by rw [four_pow]; change M ^ 2 - (stamp M + 1) ≤ stamp M + 1; omega
  have eq := frozen (h + 2) hx hi
  rwa [Nat.add_sub_of_le low] at eq

theorem sharp (h : ℕ) : count (4 ^ (h + 2)) (2 ^ h) = 3 * 2 ^ h := by
  have p := Nat.two_pow_pos h
  have lt : 2 ^ h < 2 ^ (h + 2) := by rw [pow_add]; omega
  rw [square_profile h lt, capacity_attained]
  simp [mark, Nat.ne_of_lt p]

theorem three_quarters (m x : ℕ) (hx : x < 2 ^ m) : 3 * 2 ^ m ≤ 4 * count (4 ^ m) x := by
  rcases m with _|m
  · norm_num at hx
    subst x
    decide
  rcases m with _|h
  · norm_num at hx
    interval_cases x <;> decide
  · rw [square_profile h hx]
    have b := capacity_floor h hx
    have a : 2 ^ (h + 2) = 4 * 2 ^ h := by rw [pow_add]; ring
    change 3 * 2 ^ (h + 2) ≤ 4 * (cap (2 ^ (h + 2)) x + mark 0 x)
    omega

end XorPrefixCount
