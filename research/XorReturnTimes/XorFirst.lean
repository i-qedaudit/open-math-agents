import XorVisits
import XorPrefixCount

/-! Binary digit weights for first visits and the records in their first differences. -/
namespace XorFirst
open XorFlags XorWalk XorReturns XorCopies XorLengths XorVisits XorDyadic XorPrefixCount Finset

def score (m x : ℕ) := ∑ i ∈ range m, if x.testBit i then shift i else 0
def spent (r : ℕ) := ∑ i ∈ range r, shift i
def gap (r : ℕ) := shift r - spent r

theorem shift_zero : shift 0 = 2 := by decide
theorem shift_scaled (r : ℕ) : 6 * shift (r + 1) = 5 * 4 ^ (r + 1) + 10 := by
  rw [shift, four_pow]
  have h := closed_time r
  omega

theorem first_zero : time 0 0 = 0 := identified (show AtVisit 0 0 0 from ⟨rfl, rfl⟩)

theorem first_digits (m x : ℕ) (hx : x < 2 ^ m) : time x 0 = score m x := by
  induction m generalizing x with
  | zero =>
    have z : x = 0 := by simpa using hx
    subst x
    simp [first_zero, score]
  | succ m ih =>
    rw [score, sum_range_succ]
    by_cases small : x < 2 ^ m
    · simp only [Nat.testBit_eq_false_of_lt small, Bool.false_eq_true, if_false, Nat.add_zero]
      exact ih x small
    · have size : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
      have low : x - 2 ^ m < 2 ^ m := by omega
      have total : 2 ^ m + (x - 2 ^ m) = x := by omega
      have high := Nat.testBit_two_pow_add_eq (x - 2 ^ m) m
      rw [total, Nat.testBit_eq_false_of_lt low] at high
      have lower (i : ℕ) (hi : i ∈ range m) : x.testBit i = (x - 2 ^ m).testBit i := by
        have h := Nat.testBit_two_pow_add_gt (mem_range.mp hi) (x - 2 ^ m)
        rwa [total] at h
      have add := shift_time m (positive_cap m low)
      rw [total, ih _ low] at add
      rw [add, high]
      simp only [Bool.not_false, if_true, score]
      conv_rhs => rw [Nat.add_comm]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [lower i hi]

theorem block_score (r d a x : ℕ) (hx : x < 2 ^ r) :
    score (r + d) (2 ^ r * a + x) = score r x + ∑ i ∈ range d, if a.testBit i then shift (r + i) else 0 := by
  simp only [score, sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp only [Nat.testBit_two_pow_mul_add a hx i, if_pos (mem_range.mp hi)]
  · apply sum_congr rfl
    intro i _
    simp only [Nat.testBit_two_pow_mul_add a hx (r + i), if_neg (by omega : ¬r + i < r), Nat.add_sub_cancel_left]

theorem score_single (r : ℕ) : score (r + 1) (2 ^ r) = shift r := by
  simp [score, Nat.testBit_two_pow]

theorem score_mask (r : ℕ) : score (r + 1) (2 ^ r - 1) = spent r := by
  rw [score, sum_range_succ]
  simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq, lt_irrefl, if_false, Nat.add_zero]
  apply sum_congr rfl
  intro i hi
  rw [if_pos (mem_range.mp hi)]

theorem spent_succ (r : ℕ) : spent (r + 1) = spent r + shift r := sum_range_succ _ _

theorem carry (r a : ℕ) : time (2 ^ (r + 1) * a + 2 ^ r) 0 + spent r =
    time (2 ^ (r + 1) * a + (2 ^ r - 1)) 0 + shift r := by
  let d := a + 1
  have ad : a < 2 ^ d := by have b : a < 2 ^ a := Nat.lt_two_pow_self; dsimp [d]; rw [pow_succ]; omega
  have size : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
  have p := Nat.two_pow_pos r
  have l : 2 ^ r < 2 ^ (r + 1) := by omega
  have l' : 2 ^ r - 1 < 2 ^ (r + 1) := by omega
  have room (y : ℕ) (hy : y < 2 ^ (r + 1)) : 2 ^ (r + 1) * a + y < 2 ^ ((r + 1) + d) := by
    rw [pow_add 2 (r + 1) d]
    calc 2 ^ (r + 1) * a + y < 2 ^ (r + 1) * (a + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
         _ ≤ _ := Nat.mul_le_mul_left _ ad
  rw [first_digits _ _ (room _ l), first_digits _ _ (room _ l'), block_score _ _ _ _ l,
    block_score _ _ _ _ l', score_single, score_mask]
  omega

theorem grows (r : ℕ) : 2 * shift r < shift (r + 1) := by
  cases r with
  | zero => decide
  | succ r =>
    have a := shift_scaled r
    have b := shift_scaled (r + 1)
    rw [pow_succ 4 (r + 1)] at b
    have p : 0 < (4:ℕ) ^ r := by positivity
    have h : 4 ≤ (4:ℕ) ^ (r + 1) := by rw [pow_succ]; omega
    omega

theorem spent_le (r : ℕ) : spent r ≤ shift r := by
  induction r with
  | zero => simp [spent]
  | succ r ih =>
    rw [spent_succ]
    have h := grows r
    omega

theorem differences (r a : ℕ) : time (2 ^ (r + 1) * a + 2 ^ r) 0 =
    time (2 ^ (r + 1) * a + (2 ^ r - 1)) 0 + gap r := by
  have h := carry r a
  have b := spent_le r
  unfold gap
  omega

theorem increasing_gaps : StrictMono gap := by
  apply strictMono_nat_of_lt_succ
  intro r
  have a := grows r
  have b := spent_le r
  simp only [gap, spent_succ]
  omega

theorem spent_scaled (r : ℕ) : 18 * spent (r + 1) = 5 * 4 ^ (r + 1) + 30 * r + 16 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [spent_succ (r + 1), pow_succ 4 (r + 1)]
    have a := shift_scaled r
    omega

theorem gap_zero : gap 0 = 2 := by decide

theorem gap_scaled (r : ℕ) : 9 * gap (r + 1) + 15 * r = 5 * 4 ^ (r + 1) + 7 := by
  have a := spent_scaled r
  have b := shift_scaled r
  have h := spent_le (r + 1)
  unfold gap
  omega

end XorFirst
