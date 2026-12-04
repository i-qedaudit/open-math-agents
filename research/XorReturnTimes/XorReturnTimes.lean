import XorThresholds
import XorLabels
import XorMaximum
import XorRecordSeries
import XorLambert

/-! One-based positions in A340488 and the records in consecutive first-position differences. -/
namespace XorReturnTimes
open XorWalk XorReturns XorCopies XorVisits XorFirst XorGrayBits XorThresholds Finset

/-- The contribution of bit b to the one-based position of a first visit. -/
def weight : ℕ → ℕ
  | 0 => 2
  | b + 1 => (5 * 4 ^ (b + 1) + 10) / 6

theorem weight_shift (b : ℕ) : shift b = weight b := by
  cases b with
  | zero => exact shift_zero
  | succ b =>
    have eq := shift_scaled b
    rw [weight, ← eq, Nat.mul_div_right _ (by decide : 0 < 6)]

/-- Position of zero number k+1. The recursive span sum and the Gray formula both compute stamp. -/
theorem zero_position (k : ℕ) : time 0 k + 1 = stamp k + 1 := by
  rw [identified (return_visit k)]

/-- The sum may stop at any m for which x fits in m bits. -/
theorem first_position (x m : ℕ) (hx : x < 2 ^ m) :
    time x 0 + 1 = 1 + ∑ b ∈ range m, if x.testBit b then weight b else 0 := by
  rw [first_digits m x hx, score, Nat.add_comm]
  simp only [weight_shift]

theorem kth_delay_period (k m : ℕ) (pos : 0 < k) (hk : k ≤ 3 * 2 ^ m) :
    Function.Periodic (fun x => (time x (k - 1) + 1) - (time x 0 + 1)) (2 ^ (m + 2)) := by
  intro x
  simp only [Nat.add_sub_add_right]
  exact periodic_delay m (k - 1) (by omega) x

noncomputable def difference (n : ℕ) := time n 0 - time (n - 1) 0

theorem difference_axis (n : ℕ) (pos : 0 < n) : difference n = gap (axis n) := by
  obtain ⟨a, e⟩ := (axis_iff (r := axis n) pos).mp rfl
  let r := axis n
  have eq : n = 2 ^ (r + 1) * a + 2 ^ r := by calc
    n = 2 ^ r * (2 * a + 1) := e
    _ = _ := by rw [pow_succ]; ring
  have p := Nat.two_pow_pos r
  have prev : n - 1 = 2 ^ (r + 1) * a + (2 ^ r - 1) := by omega
  have h := differences r a
  rw [← eq, ← prev] at h
  change time n 0 - time (n - 1) 0 = gap r
  rw [h, Nat.add_sub_cancel_left]

theorem axis_power (r : ℕ) : axis (2 ^ r) = r := by
  simpa using axis_of_odd r 0

theorem first_with_axis (n : ℕ) (pos : 0 < n) : 2 ^ axis n ≤ n := by
  obtain ⟨a, eq⟩ := (axis_iff (r := axis n) pos).mp rfl
  calc 2 ^ axis n = 2 ^ axis n * 1 := by simp
       _ ≤ 2 ^ axis n * (2 * a + 1) := Nat.mul_le_mul_left _ (by omega)
       _ = n := eq.symm

/-- A positive index gives a strict record precisely when it is a power of two. -/
theorem record_iff (n : ℕ) (pos : 0 < n) :
    (∀ j, 0 < j → j < n → difference j < difference n) ↔ n = 2 ^ axis n := by
  constructor
  · intro record
    by_contra ne
    have lt := lt_of_le_of_ne (first_with_axis n pos) (Ne.symm ne)
    have bad := record _ (Nat.two_pow_pos _) lt
    rw [difference_axis _ (Nat.two_pow_pos _), axis_power, difference_axis n pos] at bad
    exact lt_irrefl _ bad
  · intro eq j jp jn
    have h := (first_with_axis j jp).trans_lt (jn.trans_eq eq)
    have lt : axis j < axis n := by
      by_contra! ge
      exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) ge)) h
    rw [difference_axis j jp, difference_axis n pos]
    exact increasing_gaps lt

end XorReturnTimes
