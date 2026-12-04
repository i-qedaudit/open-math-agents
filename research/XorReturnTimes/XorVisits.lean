import XorCopies
import XorLengths

/-! Every occurrence exists; the delay after a first visit has an explicit power-of-two period. -/
namespace XorVisits
open XorFlags XorWalk XorReturns XorCopies XorLengths XorDyadic Finset

theorem positive_cap (m : ℕ) {x : ℕ} (hx : x < 2 ^ m) : 0 < cap (2 ^ m) x := by
  apply lt_cap.mpr
  exact ⟨Nat.two_pow_pos _, by simpa [flag_full] using hx⟩

theorem occurs (x r : ℕ) : ∃ t, AtVisit x r t := by
  let m := max x r
  have mx : x ≤ m := le_max_left _ _
  have mr : r ≤ m := le_max_right _ _
  have big : m < 2 ^ m := Nat.lt_two_pow_self
  have a : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  have floor := capacity_floor m (by omega : x < 2 ^ (m + 2))
  obtain ⟨t, _, h⟩ := visit_exists (n := stamp (2 ^ (m + 2))) (x := x) (r := r)
    (by rw [(terminal _).2]; omega)
  exact ⟨t, h⟩

/-- The unique zero-based time of occurrence number r+1 of x. -/
noncomputable def time (x r : ℕ) := Classical.choose (occurs x r)

theorem at_time (x r : ℕ) : AtVisit x r (time x r) := Classical.choose_spec (occurs x r)

theorem identified {x r t : ℕ} (h : AtVisit x r t) : time x r = t :=
  visit_unique (at_time _ _) h

theorem before_return {k x r : ℕ} (h : r < cap k x) : time x r < stamp k := by
  rw [← (terminal k).2 x] at h
  obtain ⟨t, lt, v⟩ := visit_exists h
  rwa [identified v]

theorem shift_time (m : ℕ) {x r : ℕ} (h : r < cap (2 ^ m) x) :
    time (2 ^ m + x) r = shift m + time x r :=
  identified (translated_visit m (before_return h).le (at_time _ _))

noncomputable def delay (r x : ℕ) := time x r - time x 0

theorem shift_delay (m : ℕ) {x r : ℕ} (h : r < cap (2 ^ m) x) :
    delay r (2 ^ m + x) = delay r x := by
  simp only [delay, shift_time m h, shift_time m (Nat.zero_lt_of_lt h), Nat.add_sub_add_left]

/-- Removing the high bits of x preserves the delay from its first to its later occurrence. -/
theorem delay_mod (m r : ℕ) (hr : r < 3 * 2 ^ m) (x : ℕ) :
    delay r x = delay r (x%2 ^ (m + 2)) := by
  let P := 2 ^ (m + 2)
  have inductionBound (d : ℕ) : ∀ y, y < 2 ^ (m + 2 + d) → delay r y = delay r (y%P) := by
    induction d with
    | zero =>
      intro y hy
      rw [Nat.mod_eq_of_lt (by simpa [P] using hy : y < P)]
    | succ d ih =>
      intro y hy
      let M := 2 ^ (m + 2 + d)
      have size : 2 ^ (m + 2 + (d + 1)) = 2 * M := by dsimp [M]; rw [← Nat.add_assoc, pow_succ]; ring
      by_cases small : y < M
      · exact ih _ small
      have low : y - M < M := by omega
      have sumEq : M + (y - M) = y := by omega
      have shape : M = 2 ^ ((m + d) + 2) := by dsimp [M]; congr 1; omega
      have inc : 2 ^ m ≤ 2 ^ (m + d) := Nat.pow_le_pow_right (by decide) (by omega)
      have h := capacity_floor (m + d) (x := y - M) (shape ▸ low)
      have eq := shift_delay ((m + d) + 2) (x := y - M) (r := r) (by omega)
      rw [← shape, sumEq] at eq
      have mul : M = P * 2 ^ d := by simp only [M, P, pow_add]
      have modEq : y%P = (y - M)%P := by
        calc y%P = (M + (y - M))%P := by rw [sumEq]
             _ = (y - M)%P := by rw [mul, Nat.mul_add_mod_self_left]
      rw [eq, ih _ low, modEq]
  have large : x < 2 ^ (m + 2 + x) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega : x ≤ m + 2 + x))
  exact inductionBound x x large

theorem periodic_delay (m r : ℕ) (hr : r < 3 * 2 ^ m) : Function.Periodic (delay r) (2 ^ (m + 2)) := by
  intro x
  calc delay r (x + 2 ^ (m + 2)) = delay r ((x + 2 ^ (m + 2))%2 ^ (m + 2)) := delay_mod _ _ hr _
       _ = delay r (x%2 ^ (m + 2)) := by rw [Nat.add_mod_right]
       _ = delay r x := (delay_mod _ _ hr _).symm

theorem any_period (r : ℕ) : ∃ m : ℕ, Function.Periodic (delay r) (2 ^ m) := by
  have big : r < 2 ^ r := Nat.lt_two_pow_self
  exact ⟨r + 2, periodic_delay r r (by omega)⟩

end XorVisits
