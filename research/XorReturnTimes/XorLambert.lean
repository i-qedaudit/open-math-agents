import XorFirst

/-! The first-position series A340494 as a locally finite sum of rational Lambert terms. -/
namespace XorLambert
open XorVisits XorFirst Finset PowerSeries

def jump (t : ℕ) : ℚ := (gap (t + 1):ℚ) - gap t
def correction (n : ℕ) : ℚ := ∑ t ∈ range n, if 2 ^ (t + 1) ∣ n then jump t else 0

theorem dyadic_divisors (t r a : ℕ) : 2 ^ t ∣ 2 ^ r * (2 * a + 1) ↔ t ≤ r := by
  constructor
  · intro dv
    by_contra! lt
    have more := (pow_dvd_pow 2 lt).trans dv
    rw [pow_succ] at more
    have even := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos r)).mp more
    omega
  · intro le
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 le) _

theorem telescope (r : ℕ) : 2 + ∑ t ∈ range r, jump t = (gap r:ℚ) := by
  induction r with
  | zero => simp [gap_zero]
  | succ r ih =>
    rw [sum_range_succ, ← add_assoc, ih, jump]
    ring

theorem corrected_gap (r a : ℕ) : 2 + correction (2 ^ r * (2 * a + 1)) = (gap r:ℚ) := by
  let n := 2 ^ r * (2 * a + 1)
  have l : r ≤ n := calc
    r ≤ 2 ^ r := Nat.lt_two_pow_self.le
    _ = 2 ^ r * 1 := by simp
    _ ≤ n := Nat.mul_le_mul_left _ (by omega)
  have eq : (range n).filter (fun t => t < r) = range r := by ext i; simp only [mem_filter, mem_range]; omega
  unfold correction
  simp_rw [dyadic_divisors]
  change 2 + ∑ t ∈ range n, (if t < r then jump t else 0) = _
  rw [← sum_filter, eq, telescope]

theorem position_step (n : ℕ) : (time (n + 1) 0:ℚ) - (time n 0:ℚ) = 2 + correction (n + 1) := by
  obtain ⟨r, o, ⟨a, odd⟩, eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero n)
  rw [odd] at eq
  have form : 2 ^ r * (2 * a + 1) = 2 ^ (r + 1) * a + 2 ^ r := by rw [pow_succ]; ring
  have p := Nat.two_pow_pos r
  have prev : n = 2 ^ (r + 1) * a + (2 ^ r - 1) := by omega
  have visit := differences r a
  rw [← form, ← eq, ← prev] at visit
  have cast : (time (n + 1) 0:ℚ) = (time n 0:ℚ) + gap r := by exact_mod_cast visit
  rw [cast, show n + 1 = 2 ^ r * (2 * a + 1) from eq, corrected_gap]
  ring

/-- Generating series of the positive multiples of m. -/
def multiples (m : ℕ) : PowerSeries ℚ := PowerSeries.mk (fun n => if 0 < n ∧ m ∣ n then 1 else 0)
def lambert : PowerSeries ℚ := PowerSeries.mk correction
noncomputable def positions : PowerSeries ℚ := PowerSeries.mk (fun n => (time n 0:ℚ) + 1)

theorem multiple_term {m : ℕ} (pos : 0 < m) : multiples m * (1 - X ^ m) = X ^ m := by
  rw [mul_sub, mul_one]
  apply PowerSeries.ext
  intro n
  simp only [map_sub, coeff_mul_X_pow', coeff_X_pow, multiples, coeff_mk]
  rcases lt_trichotomy n m with less|rfl|more
  · have no : ¬(0 < n ∧ m ∣ n) := fun h => (Nat.not_le_of_gt less) (Nat.le_of_dvd h.1 h.2)
    simp [no, less.not_ge, less.ne]
  · simp [pos]
  · have p : 0 < n - m := by omega
    have eq := Nat.dvd_sub_iff_left more.le (dvd_refl m)
    simp [more.le, p, eq, lt_trans pos more, Ne.symm more.ne]

theorem locally_finite (n t : ℕ) (le : n ≤ t) : coeff n (multiples (2 ^ (t + 1))) = 0 := by
  have b : t + 1 < 2 ^ (t + 1) := Nat.lt_two_pow_self
  have no : ¬(0 < n ∧ 2 ^ (t + 1) ∣ n) := fun h => (by omega : ¬2 ^ (t + 1) ≤ n) (Nat.le_of_dvd h.1 h.2)
  simp [multiples, no]

/-- The coefficientwise sum of the Lambert terms. Later indices vanish by locally_finite. -/
theorem lambert_coefficient (n : ℕ) :
    coeff n lambert = ∑ t ∈ range n, jump t * coeff n (multiples (2 ^ (t + 1))) := by
  cases n with
  | zero => simp [lambert, correction]
  | succ n =>
    simp only [lambert, coeff_mk, correction, multiples, Nat.zero_lt_succ, true_and]
    apply sum_congr rfl
    intro i _
    split <;> simp_all

theorem first_lambert : positions * (1 - X) = 1 + 2 • multiples 1 + lambert := by
  rw [mul_sub, mul_one]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [positions, first_zero, multiples, lambert, correction]
  | succ n =>
    simp only [map_sub, map_add, map_nsmul]
    simp only [coeff_succ_mul_X, coeff_one, Nat.succ_ne_zero, if_false, positions, lambert, multiples,
      coeff_mk, Nat.zero_lt_succ, one_dvd, and_self, if_true, nsmul_eq_mul]
    change (time (n + 1) 0:ℚ) + 1 - ((time n 0:ℚ) + 1) = 0 + (2:ℚ) * 1 + correction (n + 1)
    linarith only [position_step n]

theorem first_series : positions * (1 - X) ^ 2 = (1 - X) + 2 * X + lambert * (1 - X) := by
  have u := multiple_term (m := 1) (by decide)
  rw [pow_one] at u
  calc positions * (1 - X) ^ 2 = positions * (1 - X) * (1 - X) := by ring
       _ = (1 + 2 • multiples 1 + lambert) * (1 - X) := by rw [first_lambert]
       _ = (1 - X) + 2 * (multiples 1 * (1 - X)) + lambert * (1 - X) := by simp only [nsmul_eq_mul]; push_cast; ring
       _ = _ := by rw [u]

end XorLambert
