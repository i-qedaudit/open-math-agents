import XorFirst

/-! The record gap series of A340495 satisfies its proposed rational identity. -/
namespace XorRecordSeries
open XorFirst PowerSeries

def recordCoefficient : ℕ → ℚ
  | 0 => 0
  | r + 1 => gap r

def records : PowerSeries ℚ := PowerSeries.mk recordCoefficient

theorem coefficient_law (r : ℕ) :
    9 * recordCoefficient (r + 2) + 15 * r = 5 * (4:ℚ) ^ (r + 1) + 7 := by
  change 9 * (gap (r + 1):ℚ) + 15 * r = _
  exact_mod_cast gap_scaled r

theorem recurrence (r : ℕ) : recordCoefficient (r + 5) - 6 * recordCoefficient (r + 4) +
    9 * recordCoefficient (r + 3) - 4 * recordCoefficient (r + 2) = 0 := by
  have a := coefficient_law r
  have b := coefficient_law (r + 1)
  have c := coefficient_law (r + 2)
  have d := coefficient_law (r + 3)
  push_cast at b c d
  simp only [pow_succ] at a b c d
  linarith only [a, b, c, d]

theorem initial : recordCoefficient 0 = 0 ∧ recordCoefficient 1 = 2 ∧
    recordCoefficient 2 = 3 ∧ recordCoefficient 3 = 8 ∧ recordCoefficient 4 = 33 := by
  have q := coefficient_law 0
  have t := coefficient_law 1
  have f := coefficient_law 2
  norm_num at q t f
  exact ⟨rfl, by simp [recordCoefficient, gap_zero], by linarith, by linarith, by linarith⟩

theorem record_series : records * ((1 - X) ^ 2 * (1 - 4 * X)) = X * (2 * X - 1) * (2 * X ^ 2 + 5 * X - 2) := by
  let z : PowerSeries ℚ := X
  have identity : records - 6 • (records * z ^ 1) + 9 • (records * z ^ 2) - 4 • (records * z ^ 3) =
      4 • z ^ 4 + 8 • z ^ 3 - 9 • z ^ 2 + 2 • z ^ 1 := by
    apply PowerSeries.ext
    intro n
    simp only [z, map_sub, map_add, map_nsmul]
    simp only [coeff_mul_X_pow', coeff_X_pow, records, coeff_mk, nsmul_eq_mul]
    obtain ⟨a, b, c, d, e⟩ := initial
    by_cases small : n < 5
    · interval_cases n <;> norm_num [a, b, c, d, e]
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + 5 := ⟨n - 5, by omega⟩
      simp only [if_pos (by omega : 1 ≤ r + 5), if_pos (by omega : 2 ≤ r + 5), if_pos (by omega : 3 ≤ r + 5),
        if_neg (by omega : r + 5 ≠ 4), if_neg (by omega : r + 5 ≠ 3), if_neg (by omega : r + 5 ≠ 2),
        if_neg (by omega : r + 5 ≠ 1), show r + 5 - 1 = r + 4 by omega, show r + 5 - 2 = r + 3 by omega,
        show r + 5 - 3 = r + 2 by omega, mul_zero, add_zero, sub_zero]
      exact recurrence r
  change records * ((1 - z) ^ 2 * (1 - 4 * z)) = z * (2 * z - 1) * (2 * z ^ 2 + 5 * z - 2)
  calc _ = records - 6 • (records * z ^ 1) + 9 • (records * z ^ 2) - 4 • (records * z ^ 3) := by simp only [nsmul_eq_mul]; push_cast; ring
       _ = _ := identity
       _ = _ := by simp only [nsmul_eq_mul]; push_cast; ring

end XorRecordSeries
