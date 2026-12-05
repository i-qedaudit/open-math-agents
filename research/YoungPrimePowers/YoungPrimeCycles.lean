import Mathlib

/-! Detecting prime-power cyclotomic relations by translating their coefficients. -/

namespace YoungPrimeCycles

open Polynomial

theorem cyclotomic_zero_iff_translation {K : Type*} [Field K] [CharZero K]
    (p k : ℕ) [hp : Fact p.Prime] {z : K} (hz : IsPrimitiveRoot z (p ^ (k+1)))
    (P : ℚ[X]) :
    aeval z P = 0 ↔ X ^ p ^ (k+1) - 1 ∣ (X ^ p ^ k - 1) * P := by
  have hp0 : 0 < p := hp.out.pos
  have hn : 0 < p ^ (k+1) := pow_pos hp0 _
  have hnon : (X ^ p ^ k - 1 : ℚ[X]) ≠ 0 := by
    simpa only [C_1] using (X_pow_sub_C_ne_zero (pow_pos hp0 k) (1 : ℚ))
  rw [← minpoly.dvd_iff, ← cyclotomic_eq_minpoly_rat hz hn,
    ← cyclotomic_prime_pow_mul_X_pow_sub_one ℚ p k, mul_comm (X ^ p ^ k - 1) P,
    mul_dvd_mul_iff_right hnon]

theorem prime_zero_augmentation {R : Type*} [Ring R] [NoZeroSMulDivisors ℕ R]
    {p : ℕ} (hp : p.Prime) (c : R) (h : p • c = 0) : c = 0 := by
  exact (smul_eq_zero.mp h).resolve_left hp.ne_zero

end YoungPrimeCycles
