import Mathlib

/-! Torsion lifts of affine subtori and Galois conjugacy of polynomial zeros. -/

namespace YoungTorsionLifts

theorem preimage_divisible_coset {A : Type*} [AddCommGroup A]
    (H : AddSubgroup A) (q : ℕ) (surj : ∀ y ∈ H, ∃ v ∈ H, q • v = y)
    (x a : A) :
    q • x - q • a ∈ H ↔ ∃ v ∈ H, ∃ t : A, q • t = 0 ∧ x = a + v + t := by
  constructor
  · intro hx
    obtain ⟨v, hv, heq⟩ := surj _ hx
    refine ⟨v, hv, x - a - v, ?_, by abel⟩
    rw [nsmul_sub, nsmul_sub, heq, sub_self]
  · rintro ⟨v, hv, t, ht, rfl⟩
    simpa only [nsmul_add, ht, add_zero, add_sub_cancel_left] using H.nsmul_mem hv q

open Polynomial

theorem primitive_conjugate_zero {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    {n : ℕ} (hn : 0 < n) {z : K} {w : L}
    (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n) (f : ℚ[X]) :
    aeval z f = 0 ↔ aeval w f = 0 := by
  rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, ← cyclotomic_eq_minpoly_rat hz hn,
    ← cyclotomic_eq_minpoly_rat hw hn]

theorem doubled_root_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) (hodd : Odd n) {z : K} (hz : IsPrimitiveRoot z n)
    (f : ℚ[X]) (hzero : aeval z f = 0) : aeval (z ^ 2) f = 0 := by
  exact (primitive_conjugate_zero hn hz (hz.pow_of_coprime 2 (Nat.coprime_two_left.mpr hodd)) f).mp hzero

end YoungTorsionLifts
