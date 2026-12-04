import Mathlib

/-! Strict monotonicity of the congruent Jacobi diagonal for the 4321, 4231 involution fraction. -/
namespace PoleJacobiDiagonal

def factor (u : ℝ) (j : ℕ) : ℝ :=
  u^(2*j+2) + u*(2*u^(2*j)-1) + u^(2*j)

noncomputable def first (s : ℝ) : ℝ := s⁻¹*(s⁻¹-1)-1

noncomputable def interior (s : ℝ) (j : ℕ) : ℝ :=
  (1-s^2)^2 * (s⁻¹)^(2*j+2) - (s+s⁻¹)

theorem factor_pos {u : ℝ} (hu : 1 ≤ u) (j : ℕ) : 0 < factor u j := by
  have h := one_le_pow₀ hu (n:=2*j)
  have g := one_le_pow₀ hu (n:=2*j+2)
  have c : 0 ≤ u*(2*u^(2*j)-1) := mul_nonneg (by linarith) (by linarith)
  unfold factor
  linarith

theorem factor_mono {u v : ℝ} (hu : 1 ≤ u) (le : u ≤ v) (j : ℕ) : factor u j ≤ factor v j := by
  have p := pow_le_pow_left₀ (by linarith : 0 ≤ u) le (2*j)
  have p2 := pow_le_pow_left₀ (by linarith : 0 ≤ u) le (2*j+2)
  have h := one_le_pow₀ hu (n:=2*j)
  have mid := mul_le_mul le (by linarith : 2*u^(2*j)-1 ≤ 2*v^(2*j)-1) (by linarith) (by linarith)
  unfold factor
  linarith

theorem offset {s : ℝ} (hs : 0 < s) (j : ℕ) :
    interior s j + 2 = (1-s)^2 * factor s⁻¹ j := by
  unfold interior factor
  rw [pow_add]
  field_simp
  ring

theorem first_scaled {s : ℝ} (hs : 0 < s) : s^2 * first s = 1-s^2-s := by
  unfold first; field_simp; ring

theorem interior_scaled {s : ℝ} (hs : 0 < s) (j : ℕ) :
    s^(2*j+2) * interior s j = (1-s^2)^2 - s^(2*j+1)*(1+s^2) := by
  unfold interior
  rw [inv_pow]
  have nz : s^(2*j+2) ≠ 0 := by positivity
  field_simp [nz]
  ring

theorem first_decreases {s t : ℝ} (hs : 0 < s) (lt : s < t) (ht : t < 1) : first t < first s := by
  have pt := hs.trans lt
  have u := (inv_lt_inv₀ pt hs).mpr lt
  have one : 1 < t⁻¹ := (one_lt_inv₀ pt).mpr ht
  unfold first
  have p := mul_lt_mul_of_pos_right u (by linarith : 0 < t⁻¹-1)
  have q := mul_le_mul_of_nonneg_left (by linarith : t⁻¹-1 ≤ s⁻¹-1) (inv_nonneg.mpr hs.le)
  linarith

theorem interior_decreases {s t : ℝ} (hs : 0 < s) (lt : s < t) (ht : t < 1) (j : ℕ) :
    interior t j < interior s j := by
  have pt := hs.trans lt
  have one := ((one_lt_inv₀ pt).mpr ht).le
  have cmp := factor_mono one ((inv_lt_inv₀ pt hs).mpr lt).le j
  have pos := factor_pos one j
  have l : (1-t)^2 < (1-s)^2 := by nlinarith [mul_pos (sub_pos.mpr lt) (show 0 < 2-s-t by linarith)]
  have h := (mul_lt_mul_of_pos_right l pos).trans_le (mul_le_mul_of_nonneg_left cmp (sq_nonneg (1-s)))
  rw [← offset pt,← offset hs] at h
  linarith

end PoleJacobiDiagonal
