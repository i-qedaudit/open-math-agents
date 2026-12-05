import Mathlib

/-! Balanced rows on the cotangent grid of the regular projective polygon. -/

noncomputable section

namespace WronskianGrowth
open Finset Real

def step (h : ℕ) : ℝ := π / h

def angle (h i : ℕ) : ℝ := i * step h

def flow (h i j : ℕ) : ℝ :=
  sin (angle h i) * sin (angle h j) / sin (angle h j - angle h i)

def edge (h i : ℕ) : ℝ :=
  sin (angle h i) * sin (angle h (i+1)) / sin (step h)

theorem angle_self (h : ℕ) (hh : 0 < h) : angle h h = π := by
  unfold angle step
  have : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp

theorem angle_succ (h i : ℕ) : angle h (i+1) = angle h i + step h := by
  simp [angle, add_mul]

theorem angle_pos_lt_pi {h i : ℕ} (hi : 0 < i) (hh : i < h) :
    0 < angle h i ∧ angle h i < π := by
  have hs : 0 < step h := div_pos pi_pos (by exact_mod_cast hi.trans hh)
  constructor
  · exact mul_pos (by exact_mod_cast hi) hs
  · rw [← angle_self h (hi.trans hh)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hh) hs

theorem sin_angle_pos {h i : ℕ} (hi : 0 < i) (hh : i < h) : 0 < sin (angle h i) :=
  sin_pos_of_pos_of_lt_pi (angle_pos_lt_pi hi hh).1 (angle_pos_lt_pi hi hh).2

theorem sin_diff_ne {h i j : ℕ} (hi : i < h) (hj : j < h) (hne : j ≠ i) :
    sin (angle h j - angle h i) ≠ 0 := by
  have pos {a b : ℕ} (hab : a < b) (hb : b < h) :
      0 < sin (angle h b - angle h a) := by
    have he : angle h b - angle h a = angle h (b-a) := by
      simp [angle, Nat.cast_sub hab.le, sub_mul]
    rw [he]
    exact sin_angle_pos (by omega) (by omega)
  rcases lt_or_gt_of_ne hne with hji | hij
  · rw [← neg_sub (angle h i), sin_neg]
    exact neg_ne_zero.mpr (pos hji hi).ne'
  · exact (pos hij hj).ne'

theorem cot_plus_pi (x : ℝ) : cot (x+π) = cot x := by
  simp [cot_eq_cos_div_sin, cos_add, sin_add]

theorem cot_pi_minus (x : ℝ) : cot (π-x) = -cot x := by
  simp [cot_eq_cos_div_sin, cos_sub, sin_sub, neg_div]

/-- Translating a full grid sum by any number of grid steps preserves it. -/
theorem periodic_grid_sum (h : ℕ) (hh : 0 < h) (f : ℝ → ℝ)
    (hf : ∀ x, f (x+π) = f x) (i : ℕ) :
    ∑ j ∈ range h, f (angle h j - angle h i) = ∑ j ∈ range h, f (angle h j) := by
  induction i with
  | zero => simp [angle]
  | succ i ih =>
    have ht := sum_range_succ (fun j => f (angle h j - angle h (i+1))) h
    rw [sum_range_succ'] at ht
    simp only [angle_succ, add_sub_add_right_eq_sub] at ht
    have he : f (angle h h - (angle h i + step h)) =
        f (angle h 0 - (angle h i + step h)) := by
      rw [angle_self h hh, show angle h 0 = 0 by simp [angle], zero_sub,
        show π - (angle h i + step h) = -(angle h i + step h) + π by ring, hf]
    rw [he, ih] at ht
    simpa only [angle_succ] using (add_right_cancel ht.symm)

theorem grid_cot_sum (h i : ℕ) (hh : 0 < h) :
    ∑ j ∈ range h, cot (angle h j - angle h i) = 0 := by
  rw [periodic_grid_sum h hh cot cot_plus_pi]
  have href := sum_range_reflect (fun j => cot (angle h j)) (h+1)
  have hs : (∑ j ∈ range (h+1), cot (angle h (h+1-1-j))) =
      -(∑ j ∈ range (h+1), cot (angle h j)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ h := by simpa using mem_range.mp hj
    have ha : angle h (h+1-1-j) = π - angle h j := by
      rw [← angle_self h hh]
      simp [angle, Nat.cast_sub hj', sub_mul]
    rw [ha, cot_pi_minus]
  rw [href, sum_range_succ, angle_self h hh] at hs
  simp [cot_eq_cos_div_sin] at hs
  simpa [cot_eq_cos_div_sin] using (by linarith : (∑ j ∈ range h, cos (angle h j) / sin (angle h j)) = 0)

theorem flow_diag (h i : ℕ) : flow h i i = 0 := by simp [flow]

theorem flow_swap (h i j : ℕ) : flow h j i = -flow h i j := by
  unfold flow
  rw [← neg_sub (angle h j), sin_neg]
  ring

theorem flow_row (h i : ℕ) (hi : i < h) :
    ∑ j ∈ range h, flow h i j = (h-1 : ℕ) * (sin (angle h i) * cos (angle h i)) := by
  let s := sin (angle h i)
  let c := cos (angle h i)
  have term (j : ℕ) (hj : j < h) :
      flow h i j = s^2 * cot (angle h j-angle h i) + (if j=i then 0 else s*c) := by
    by_cases he : j=i
    · subst j
      simp [flow_diag, cot_eq_cos_div_sin]
    · rw [if_neg he]
      have hne := sin_diff_ne hi hj he
      have ha : sin (angle h j) = sin (angle h j-angle h i)*c + cos (angle h j-angle h i)*s := by
        dsimp [s,c]
        rw [← sin_add, sub_add_cancel]
      change s * sin (angle h j) / _ = _
      rw [ha, cot_eq_cos_div_sin]
      field_simp
      ring
  rw [sum_congr rfl (fun j hj => term j (mem_range.mp hj)), sum_add_distrib, ← mul_sum,
    grid_cot_sum h i (by omega), mul_zero, zero_add]
  rw [← sum_erase_add _ _ (mem_range.mpr hi)]
  rw [sum_congr rfl (fun j hj => if_neg (ne_of_mem_erase hj)), sum_const, card_erase_of_mem
    (mem_range.mpr hi), card_range, nsmul_eq_mul]
  simp [s, c]

end WronskianGrowth
