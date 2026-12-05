import CotangentRows

/-! The finite sine product and the product of chords of the regular projective polygon. -/

noncomputable section
namespace WronskianGrowth
open Finset Real

theorem chord_power (h k : ℕ) (hk : 0 < k) (hh : k < h) :
    ‖1 - Complex.exp (2 * π * Complex.I / h) ^ k‖ = 2 * sin (angle h k) := by
  rw [← Complex.exp_nat_mul, norm_sub_rev]
  have he : (k : ℂ) * (2 * ↑π * Complex.I / h) =
      Complex.I * ((2 * angle h k : ℝ) : ℂ) := by
    simp only [angle, step, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * angle h k / 2 = angle h k by ring, Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) (sin_angle_pos hk hh))]

theorem sine_product (a : ℕ) :
    ∏ j ∈ range a, (2 * sin (angle (a+1) (j+1))) = a+1 := by
  let h := a+1
  have hr := (Complex.isPrimitiveRoot_exp h (by dsimp [h]; omega)).prod_one_sub_pow_eq_order
  have hp := congrArg (fun z : ℂ => ‖z‖) hr
  simp only [norm_prod] at hp
  rw [prod_congr rfl (fun i hi => (chord_power h (i+1) (by omega) (by dsimp [h]; have := mem_range.mp hi; omega)).symm)]
  rw [hp]
  exact_mod_cast (Real.norm_of_nonneg (by positivity : 0 ≤ (a : ℝ)+1))

theorem log_sine_product (a : ℕ) :
    ∑ j ∈ range a, log (2 * sin (angle (a+1) (j+1))) = log ((a : ℝ)+1) := by
  rw [← log_prod, sine_product]
  intro j hj
  have hj' := mem_range.mp hj
  exact (mul_pos (by norm_num) (sin_angle_pos (by omega) (by omega))).ne'

/-- A symmetric function of cyclic distance has constant sum from each vertex. -/
theorem half_chord_sum (h : ℕ) (w : ℕ → ℝ) (symm : ∀ k, k ≤ h → w (h-k) = w k) :
    2 * (∑ j ∈ range h, ∑ i ∈ range j, w (j-i)) = h * ∑ k ∈ Ico 1 h, w k := by
  have row (j : ℕ) : (∑ i ∈ range j, w (j-i)) = ∑ k ∈ range j, w (k+1) := by
    rw [← sum_range_reflect (fun k => w (k+1)) j]
    apply sum_congr rfl
    intro i hi
    congr 1
    have := mem_range.mp hi
    omega
  let v := fun j => ∑ k ∈ range j, w (k+1)
  have hs (j : ℕ) (hj : j < h) : v j + v (h-1-j) = ∑ k ∈ Ico 1 h, w k := by
    have hrev : v (h-1-j) = ∑ k ∈ range (h-1-j), w (j+k+1) := by
      dsimp [v]
      rw [← sum_range_reflect (fun k => w (k+1)) (h-1-j)]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [← symm (j+i+1) (by omega)]
      congr 1
      omega
    rw [hrev]
    change (∑ k ∈ range j, w (k+1)) + (∑ k ∈ range (h-1-j), w ((j+k)+1)) = _
    rw [← sum_range_add, sum_Ico_eq_sum_range, show j+(h-1-j)=h-1 by omega]
    apply sum_congr rfl
    intro i _
    rw [Nat.add_comm]
  simp_rw [row]
  change 2 * (∑ j ∈ range h, v j) = _
  calc
    _ = (∑ j ∈ range h, v j) + ∑ j ∈ range h, v (h-1-j) := by
      rw [sum_range_reflect, two_mul]
    _ = _ := by
      rw [← sum_add_distrib, sum_congr rfl (fun j hj => hs j (mem_range.mp hj))]
      simp

theorem polygon_chord_log (a : ℕ) :
    2 * (∑ j ∈ range (a+1), ∑ i ∈ range j, log (2 * sin (angle (a+1) (j-i)))) =
      ((a : ℝ)+1) * log ((a : ℝ)+1) := by
  let h := a+1
  let w := fun k => log (2*sin (angle h k))
  have hw (k : ℕ) (hk : k ≤ h) : w (h-k) = w k := by
    have he : angle h (h-k) = π-angle h k := by
      rw [← angle_self h (by dsimp [h]; omega)]
      simp [angle, Nat.cast_sub hk, sub_mul]
    simp [w, he, sin_sub]
  rw [half_chord_sum h w hw]
  have hs : ∑ k ∈ Ico 1 h, w k = log ((a : ℝ)+1) := by
    rw [sum_Ico_eq_sum_range]
    simpa [w, h, Nat.add_comm 1] using log_sine_product a
  rw [hs]
  simp [h]

end WronskianGrowth
