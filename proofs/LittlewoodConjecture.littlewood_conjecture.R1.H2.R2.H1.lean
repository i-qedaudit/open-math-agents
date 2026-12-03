import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R2

/-!
Along a Dirichlet denominator m for α, the two approximation errors at
n=qm have respective upper bounds q‖mα‖ and |p|‖mα‖. Their product
gives the classical rational-affine case with a quantitative rate.
-/

-- uses note #894327
open OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R2

namespace OMA.LittlewoodAffineRate

lemma affine_denominator {α β : ℝ} (q : ℕ) (p r : ℤ)
    (h : (q:ℝ)*β = p*α + r) (m : ℕ) :
    ((q*m:ℕ):ℝ)*distToNearestInt (((q*m:ℕ):ℝ)*α)*distToNearestInt (((q*m:ℕ):ℝ)*β) ≤ (q:ℝ)^2 * |(p:ℝ)| *
      ((m:ℝ)*distToNearestInt (m*α)) * distToNearestInt (m*α) := by
  have ha : distToNearestInt (((q*m:ℕ):ℝ)*α) ≤
      q*distToNearestInt (m*α) := by
    simpa [Nat.cast_mul, mul_assoc, abs_of_nonneg] using nearest_affine (m*α) (q:ℤ) 0
  have he : ((q*m:ℕ):ℝ)*β = p*((m:ℝ)*α) + ((m*r:ℤ):ℝ) := by
    push_cast
    linear_combination (m:ℝ) * h
  have hb : distToNearestInt (((q*m:ℕ):ℝ)*β) ≤
      |(p:ℝ)| * distToNearestInt (m*α) := by
    rw [he]
    exact nearest_affine _ _ _
  calc
    _ ≤ ((q*m:ℕ):ℝ)*(q*distToNearestInt (m*α))*(|(p:ℝ)| * distToNearestInt (m*α)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) hb
        (distToNearestInt_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (distToNearestInt_nonneg _)))
    _ = _ := by push_cast; ring

end OMA.LittlewoodAffineRate

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R2.H1 := by
  intro α β q p r hα hq h N
  obtain ⟨m, hmN, hm, hd⟩ := dirichlet_tail α hα N
  refine ⟨q*m, hmN.trans (Nat.le_mul_of_pos_left m hq), Nat.mul_pos hq hm, ?_⟩
  have hnorm : 0 ≤ (m:ℝ)*distToNearestInt (m*α) := mul_nonneg (Nat.cast_nonneg _) (distToNearestInt_nonneg _)
  calc
    _ ≤ ((q*m:ℕ):ℝ) * ((q:ℝ)^2 * |(p:ℝ)| * ((m:ℝ)*distToNearestInt (m*α)) *
      distToNearestInt (m*α)) := mul_le_mul_of_nonneg_left (OMA.LittlewoodAffineRate.affine_denominator q p r h m) (by positivity)
    _ = (q:ℝ)^3*|(p:ℝ)| * (((m:ℝ)*distToNearestInt (m*α))^2) := by push_cast; ring
    _ ≤ (q:ℝ)^3*|(p:ℝ)| := mul_le_of_le_one_right (by positivity) (by nlinarith [mul_nonneg hnorm (sub_nonneg.mpr hd)])

