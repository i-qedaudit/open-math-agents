import EndpointConsistency

/-! Summing the pointwise residual and bounding the energy at the true infinite minimizer. -/
namespace EndpointSampling
open EndpointConsistency EndpointConjugation EndpointDiscrete EndpointParameters EndpointProfile EndpointVariational
open Real Finset Filter
open scoped Topology
noncomputable section

theorem summable_sample {h : ℝ} (hh : 0 < h) : SquareSummable (sample h) := by
  let r := exp (-2*h)
  have r0 : 0 < r := exp_pos _
  have r1 : r < 1 := exp_lt_one_iff.mpr (by linarith)
  apply Summable.of_nonneg_of_le (fun j => sq_nonneg _)
    (fun j => show (sample h j)^2 ≤ (1/normalizer)^2*r^j by
      have e : |sample h j| ≤ (1/normalizer)*exp (-(j*h)) := by simpa [sample] using (EndpointProfile.decay 1 (j*h)).1
      have raised := pow_le_pow_left₀ (abs_nonneg _) e 2
      rw [sq_abs,mul_pow] at raised
      apply raised.trans_eq
      congr 1
      simp only [r,← exp_nat_mul]
      congr 1
      push_cast
      ring)
    ((summable_geometric_of_lt_one r0.le r1).mul_left _)

theorem mesh_mass (h : ℝ) (n : ℕ) :
    h*(∑ j∈range n,exp (-(((j:ℝ)+1)*h))) ≤ 1 := by
  have step (j : ℕ) : h*exp (-(((j:ℝ)+1)*h)) ≤ exp (-(j*h))-exp (-(((j:ℝ)+1)*h)) := by
    have idn : exp h*exp (-(((j:ℝ)+1)*h)) = exp (-(j*h)) := by rw [← exp_add]; congr 1; ring
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp h) (exp_pos (-(((j:ℝ)+1)*h))).le]
  have sumBound (k : ℕ) : h*(∑ j∈range k,exp (-(((j:ℝ)+1)*h))) ≤ 1-exp (-(k*h)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,Nat.cast_succ,mul_add]
      linarith [step k]
  linarith [sumBound n,exp_pos (-(n*h))]

theorem sampling_error {h : ℝ} (hh : 0 < h) (cap : h ≤ 1) :
    |capacity h-energy (weight h) (interior h) (interior h/2) (sample h)| ≤ (4/normalizer)^2*h^4 := by
  let A := 4/normalizer
  have ap : 0 ≤ A := div_nonneg (by norm_num) normalization_pos.le
  have m0 : h ≤ interior h := by
    rw [(coefficients hh 0).2]
    simpa using mul_le_mul_of_nonneg_right (mass_error hh cap).1 hh.le
  have hr (n : ℕ) : (∑ j∈range n,(residual (weight h) (interior h) (sample h) j)^2) ≤ A^2*h^5 := by
    have pt (j : ℕ) : (residual (weight h) (interior h) (sample h) j)^2 ≤ A^2*h^6*exp (-(((j:ℝ)+1)*h)) := by
      have jt : h ≤ ((j:ℝ)+1)*h := by nlinarith [mul_nonneg (Nat.cast_nonneg j) hh.le]
      have e := pow_le_pow_left₀ (abs_nonneg _) (defect hh cap jt) 2
      rw [sq_abs,← residual_eq hh j] at e
      have ev : (envelope (((j:ℝ)+1)*h))^2=exp (-(((j:ℝ)+1)*h)) := by
        rw [envelope,← exp_nat_mul]
        congr 1
        push_cast
        ring
      apply e.trans_eq
      simp only [mul_pow,ev,A]
      ring
    apply (sum_le_sum (fun j _ => pt j)).trans
    rw [← mul_sum]
    have g := mul_le_mul_of_nonneg_left (mesh_mass h n) (show 0 ≤ A^2*h^5 by positivity)
    calc A^2*h^6*∑ j∈range n,exp (-(((j:ℝ)+1)*h)) = A^2*h^5*(h*∑ j∈range n,exp (-(((j:ℝ)+1)*h))) := by ring
      _ ≤ _ := g.trans_eq (mul_one _)
  obtain ⟨p,b,d⟩ := weight_bounds hh
  obtain ⟨low,hi⟩ := stability (c:=interior h/2) (hh.trans_le m0) (fun i => (p i).le) b d (summable_sample hh)
    (show sample h 0=1 by simpa only [sample,Nat.cast_zero,zero_mul] using at_zero.1) hr
  have div : A^2*h^5/interior h ≤ A^2*h^4 := by
    apply (div_le_iff₀ (hh.trans_le m0)).mpr
    nlinarith [mul_le_mul_of_nonneg_left m0 (show 0 ≤ A^2*h^4 by positivity)]
  change |_ - _| ≤ A^2*h^4
  unfold capacity
  rw [abs_of_nonpos (sub_nonpos.mpr hi)]
  linarith

end
end EndpointSampling
