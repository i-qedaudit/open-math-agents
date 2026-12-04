import Mathlib

/-! A centered second difference with an explicit uniform fourth-derivative remainder. -/
namespace EndpointTaylor
open Real Set

private theorem cubic {f : ℝ → ℝ} (smooth : ContDiff ℝ 4 f) {t z M : ℝ} (nz : z ≠ 0)
    (bound : ∀ y∈uIcc t (t+z), |iteratedDeriv 4 f y| ≤ M) :
    |f (t+z)-(f t+z*deriv f t+z^2/2*iteratedDeriv 2 f t+z^3/6*iteratedDeriv 3 f t)| ≤ M*z^4/24 := by
  have ne : t ≠ t+z := by intro he; apply nz; linarith
  obtain ⟨y,hy,eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=3) (f:=f) ne smooth.contDiffOn
  have full (k : ℕ) (hk : k ≤ 4) : iteratedDerivWithin k f (uIcc t (t+z)) t=iteratedDeriv k f t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ne)
      (smooth.of_le (by exact_mod_cast hk)).contDiffAt left_mem_uIcc
  have jet : taylorWithinEval f 3 (uIcc t (t+z)) t (t+z) =
      f t+z*deriv f t+z^2/2*iteratedDeriv 2 f t+z^3/6*iteratedDeriv 3 f t := by
    simp only [taylor_within_apply,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      Nat.factorial,full 0 (by decide),full 1 (by decide),full 2 (by decide),full 3 (by decide),
      smul_eq_mul,iteratedDeriv_zero,iteratedDeriv_one]
    norm_num
    ring
  rw [← jet,eq]
  norm_num [Nat.factorial,abs_div,abs_mul,abs_pow]
  rw [← abs_pow,abs_of_nonneg (show 0 ≤ z^4 by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bound y ⟨hy.1.le,hy.2.le⟩) (by positivity)) (by norm_num)

theorem central {f : ℝ → ℝ} (smooth : ContDiff ℝ 4 f) {t h M : ℝ} (hh : 0 < h)
    (bound : ∀ y∈Icc (t-h) (t+h), |iteratedDeriv 4 f y| ≤ M) :
    |f (t+h)+f (t-h)-2*f t-h^2*iteratedDeriv 2 f t| ≤ M*h^4/12 := by
  have p := cubic smooth hh.ne' (fun y hy => bound y (by rw [uIcc_of_le (by linarith : t≤t+h)] at hy; exact ⟨by linarith [hy.1],hy.2⟩))
  have q := cubic (t:=t) smooth (neg_ne_zero.mpr hh.ne') (fun y hy => bound y (by
    rw [← sub_eq_add_neg,uIcc_of_ge (by linarith : t-h≤t)] at hy
    exact ⟨hy.1,by linarith [hy.2]⟩))
  simp only [← sub_eq_add_neg] at q
  rw [abs_le] at p q ⊢
  constructor <;> linarith [p.1,p.2,q.1,q.2]

end EndpointTaylor
