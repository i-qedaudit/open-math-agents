import EdgeStencil

/-! Exponentially weighted centered Taylor estimates for all derivative orders. -/
namespace EdgeTaylor
open EdgeForms EdgeStencil Real Set Finset
noncomputable section

def jump (f : Form) (t : ℝ) (n : ℕ) (z : ℝ) :=
  exp (-z/2)*(val (iterate shifted n f) (t+z)-(-1/2:ℝ)^n*val f t)
def bulk (f : Form) (t : ℝ) (n : ℕ) (z : ℝ) :=
  exp z*val f t-exp (-t)*jump f t n z

theorem jump_step (f : Form) (t : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (jump f t n) (jump f t (n+1) z) z := by
  let g := iterate shifted n f
  have der := (derivative g (t+z)).comp z ((hasDerivAt_id z).const_add t)
  have ex := ((hasDerivAt_id z).neg.div_const 2).exp
  apply (ex.mul (der.sub_const ((-1/2:ℝ)^n*val f t))).congr_deriv
  simp only [jump,iterate,shifted,EdgeForms.val,g,pow_succ,Function.comp_apply,id_eq,Pi.neg_apply]
  norm_num
  ring

theorem bulk_step (f : Form) (t : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (bulk f t n) (bulk f t (n+1) z) z := by
  exact ((hasDerivAt_exp z).mul_const (val f t)).sub ((jump_step f t n z).const_mul (exp (-t)))

theorem jump_bound (f : Form) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t z : ℝ, |z| ≤ 1 →
    |jump f t n z| ≤ A*exp (-t) := by
  obtain ⟨B,b,v⟩ := rapid (iterate shifted n f) 1
  obtain ⟨C,c,u⟩ := rapid f 1
  let E := exp 1
  have ep : 0 < E := exp_pos _
  refine ⟨E*(B*E+C),by positivity,fun t z hz => ?_⟩
  have zs := abs_le.mp hz
  have ex : exp (-z/2) ≤ E := exp_le_exp.mpr (by linarith [zs.1])
  have near : |val (iterate shifted n f) (t+z)| ≤ (B*E)*exp (-t) := by
    have a := v (t+z)
    simp only [Nat.cast_one,neg_one_mul] at a
    apply a.trans
    rw [mul_assoc,show E*exp (-t)=exp (1+ -t) by rw [← exp_add]]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [zs.1])) b
  have base : |(-1/2:ℝ)^n*val f t| ≤ C*exp (-t) := by
    rw [abs_mul,abs_pow]
    have scalar : |(-1/2:ℝ)|^n ≤ 1 := pow_le_one₀ (abs_nonneg _) (by norm_num)
    have h := mul_le_mul_of_nonneg_right scalar (abs_nonneg (val f t))
    simpa using h.trans (by simpa using u t)
  rw [jump,abs_mul,abs_of_pos (exp_pos _)]
  have s := (abs_sub _ _).trans (add_le_add near base)
  exact (mul_le_mul ex s (abs_nonneg _) ep.le).trans_eq (by ring)

theorem bulk_bound (f : Form) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t z : ℝ, 0 ≤ t → |z| ≤ 1 →
    |bulk f t n z| ≤ A*exp (-t) := by
  obtain ⟨B,b,v⟩ := rapid f 1
  obtain ⟨C,c,u⟩ := jump_bound f n
  refine ⟨exp 1*B+C,by positivity,fun t z ht hz => ?_⟩
  have left : |exp z*val f t| ≤ exp 1*(B*exp (-t)) := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    apply mul_le_mul (exp_le_exp.mpr (abs_le.mp hz).2) _ (abs_nonneg _) (exp_pos _).le
    simpa using v t
  have right : |exp (-t)*jump f t n z| ≤ C*exp (-t) := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul (exp_le_one_iff.mpr (by linarith)) (u t z hz) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (abs_sub _ _).trans ((add_le_add left right).trans_eq (by ring))

def polynomial (a : ℕ → ℝ) (n : ℕ) (z : ℝ) := ∑ k∈range (n+1),a k*z^k

private theorem chain_regular (g : ℕ → ℝ → ℝ) (d : ∀ n z, HasDerivAt (g n) (g (n+1) z) z) (n k : ℕ) :
    ContDiff ℝ n (g k) := by
  induction n generalizing k with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (d k t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_deriv.mpr ⟨fun t => (d k t).differentiableAt,by simp,?_⟩
    rw [funext (fun t => (d k t).deriv)]
    exact ih (k+1)

theorem taylor (g : ℕ → ℝ → ℝ) (d : ∀ n z, HasDerivAt (g n) (g (n+1) z) z)
    (n : ℕ) {z M : ℝ} (nz : z ≠ 0) (cap : |z| ≤ 1) (bound : ∀ w : ℝ, |w| ≤ 1 → |g (n+1) w| ≤ M) :
    |g 0 z-polynomial (fun k => g k 0/(k.factorial:ℝ)) n z| ≤ M*|z|^(n+1) := by
  have it (i : ℕ) : iteratedDeriv i (g 0)=g i := by
    induction i with
    | zero => exact iteratedDeriv_zero
    | succ i ih => rw [iteratedDeriv_succ,ih]; exact funext (fun t => (d i t).deriv)
  obtain ⟨w,hw,eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=n) (f:=g 0) nz.symm (chain_regular g d (n+1) 0).contDiffOn
  have full (k : ℕ) : iteratedDerivWithin k (g 0) (uIcc 0 z) 0=g k 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc nz.symm) ((chain_regular g d k 0).contDiffAt) left_mem_uIcc,it]
  have poly : taylorWithinEval (g 0) n (uIcc 0 z) 0 z=polynomial (fun k => g k 0/(k.factorial:ℝ)) n z := by
    rw [taylor_within_apply,polynomial]
    apply sum_congr rfl
    intro k _
    simp only [smul_eq_mul,full,sub_zero]
    ring
  have wc : |w| ≤ 1 := by
    have h : w∈uIcc 0 z := ⟨hw.1.le,hw.2.le⟩
    rcases mem_uIcc.mp h with p | p <;> rw [abs_le] <;> constructor <;> linarith [p.1,p.2,(abs_le.mp cap).1,(abs_le.mp cap).2]
  rw [← poly,eq,it,sub_zero,abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ ((n+1).factorial:ℝ))]
  have pos : 0 < ((n+1).factorial:ℝ) := by positivity
  have den : (1:ℝ) ≤ ((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ pos]
  have p := bound w wc
  exact (mul_le_mul_of_nonneg_right p (pow_nonneg (abs_nonneg z) _)).trans
    (le_mul_of_one_le_right (mul_nonneg ((abs_nonneg _).trans p) (by positivity)) den)

end
end EdgeTaylor
