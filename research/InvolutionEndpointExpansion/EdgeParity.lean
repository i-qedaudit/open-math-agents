import EdgeTaylor

/-! Uniform expansions of the interior residual and the symmetrized boundary current. -/
namespace EdgeParity
open EdgeForms EdgeStencil EdgeTaylor Real Finset
noncomputable section

private theorem next (a : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    polynomial a (n+1) z=polynomial a n z+a (n+1)*z^(n+1) := sum_range_succ _ _

private theorem negative_even (h : ℝ) (n : ℕ) : (-h)^(2*n)=h^(2*n) := by rw [pow_mul,pow_mul,neg_sq]
private theorem negative_odd (h : ℝ) (n : ℕ) : (-h)^(2*n+1) = -(h^(2*n+1)) := by
  rw [pow_succ,pow_succ,negative_even,mul_neg]

theorem symmetric (a : ℕ → ℝ) (N : ℕ) (h : ℝ) :
    polynomial a (2*N+1) h+polynomial a (2*N+1) (-h)-2*a 0 =
    ∑ k∈range N,2*a (2*k+2)*h^(2*k+2) := by
  induction N with
  | zero => simp [polynomial,sum_range_succ]; ring
  | succ n ih =>
    have ev : (-h)^(2*n+2)=h^(2*n+2) := by simpa only [Nat.mul_add,Nat.mul_one] using negative_even h (n+1)
    have od : (-h)^(2*n+3) = -(h^(2*n+3)) := by
      simpa only [show 2*(n+1)+1=2*n+3 by omega] using negative_odd h (n+1)
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,next,next,next a _ (-h),next a _ (-h),sum_range_succ]
    rw [show 2*n+1+1=2*n+2 by omega,show 2*n+2+1=2*n+3 by omega,ev,od]
    linear_combination ih

theorem antisymmetric (a : ℕ → ℝ) (N : ℕ) (h : ℝ) :
    polynomial a (2*N) (-h)-polynomial a (2*N) h =
    2*h*∑ k∈range N,(-a (2*k+1))*h^(2*k) := by
  induction N with
  | zero => simp [polynomial]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,next,next,next a _ h,next a _ h,sum_range_succ]
    have ev : (-h)^(2*n+1+1)=h^(2*n+1+1) := by
      convert negative_even h (n+1) using 2 <;> omega
    rw [ev,negative_odd,pow_succ h (2*n)]
    linear_combination ih

def stencil (f : Form) (t h : ℝ) := bulk f t 0 h+bulk f t 0 (-h)-2*bulk f t 0 0
def current (f : Form) (h : ℝ) := (jump f 0 0 (-h)-jump f 0 0 h)/(2*h)
def boundary (k : ℕ) (f : Form) := Form.scale (-1/((2*k+1).factorial:ℚ)) (difference (2*k+1) f)

theorem boundary_value (k : ℕ) (f : Form) :
    val (boundary k f) 0 = -(jump f 0 (2*k+1) 0/((2*k+1).factorial:ℝ)) := by
  simp [boundary,EdgeForms.val,difference,val_sub,jump]
  ring

theorem stencil_expansion (f : Form) (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t h : ℝ, 0 ≤ t → 0 < h → h ≤ 1 →
    |stencil f t h-(∑ k∈range (N+1),h^(2*k+2)*val (coefficient k f) t)| ≤ A*h^(2*N+4)*exp (-t) := by
  let n := 2*(N+1)+1
  obtain ⟨B,p,b⟩ := bulk_bound f (n+1)
  refine ⟨2*B,by positivity,fun t h ht hh cap => ?_⟩
  let a (j : ℕ) := bulk f t j 0/(j.factorial:ℝ)
  have ep := taylor (bulk f t) (bulk_step f t) n hh.ne' (by simpa [abs_of_pos hh] using cap) (b t · ht ·)
  have em := taylor (bulk f t) (bulk_step f t) n (neg_ne_zero.mpr hh.ne') (by simpa [abs_of_pos hh] using cap) (b t · ht ·)
  have vals (k : ℕ) : 2*a (2*k+2)=val (coefficient k f) t := by
    simp only [a,bulk,jump,neg_zero,zero_div,exp_zero,add_zero,one_mul,coefficient_value]
    ring
  have a0 : a 0=bulk f t 0 0 := by simp [a]
  have ident : stencil f t h-(∑ k∈range (N+1),h^(2*k+2)*val (coefficient k f) t)=
      (bulk f t 0 h-polynomial a n h)+(bulk f t 0 (-h)-polynomial a n (-h)) := by
    have eq := symmetric a (N+1) h
    simp_rw [vals] at eq
    rw [a0] at eq
    simp_rw [mul_comm (h^_) (val _ _)]
    unfold stencil
    dsimp only [n]
    linarith only [eq]
  rw [ident]
  apply (abs_add_le _ _).trans
  have ord : n+1=2*N+4 := by dsimp [n]; omega
  rw [abs_of_pos hh,ord] at ep
  rw [abs_neg,abs_of_pos hh,ord] at em
  exact (add_le_add ep em).trans_eq (by ring)

theorem current_expansion (f : Form) (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    |current f h-(∑ k∈range (N+1),h^(2*k)*val (boundary k f) 0)| ≤ A*h^(2*N+2) := by
  let n := 2*(N+1)
  obtain ⟨B,p,b⟩ := jump_bound f (n+1)
  have bound (z : ℝ) (hz : |z| ≤ 1) : |jump f 0 (n+1) z| ≤ B := by simpa using b 0 z hz
  refine ⟨B,p,fun h hh cap => ?_⟩
  let a (j : ℕ) := jump f 0 j 0/(j.factorial:ℝ)
  have ep := taylor (jump f 0) (jump_step f 0) n hh.ne' (by simpa [abs_of_pos hh] using cap) bound
  have em := taylor (jump f 0) (jump_step f 0) n (neg_ne_zero.mpr hh.ne') (by simpa [abs_of_pos hh] using cap) bound
  have idn : current f h-(∑ k∈range (N+1),h^(2*k)*val (boundary k f) 0)=
      ((jump f 0 0 (-h)-polynomial a n (-h))-(jump f 0 0 h-polynomial a n h))/(2*h) := by
    have eq := antisymmetric a (N+1) h
    have v (k : ℕ) : -a (2*k+1)=val (boundary k f) 0 := (boundary_value _ _).symm
    simp_rw [v,mul_comm (val _ _) (h^_)] at eq
    unfold current
    field_simp
    dsimp only [n]
    linear_combination eq
  rw [idn,abs_div,abs_of_pos (by positivity : 0 < 2*h),div_le_iff₀ (by positivity)]
  apply (abs_sub _ _).trans
  have ord : n+1=2*N+2+1 := by dsimp [n]; omega
  rw [abs_of_pos hh,ord,pow_succ] at ep
  rw [abs_neg,abs_of_pos hh,ord,pow_succ] at em
  exact (add_le_add em ep).trans_eq (by ring)

end
end EdgeParity
