import EndpointProfile

/-! Rational polynomial multiples of the two Laplace profiles. -/
namespace EdgeForms
open EndpointProfile Real
noncomputable section

inductive Form
  | u (k : ℕ) | v (k : ℕ) | add (f g : Form) | scale (q : ℚ) (f : Form)
  deriving Inhabited

def val : Form → ℝ → ℝ
  | .u k,t => exp ((k:ℝ)*t)*profile t
  | .v k,t => exp ((k:ℝ)*t)*velocity t
  | .add f g,t => val f t+val g t
  | .scale q f,t => (q:ℝ)*val f t

def zero : Form := .scale 0 (.u 0)
def sub (f g : Form) : Form := .add f (.scale (-1) g)
def sum : ℕ → (ℕ → Form) → Form
  | 0,_ => zero
  | n+1,f => .add (sum n f) (f n)

theorem val_zero (t : ℝ) : val zero t=0 := by simp [zero,val]
theorem val_sub (f g : Form) (t : ℝ) : val (sub f g) t=val f t-val g t := by simp [sub,val,sub_eq_add_neg]
theorem val_sum (n : ℕ) (f : ℕ → Form) (t : ℝ) : val (sum n f) t=∑ j∈Finset.range n,val (f j) t := by
  induction n with
  | zero => simp [sum,val_zero]
  | succ n ih => rw [sum,val,ih,Finset.sum_range_succ]

def D : Form → Form
  | .u k => .add (.scale k (.u k)) (.v k)
  | .v k => .add (.scale (k+1) (.v k)) (.u (k+1))
  | .add f g => .add (D f) (D g)
  | .scale q f => .scale q (D f)

def shifted (f : Form) : Form := .add (D f) (.scale (-1/2) f)
def iterate (op : Form → Form) : ℕ → Form → Form
  | 0,f => f
  | n+1,f => op (iterate op n f)

theorem derivative (f : Form) (t : ℝ) : HasDerivAt (val f) (val (D f) t) t := by
  have ex (k : ℕ) : HasDerivAt (fun z : ℝ => exp (k*z)) (exp (k*t)*k) t := by
    simpa using ((hasDerivAt_id t).const_mul (k:ℝ)).exp
  induction f with
  | u k =>
    apply ((ex k).mul (EndpointProfile.slope t)).congr_deriv
    simp [D,val]
    ring
  | v k =>
    apply ((ex k).mul (ode t)).congr_deriv
    simp only [D,val,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Nat.cast_succ,add_mul,one_mul,exp_add]
    ring
  | add f g a b => exact a.add b
  | scale q f a => exact a.const_mul _

theorem regular (n : ℕ) (f : Form) : ContDiff ℝ n (val f) := by
  induction n generalizing f with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (derivative f t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_deriv.mpr ⟨fun t => (derivative f t).differentiableAt,by simp,?_⟩
    rw [funext (fun t => (derivative f t).deriv)]
    exact ih (D f)

theorem rapid (f : Form) (m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, |val f t| ≤ A*exp (-(m:ℝ)*t) := by
  have weighted {u : ℝ} {A : ℝ} (k : ℕ) (t : ℝ) (b : |u| ≤ A*exp (-((m+k:ℕ):ℝ)*t)) :
      |exp ((k:ℝ)*t)*u| ≤ A*exp (-(m:ℝ)*t) := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans_eq
    rw [mul_left_comm,← exp_add]
    push_cast
    ring_nf
  induction f with
  | u k => exact ⟨_,div_nonneg (sq_nonneg _) normalization_pos.le,fun t => weighted k t (decay (m+k) t).1⟩
  | v k => exact ⟨_,div_nonneg (by positivity) normalization_pos.le,fun t => weighted k t (decay (m+k) t).2⟩
  | add f g a b =>
    obtain ⟨A,p,ra⟩ := a
    obtain ⟨B,q,rb⟩ := b
    exact ⟨A+B,add_nonneg p q,fun t => (abs_add_le _ _).trans ((add_le_add (ra t) (rb t)).trans_eq (by ring))⟩
  | scale q f ih =>
    obtain ⟨A,p,ra⟩ := ih
    refine ⟨|(q:ℝ)| * A,mul_nonneg (abs_nonneg _) p,fun t => ?_⟩
    rw [val,abs_mul]
    exact (mul_le_mul_of_nonneg_left (ra t) (abs_nonneg _)).trans_eq (by ring)

/-- Coefficients of the two basis functions at the physical boundary s=1. -/
def trace : Form → ℚ × ℚ
  | .u _ => (1,0)
  | .v _ => (0,1)
  | .add f g => ((trace f).1+(trace g).1,(trace f).2+(trace g).2)
  | .scale q f => (q*(trace f).1,q*(trace f).2)

theorem at_boundary (f : Form) : val f 0=(trace f).1-(trace f).2*constant := by
  induction f with
  | u k => simp [val,trace,at_zero.1]
  | v k => simp [val,trace,at_zero.2]
  | add f g a b => simp only [trace,val,Rat.cast_add,a,b]; ring
  | scale q f a => simp only [trace,val,Rat.cast_mul,a]; ring

end
end EdgeForms
