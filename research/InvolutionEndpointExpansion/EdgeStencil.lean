import EdgeForms

/-! Every even stencil coefficient preserves the rational polynomial profile space. -/
namespace EdgeStencil
open EdgeForms Real
noncomputable section

/-- Constant polynomial coefficient in s, in each component. -/
def origin : Form → ℚ × ℚ
  | .u 0 => (1,0) | .u (_+1) => (0,0)
  | .v 0 => (0,1) | .v (_+1) => (0,0)
  | .add f g => ((origin f).1+(origin g).1,(origin f).2+(origin g).2)
  | .scale q f => (q*(origin f).1,q*(origin f).2)

def lower : Form → Form
  | .u 0 | .v 0 => zero
  | .u (k+1) => .u k | .v (k+1) => .v k
  | .add f g => .add (lower f) (lower g)
  | .scale q f => .scale q (lower f)

theorem origin_derivative (f : Form) : origin (D f)=(0,(origin f).1+(origin f).2) := by
  induction f with
  | u k => cases k <;> simp [D,origin]
  | v k => cases k <;> simp [D,origin]
  | add f g a b => simp [D,origin,a,b]; ring
  | scale q f a => simp [D,origin,a]; ring

theorem shift_twice (f : Form) : origin (shifted (shifted f)) =
    (((-1/2:ℚ)^2)*(origin f).1,((-1/2:ℚ)^2)*(origin f).2) := by
  simp only [shifted,origin,origin_derivative]
  congr 1 <;> ring

theorem even_origin (f : Form) (k : ℕ) : origin (iterate shifted (2*k) f) =
    (((-1/2:ℚ)^(2*k))*(origin f).1,((-1/2:ℚ)^(2*k))*(origin f).2) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,iterate,iterate,shift_twice,ih,pow_add]
    congr 1 <;> ring

theorem lower_value (f : Form) (t : ℝ) : exp t*val (lower f) t =
    val f t-((origin f).1:ℝ)*EndpointProfile.profile t-((origin f).2:ℝ)*EndpointProfile.velocity t := by
  have ex (k : ℕ) : exp t*exp (k*t)=exp ((k+1:ℕ)*t) := by
    rw [← exp_add]; congr 1; push_cast; ring
  induction f with
  | u k => cases k with
    | zero => simp [lower,origin,val_zero,val]
    | succ k => simp only [lower,origin,val,Rat.cast_zero,zero_mul,sub_zero,← mul_assoc,ex]
  | v k => cases k with
    | zero => simp [lower,origin,val_zero,val]
    | succ k => simp only [lower,origin,val,Rat.cast_zero,zero_mul,sub_zero,← mul_assoc,ex]
  | add f g a b => simp only [lower,origin,val,Rat.cast_add]; linear_combination a+b
  | scale q f a => simp only [lower,origin,val,Rat.cast_mul]; linear_combination (q:ℝ)*a

def difference (n : ℕ) (f : Form) := sub (iterate shifted n f) (.scale ((-1/2)^n) f)

theorem divisible (k : ℕ) (f : Form) : origin (difference (2*k) f)=(0,0) := by
  simp [difference,sub,origin,even_origin]

def coefficient (k : ℕ) (f : Form) := Form.scale (2/((2*k+2).factorial:ℚ))
  (sub f (lower (difference (2*k+2) f)))

theorem coefficient_value (k : ℕ) (f : Form) (t : ℝ) :
    val (coefficient k f) t = 2/((2*k+2).factorial:ℝ)*
       (val f t-exp (-t)*(val (iterate shifted (2*k+2) f) t-(-1/2:ℝ)^(2*k+2)*val f t)) := by
  have zero := divisible (k+1) f
  rw [show 2*(k+1)=2*k+2 by omega] at zero
  have h := lower_value (difference (2*k+2) f) t
  rw [zero] at h
  simp only [Rat.cast_zero,zero_mul,sub_zero,difference,val_sub,val,Rat.cast_pow,Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat] at h
  have q := congrArg (fun z => exp (-t)*z) h
  simp only [exp_neg,← mul_assoc,inv_mul_cancel₀ (exp_pos t).ne',one_mul] at q
  simp only [coefficient,val,val_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast]
  rw [exp_neg,difference,q]

theorem leading (f : Form) (t : ℝ) :
    val (coefficient 0 f) t=val f t-exp (-t)*(val (D (D f)) t-val (D f) t) := by
  rw [coefficient_value]
  norm_num [iterate,shifted,D,val,Nat.factorial]
  ring

end
end EdgeStencil
