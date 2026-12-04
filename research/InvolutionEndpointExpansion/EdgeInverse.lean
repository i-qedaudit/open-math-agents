import EdgeStencil

/-! A rational right inverse of the continuum operator on the polynomial profile space. -/
namespace EdgeInverse
open EdgeForms EdgeStencil Real
noncomputable section

def differential : Form → Form
  | .u k => .add (.scale (-(k:ℚ)*(k-1)) (.u (k-1))) (.scale (-2*(k:ℚ)) (.v (k-1)))
  | .v k => .add (.scale (-(1+2*(k:ℚ))) (.u k)) (.scale (-(k:ℚ)*(k+1)) (.v (k-1)))
  | .add f g => .add (differential f) (differential g)
  | .scale q f => .scale q (differential f)

theorem differential_value (f : Form) (t : ℝ) : val (differential f) t =
    val f t-exp (-t)*(val (D (D f)) t-val (D f) t) := by
  induction f with
  | u k =>
    cases k with
    | zero => simp [differential,D,val,exp_neg]
    | succ k =>
      simp only [differential,D,val,Nat.add_sub_cancel,Rat.cast_neg,Rat.cast_mul,Rat.cast_add,
        Rat.cast_sub,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,Nat.cast_succ,exp_neg,add_mul,one_mul,exp_add]
      field_simp
      ring
  | v k =>
    cases k with
    | zero => simp [differential,D,val,exp_neg]; field_simp; ring
    | succ k =>
      simp only [differential,D,val,Nat.add_sub_cancel,Rat.cast_neg,Rat.cast_mul,Rat.cast_add,
        Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,Nat.cast_succ,exp_neg,add_mul,one_mul,exp_add]
      field_simp
      ring
  | add f g a b => simp only [differential,D,val]; linear_combination a+b
  | scale q f a => simp only [differential,D,val]; linear_combination (q:ℝ)*a

def basis : ℕ → Form × Form
  | 0 => (.scale (-1) (.v 0),.scale (-1/2) (.u 1))
  | k+1 =>
    let j : ℚ := k+1
    let u := Form.scale (-1/(1+2*j)) (.add (.v (k+1)) (.scale (j*(j+1)) (basis k).2))
    (u,.scale (-1/(2*(j+1))) (.add (.u (k+2)) (.scale (j*(j+1)) u)))

theorem basis_right (k : ℕ) (t : ℝ) :
    val (differential (basis k).1) t=val (.u k) t ∧ val (differential (basis k).2) t=val (.v k) t := by
  induction k with
  | zero => norm_num [basis,differential,val]; ring
  | succ k ih =>
    have first : val (differential (basis (k+1)).1) t=val (.u (k+1)) t := by
      change val (differential (.scale (-1/(1+2*((k:ℚ)+1))) (.add (.v (k+1))
        (.scale (((k:ℚ)+1)*(((k:ℚ)+1)+1)) (basis k).2)))) t=_
      simp only [differential,val,show k+1-1=k by omega,ih.2]
      push_cast
      field_simp
      ring
    refine ⟨first,?_⟩
    change val (differential (.scale (-1/(2*(((k:ℚ)+1)+1))) (.add (.u (k+2))
      (.scale (((k:ℚ)+1)*(((k:ℚ)+1)+1)) (basis (k+1)).1)))) t=_
    simp only [differential,val,show k+2-1=k+1 by omega,first]
    push_cast
    field_simp
    ring

def inverse : Form → Form
  | .u k => (basis k).1
  | .v k => (basis k).2
  | .add f g => .add (inverse f) (inverse g)
  | .scale q f => .scale q (inverse f)

theorem right_inverse (f : Form) (t : ℝ) : val (coefficient 0 (inverse f)) t=val f t := by
  rw [leading,← differential_value]
  induction f with
  | u k => exact (basis_right k t).1
  | v k => exact (basis_right k t).2
  | add f g a b => simp only [inverse,differential,val,a,b]
  | scale q f a => simp only [inverse,differential,val,a]

end
end EdgeInverse
