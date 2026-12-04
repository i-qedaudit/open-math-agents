import EndpointProfile

/-! A differential algebra for rapidly decreasing expressions in the continuum solution. -/
namespace EndpointDecay
open Real EndpointProfile Filter
open scoped Topology
noncomputable section

inductive Form
  | u | v | add (f g : Form) | mul (f g : Form) | scale (c : ℝ) (f : Form) | weight (k : ℤ) (f : Form)

def val : Form → ℝ → ℝ
  | .u,t => profile t
  | .v,t => velocity t
  | .add f g,t => val f t+val g t
  | .mul f g,t => val f t*val g t
  | .scale c f,t => c*val f t
  | .weight k f,t => exp (k*t)*val f t

def D : Form → Form
  | .u => .v
  | .v => .add .v (.weight 1 .u)
  | .add f g => .add (D f) (D g)
  | .mul f g => .add (.mul (D f) g) (.mul f (D g))
  | .scale c f => .scale c (D f)
  | .weight k f => .weight k (.add (.scale k f) (D f))

theorem derivative (f : Form) (t : ℝ) : HasDerivAt (val f) (val (D f) t) t := by
  induction f with
  | u => exact EndpointProfile.slope t
  | v => simpa [D,val] using ode t
  | add f g a b => exact a.add b
  | mul f g a b => exact a.mul b
  | scale k f a => exact a.const_mul k
  | weight k f a =>
    have h := (((hasDerivAt_id t).const_mul (k:ℝ)).exp).mul a
    exact h.congr_deriv (by dsimp [D,val]; ring)

theorem regular (n : ℕ) (f : Form) : ContDiff ℝ n (val f) := by
  induction n generalizing f with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (derivative f t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_deriv.mpr ⟨fun t => (derivative f t).differentiableAt,by simp,?_⟩
    rw [funext (fun t => (derivative f t).deriv)]
    exact ih (D f)

def jet : ℕ → Form → Form
  | 0,f => f
  | n+1,f => D (jet n f)

theorem iterated (n : ℕ) (f : Form) : iteratedDeriv n (val f)=val (jet n f) := by
  induction n with
  | zero => exact iteratedDeriv_zero
  | succ n ih => rw [iteratedDeriv_succ,ih]; exact funext (fun t => (derivative (jet n f) t).deriv)

theorem rapid (f : Form) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 ≤ t → |val f t| ≤ A*exp (-(n:ℝ)*t) := by
  induction f generalizing n with
  | u => exact ⟨_,div_nonneg (sq_nonneg _) normalization_pos.le,fun t _ => (decay n t).1⟩
  | v => exact ⟨_,div_nonneg (by positivity) normalization_pos.le,fun t _ => (decay n t).2⟩
  | add f g ih jh =>
    obtain ⟨A,ha,a⟩ := ih n
    obtain ⟨B,hb,b⟩ := jh n
    exact ⟨A+B,add_nonneg ha hb,fun t ht => (abs_add_le _ _).trans ((add_le_add (a t ht) (b t ht)).trans_eq (by ring))⟩
  | mul f g ih jh =>
    obtain ⟨A,ha,a⟩ := ih n
    obtain ⟨B,hb,b⟩ := jh 0
    refine ⟨A*B,mul_nonneg ha hb,fun t ht => ?_⟩
    have gb : |val g t| ≤ B := by simpa using b t ht
    rw [val,abs_mul]
    exact (mul_le_mul (a t ht) gb (abs_nonneg _) (mul_nonneg ha (exp_pos _).le)).trans_eq (by ring)
  | scale c f ih =>
    obtain ⟨A,ha,a⟩ := ih n
    refine ⟨|c| * A,mul_nonneg (abs_nonneg _) ha,fun t ht => ?_⟩
    rw [val,abs_mul]
    exact (mul_le_mul_of_nonneg_left (a t ht) (abs_nonneg c)).trans_eq (by ring)
  | weight k f ih =>
    obtain ⟨A,ha,a⟩ := ih (n+k.natAbs)
    refine ⟨A,ha,fun t ht => ?_⟩
    rw [val,abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (a t ht) (exp_pos _).le).trans
    rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) ha
    have hk : (k:ℝ) ≤ (k.natAbs:ℝ) := by
      have w := (Int.cast_le (R:=ℝ)).mpr (Int.le_natAbs : k ≤ (k.natAbs:ℤ))
      simpa only [Int.cast_natCast] using w
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk ht]

theorem vanishes (f : Form) : Tendsto (val f) atTop (𝓝 0) := by
  obtain ⟨A,_,a⟩ := rapid f 1
  apply squeeze_zero_norm'
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa [Real.norm_eq_abs] using a t ht
  · simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul A

end
end EndpointDecay
