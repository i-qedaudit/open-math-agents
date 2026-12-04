import EndpointDecay
import EndpointMesh

/-! Uniform fourth-order expansions of centered differences and endpoint averages. -/
namespace EndpointMidpoint
open EndpointDecay EndpointMesh Real Set Finset
noncomputable section

def polynomial (f : Form) (n : ℕ) (t z : ℝ) :=
  ∑ k∈range (n+1), (z^k/(k.factorial:ℝ))*val (jet k f) t

theorem taylor (f : Form) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (c : Cell) (z : ℝ), |z|=c.h/2 →
    |val f (c.t+z)-polynomial f n c.t z| ≤ A*c.h^(n+1)*weight c := by
  obtain ⟨B,b,hb⟩ := rapid (jet (n+1) f) 1
  refine ⟨B*exp 1,mul_nonneg b (exp_pos _).le,fun c z hz => ?_⟩
  have nz : z ≠ 0 := fun eq => by rw [eq,abs_zero] at hz; linarith [c.pos]
  have ne : c.t ≠ c.t+z := by intro g; apply nz; linarith
  obtain ⟨y,hy,eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=n) (f:=val f) ne ((regular (n+1) f).contDiffOn)
  have full (k : ℕ) : iteratedDerivWithin k (val f) (uIcc c.t (c.t+z)) c.t=val (jet k f) c.t := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ne) ((regular k f).contDiffAt) left_mem_uIcc,iterated]
  have eqP : taylorWithinEval (val f) n (uIcc c.t (c.t+z)) c.t (c.t+z)=polynomial f n c.t z := by
    rw [taylor_within_apply,polynomial]
    apply sum_congr rfl
    intro k _
    simp only [smul_eq_mul,full,add_sub_cancel_left]
    ring
  rw [← eqP,eq,iterated,add_sub_cancel_left,abs_div,abs_mul,abs_pow]
  have left : c.t-c.h/2 ≤ y := by
    have zord := (abs_le.mp hz.le).1
    have mem : y∈uIcc c.t (c.t+z) := ⟨hy.1.le,hy.2.le⟩
    rcases mem_uIcc.mp mem with g | g <;> linarith [g.1,c.pos]
  have valBound : |val (jet (n+1) f) y| ≤ B*exp 1*weight c := by
    have t := hb y (by linarith [c.left])
    simp only [Nat.cast_one,neg_one_mul] at t
    apply t.trans
    rw [weight,mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [c.cap])) b
  have den : (1:ℝ) ≤ ((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
  rw [abs_of_pos (by positivity : 0 < ((n+1).factorial:ℝ)),div_le_iff₀ (by positivity)]
  have bb := mul_le_mul valBound (pow_le_pow_left₀ (abs_nonneg z) (show |z| ≤ c.h by linarith [c.pos]) (n+1))
    (pow_nonneg (abs_nonneg z) _) (mul_nonneg (mul_nonneg b (exp_pos _).le) (exp_pos _).le)
  apply bb.trans
  calc B*exp 1*weight c*c.h^(n+1) = (B*exp 1*c.h^(n+1)*weight c)*1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left den (by unfold weight; positivity [c.pos])

def delta (f : Form) (c : Cell) := (val f (c.t+c.h/2)-val f (c.t-c.h/2))/c.h
def average (f : Form) (c : Cell) := (val f (c.t+c.h/2)+val f (c.t-c.h/2))/2
def component (f : Form) (a : ℝ) (c : Cell) := a*val f c.t/weight c

theorem bounded_component (f : Form) (a : ℝ) : Bounded (component f a) := by
  obtain ⟨M,p,b⟩ := rapid f 1
  refine ⟨|a| * M,mul_nonneg (abs_nonneg a) p,fun c => ?_⟩
  have wp : 0 < weight c := exp_pos _
  rw [component,abs_div,abs_mul,abs_of_pos wp,div_le_iff₀ wp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa [weight] using b c.t (by linarith [c.left,c.pos])

theorem difference_model (f : Form) : Model (fun c => delta f c/weight c)
    (component (jet 1 f) 1) (component (jet 3 f) (1/24)) := by
  obtain ⟨A,p,e⟩ := taylor f 4
  apply from_error (bounded_component _ _) (bounded_component _ _) (A:=2*A) (by positivity)
  intro c
  have pos := c.pos
  have wp : 0 < weight c := exp_pos _
  have a := e c (c.h/2) (abs_of_pos (half_pos pos))
  have b := e c (-(c.h/2)) (by rw [abs_neg,abs_of_pos (half_pos pos)])
  rw [← sub_eq_add_neg] at b
  have poly : polynomial f 4 c.t (c.h/2)-polynomial f 4 c.t (-(c.h/2)) =
      c.h*val (jet 1 f) c.t+c.h^3/24*val (jet 3 f) c.t := by
    norm_num [polynomial,sum_range_succ,Nat.factorial]
    ring
  have idn : delta f c/weight c-component (jet 1 f) 1 c-c.h^2*component (jet 3 f) (1/24) c =
      ((val f (c.t+c.h/2)-polynomial f 4 c.t (c.h/2))-
       (val f (c.t-c.h/2)-polynomial f 4 c.t (-(c.h/2))))/(c.h*weight c) := by
    unfold delta component
    field_simp
    linear_combination 24*poly
  rw [idn,abs_div,abs_of_pos (mul_pos pos wp),div_le_iff₀ (mul_pos pos wp)]
  apply (abs_sub _ _).trans
  exact (add_le_add a b).trans_eq (by ring)

theorem average_model (f : Form) : Model (fun c => average f c/weight c)
    (component f 1) (component (jet 2 f) (1/8)) := by
  obtain ⟨A,p,e⟩ := taylor f 3
  apply from_error (bounded_component _ _) (bounded_component _ _) p
  intro c
  have wp : 0 < weight c := exp_pos _
  have a := e c (c.h/2) (abs_of_pos (half_pos c.pos))
  have b := e c (-(c.h/2)) (by rw [abs_neg,abs_of_pos (half_pos c.pos)])
  rw [← sub_eq_add_neg] at b
  have poly : polynomial f 3 c.t (c.h/2)+polynomial f 3 c.t (-(c.h/2)) =
      2*val f c.t+c.h^2/4*val (jet 2 f) c.t := by
    norm_num [polynomial,sum_range_succ,Nat.factorial,jet]
    ring
  have idn : average f c/weight c-component f 1 c-c.h^2*component (jet 2 f) (1/8) c =
      ((val f (c.t+c.h/2)-polynomial f 3 c.t (c.h/2))+
       (val f (c.t-c.h/2)-polynomial f 3 c.t (-(c.h/2))))/(2*weight c) := by
    unfold average component
    field_simp
    linear_combination 8*poly
  rw [idn,abs_div,abs_of_pos (by positivity : 0 < 2*weight c),div_le_iff₀ (by positivity)]
  exact (abs_add_le _ _).trans ((add_le_add a b).trans_eq (by ring))

end
end EndpointMidpoint
