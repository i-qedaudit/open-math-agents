import EndpointMidpoint
import EndpointParameters
import EndpointExpansion

/-! A telescoping fourth-order quadrature identity for the energy of the sampled profile. -/
namespace EndpointFlux
open EndpointDecay EndpointMesh EndpointMidpoint EndpointProfile EndpointParameters EndpointExpansion Real
noncomputable section

def U2 : Form := .mul .u .u
def V2 : Form := .mul .v .v
def UV : Form := .mul .u .v
def flux : Form := .weight (-1) UV
def correction : Form :=
  .add (.add (.scale (1/9) UV) (.scale (-1/24) (.weight (-1) V2)))
    (.add (.scale (1/12) flux)
      (.add (.scale (5/72) U2) (.add (.scale (-1/36) (.weight 1 U2)) (.scale (1/36) V2))))

theorem boundary : val flux 0 = -constant ∧ val correction 0 = -energyCoefficient := by
  simp [flux,correction,U2,V2,UV,val,at_zero.1,at_zero.2,energyCoefficient]
  ring

theorem identities (t : ℝ) :
    exp (-t)*((val (jet 1 .u) t)^2)+val U2 t = val (jet 1 flux) t ∧
    exp (-t)*(val (jet 1 .u) t)*(val (jet 3 .u) t)/12+
      val (jet 2 U2) t/8+val U2 t/12 = val (jet 3 flux) t/24+val (jet 1 correction) t := by
  simp only [jet,D,flux,correction,U2,V2,UV,val,Int.cast_one,Int.cast_neg,one_mul,neg_one_mul,exp_neg]
  constructor <;> field_simp <;> ring

def density (c : Cell) := weight c*(delta .u c)^2+sigma c.h*average U2 c
def gradient (c : Cell) := delta flux c+c.h^2*delta correction c

private theorem mass_model : Model (fun c => sigma c.h) (fun _ => 1) (fun _ => 1/12) := by
  apply from_error (bounded_const 1) (bounded_const (1/12)) (A:=1) zero_le_one
  intro c
  have h := sigma_correction c.pos c.cap
  simpa only [div_eq_mul_inv,one_mul] using h

theorem cell_error : ∃ A : ℝ, 0 ≤ A ∧ ∀ c, |density c-gradient c| ≤ A*c.h^4*weight c := by
  let w := fun c : Cell => weight c
  let df := fun c => delta .u c/w c
  let av := fun c => average U2 c/w c
  let left := fun c : Cell => (w c*w c*df c*df c)+sigma c.h*av c
  let right := fun c : Cell => delta flux c/w c+c.h^2*(delta correction c/w c)
  have m := ((((exact_model (bounded_mul bounded_weight bounded_weight)).multiply (difference_model .u)).multiply
    (difference_model .u)).add (mass_model.multiply (average_model U2)))
  have n := (difference_model flux).add (mesh_model.multiply (difference_model correction))
  have coeff0 (c : Cell) := (identities c.t).1
  have coeff2 (c : Cell) := (identities c.t).2
  obtain ⟨A,p,e⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ c, |left c-right c| ≤ A*c.h^4 := by
    apply compare m n
    · intro c
      dsimp only [component]
      have wp : weight c ≠ 0 := (exp_pos _).ne'
      have i : weight c*(val (jet 1 .u) c.t)^2+val U2 c.t=val (jet 1 flux) c.t := coeff0 c
      field_simp
      linear_combination i
    · intro c
      dsimp only [component]
      have wp : weight c ≠ 0 := (exp_pos _).ne'
      have i : weight c*val (jet 1 .u) c.t*val (jet 3 .u) c.t/12+val (jet 2 U2) c.t/8+val U2 c.t/12 =
          val (jet 3 flux) c.t/24+val (jet 1 correction) c.t := coeff2 c
      apply mul_left_cancel₀ wp
      calc _ = weight c*val (jet 1 .u) c.t*val (jet 3 .u) c.t/12+val (jet 2 U2) c.t/8+val U2 c.t/12 := by field_simp; ring
        _ = _ := i
        _ = _ := by field_simp; ring
  refine ⟨A,p,fun c => ?_⟩
  have wp : 0 < w c := exp_pos _
  have eq : density c-gradient c=(left c-right c)*w c := by
    dsimp only [density,gradient,left,right,av,df,w]
    have pos : weight c ≠ 0 := wp.ne'
    field_simp
  rw [eq,abs_mul,abs_of_pos wp]
  exact mul_le_mul_of_nonneg_right (e c) wp.le

end
end EndpointFlux
