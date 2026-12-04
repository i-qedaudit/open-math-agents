import EdgeTraces
import EdgeHyperbolic

/-! The two rational series in each affine lane of the numerator and the denominator. -/
namespace EdgeScalarData
open EdgeForms EdgeCorrectors EdgeTraces EdgeHyperbolic Finset
noncomputable section

def traces (lane : Form → ℚ) := PowerSeries.mk (fun n => lane (family n))
def fluxes (lane : Form → ℚ) := PowerSeries.mk (fun n => lane (fluxForm n))
def numerator (lane : Form → ℚ) := top*traces lane
def denominator (lane : Form → ℚ) := base*traces lane+fluxes lane
def shiftUnit := PowerSeries.mk (fun n => coordinate.coeff (n+1))

private theorem cauchy (p q : PowerSeries ℚ) (n : ℕ) :
    (p*q).coeff n=∑ k∈range (n+1),p.coeff k*q.coeff (n-k) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem coordinate_coefficients : coordinate.coeff 0=0 ∧ coordinate.coeff 1=1/8 ∧ coordinate.coeff 2= -5/384 := by
  have eqn (n : ℕ) := congrArg (fun p : PowerSeries ℚ => p.coeff n) unit_product
  have z := eqn 0
  have a := eqn 1
  have b := eqn 2
  simp only [cauchy,map_sub] at z a b
  norm_num [sum_range_succ,cosine,PowerSeries.coeff_mk,PowerSeries.coeff_one,Nat.factorial] at z a b
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact ⟨z,by linarith,by linarith⟩

theorem factor_coordinate : coordinate=PowerSeries.X*shiftUnit := by
  have h := PowerSeries.eq_X_mul_shift_add_const coordinate
  simpa only [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coordinate_coefficients.1,map_zero,add_zero,shiftUnit] using h

theorem first_rows :
    (numerator constantTerm).coeff 0=0 ∧ (numerator linearTerm).coeff 0=2 ∧
    (denominator constantTerm).coeff 0=2 ∧ (denominator linearTerm).coeff 0=0 ∧
    (numerator constantTerm).coeff 1= -1/18 ∧ (numerator linearTerm).coeff 1=5/18 ∧
    (denominator constantTerm).coeff 1=2/9 ∧ (denominator linearTerm).coeff 1= -1/6 ∧
    (numerator constantTerm).coeff 2= -101/2400 ∧ (numerator linearTerm).coeff 2=7219/129600 ∧
    (denominator constantTerm).coeff 2= -4139/129600 ∧ (denominator linearTerm).coeff 2=91/1920 := by
  have tz := Prod.ext_iff.mp order_zero.1
  have pz := Prod.ext_iff.mp order_zero.2
  have ta := Prod.ext_iff.mp order_one.1
  have pa := Prod.ext_iff.mp order_one.2
  have tb := Prod.ext_iff.mp order_two.1
  have pb := Prod.ext_iff.mp order_two.2
  dsimp only [pair] at tz pz ta pa tb pb
  norm_num [numerator,denominator,traces,fluxes,top,base,sine,cauchy,sum_range_succ,
    PowerSeries.coeff_mk,PowerSeries.coeff_C,tz.1,tz.2,pz.1,pz.2,ta.1,ta.2,pa.1,pa.2,tb.1,tb.2,pb.1,pb.2,Nat.factorial]

end
end EdgeScalarData
