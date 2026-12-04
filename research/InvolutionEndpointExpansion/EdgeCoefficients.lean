import EdgeEvaluation
import EdgeSeries

/-! The first three universal coefficient polynomials, evaluated at an arbitrary real number. -/
namespace EdgeCoefficients
open EdgeDivision EdgeEvaluation EdgeSeries EdgeScalarData EdgeTraces EdgeHyperbolic Finset
noncomputable section

theorem zeroth (z : ℝ) : evalPoly z (answer data 0)=z := by simp [first,evalPoly]

private theorem at_zero (p : Series) (k : ℕ) : weight data p k 0=p.coeff k := by simp [weight]

private theorem eval_C (z : ℝ) (c : ℚ) : evalPoly z (Polynomial.C c)=(c:ℝ) := by simp [evalPoly]

private theorem dual (z : ℝ) (n : ℕ) :
    ∑ j∈range (n+1),evalPoly z (kernel data n j)*evalPoly z (answer data j)=evalPoly z (target data n) := by
  simpa only [map_sum,map_mul] using congrArg (evalPoly z) (balance data n)

theorem linear (z : ℝ) : evalPoly z (answer data 1)=2*(3*z^2+z-1)/9 := by
  have h := dual z 1
  have rows := first_rows
  rcases rows with ⟨_,_,_,_,g0,g1,h0,h1,_⟩
  simp only [sum_range_succ,sum_range_zero,zero_add] at h
  rw [kernel_diag data 1,eval_C] at h
  simp only [kernel,at_zero,target,eval_affine] at h
  change (((denominator constantTerm).coeff 1:ℝ)+((denominator linearTerm).coeff 1:ℝ)*z)*_+_*_=
    ((numerator constantTerm).coeff 1:ℝ)+((numerator linearTerm).coeff 1:ℝ)*z at h
  rw [g0,g1,h0,h1] at h
  push_cast at h
  rw [zeroth] at h
  linear_combination 4*h

private theorem middle (p : Series) :
    weight data p 2 1=p.coeff 0*(-5/384)+p.coeff 1*(1/8) := by
  rw [weight_value,if_pos (by decide),pow_one,convolution]
  norm_num only [sum_range_succ,sum_range_zero,add_zero,zero_add,Nat.reduceSub]
  simp only [data,shiftUnit,PowerSeries.coeff_mk,Nat.reduceAdd,coordinate_coefficients.2.1,coordinate_coefficients.2.2]
  ring

theorem quadratic (z : ℝ) : evalPoly z (answer data 2)=
    (3600*z^3-11385*z^2+21416*z-10808)/8100 := by
  have h := dual z 2
  rcases first_rows with ⟨_,_,hc,hl,_,_,hc1,hl1,g0,g1,h0,h1⟩
  simp only [sum_range_succ,sum_range_zero,zero_add] at h
  rw [kernel_diag data 2,eval_C] at h
  simp only [kernel,at_zero,middle,target,eval_affine] at h
  have dc : data.h0=denominator constantTerm := rfl
  have dl : data.h1=denominator linearTerm := rfl
  have nc : data.g0=numerator constantTerm := rfl
  have nl : data.g1=numerator linearTerm := rfl
  rw [dc,dl,nc,nl,g0,g1,h0,h1,hc,hl,hc1,hl1] at h
  push_cast at h
  rw [zeroth,linear] at h
  linear_combination 32*h

end
end EdgeCoefficients
