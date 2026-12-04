import EdgeDivision
import EdgeHyperbolic

/-! Finite matching of the two formal series after evaluating the coefficient polynomials. -/
namespace EdgeEvaluation
open EdgeDivision EdgeHyperbolic Finset
noncomputable section

def evalPoly (z : ℝ) : Poly →+* ℝ := Polynomial.eval₂RingHom (Rat.castHom ℝ) z
def lanes (p q : Series) (z : ℝ) := castSeries p+PowerSeries.C z*castSeries q

theorem eval_affine (a b : ℚ) (z : ℝ) : evalPoly z (affine a b)=(a:ℝ)+(b:ℝ)*z := by
  simp [evalPoly,affine]

theorem lane_coeff (p q : Series) (z : ℝ) (n : ℕ) :
    (lanes p q z).coeff n=(p.coeff n:ℝ)+(q.coeff n:ℝ)*z := by
  simp only [lanes,map_add,PowerSeries.coeff_C_mul,coefficient_cast]
  ring

theorem lane_mul (p q t : Series) (z : ℝ) : lanes p q z*castSeries t=lanes (p*t) (q*t) z := by
  simp only [lanes,map_mul]
  ring

theorem lane_add (p q t u : Series) (z : ℝ) : lanes p q z+lanes t u z=lanes (p+t) (q+u) z := by
  simp only [lanes,map_add]
  ring

def approximation (D : Data) (z : ℝ) (N : ℕ) :=
  ∑ j∈range (N+1),PowerSeries.C (evalPoly z (answer D j))*(castSeries (coord D))^j

theorem matching (D : Data) (z : ℝ) (N : ℕ) :
    (lanes D.h0 D.h1 z*approximation D z N).trunc (N+1)=(lanes D.g0 D.g1 z).trunc (N+1) := by
  apply Polynomial.ext
  intro k
  simp only [PowerSeries.coeff_trunc]
  split_ifs with hk
  · have term (j : ℕ) : (lanes D.h0 D.h1 z*(PowerSeries.C (evalPoly z (answer D j))*(castSeries (coord D))^j)).coeff k=
          evalPoly z (kernel D k j*answer D j) := by
      rw [← map_pow,mul_left_comm,lane_mul,PowerSeries.coeff_C_mul,lane_coeff,
        (evalPoly z).map_mul,kernel,eval_affine]
      unfold weight
      ring
    simp only [approximation,mul_sum,map_sum,term]
    have trunc : ∑ j∈range (k+1),evalPoly z (kernel D k j*answer D j)=
        ∑ j∈range (N+1),evalPoly z (kernel D k j*answer D j) := by
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      have lt : k < j := by simp only [mem_range] at hj; omega
      simp [kernel,weight_value,if_neg (Nat.not_le.mpr lt),affine]
    rw [← trunc,← map_sum,balance,target,eval_affine,lane_coeff]
  · rfl

end
end EdgeEvaluation
