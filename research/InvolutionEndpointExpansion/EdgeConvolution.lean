import Mathlib

/-! Reindexing a truncated convolution without losing the uniform remainder. -/
namespace EdgeConvolution
open Finset Real
noncomputable section

def diagonal (a : ℕ → ℕ → ℝ) (m : ℕ) := ∑ i∈range (m+1),a i (m-i)
def truncSeries (N : ℕ) (h : ℝ) (f : ℕ → ℝ) := ∑ j∈range (N+1),h^(2*j)*f j

theorem triangle (N d : ℕ) (h : ℝ) (a : ℕ → ℕ → ℝ) :
    (∑ j∈range (N+1),h^(2*j)*(∑ k∈range (N-j+1),h^(2*k+d)*a j k)) =
    ∑ m∈range (N+1),h^(2*m+d)*diagonal a m := by
  let f (j k : ℕ) := h^(2*j)*(h^(2*k+d)*a j k)
  calc _ = ∑ j∈range (N+1),∑ k∈range (N+1-j),f j k := by
          apply sum_congr rfl
          intro j hj
          have q := mem_range.mp hj
          rw [show N+1-j=N-j+1 by omega,mul_sum]
        _ = _ := (sum_range_diag_flip (N+1) f).symm
        _ = _ := by
          apply sum_congr rfl
          intro m _
          rw [diagonal,mul_sum]
          apply sum_congr rfl
          intro j hj
          have q := mem_range.mp hj
          dsimp [f]
          rw [← mul_assoc,← pow_add,show 2*j+(2*(m-j)+d)=2*m+d by omega]

theorem accumulate (N d e : ℕ) (h E : ℝ) (hh : 0 ≤ h) (A g : ℕ → ℝ) (a : ℕ → ℕ → ℝ)
    (err : ∀ j ≤ N, |g j-(∑ k∈range (N-j+1),h^(2*k+d)*a j k)| ≤ A j*h^(2*(N-j)+e)*E) :
    |truncSeries N h g-(∑ m∈range (N+1),h^(2*m+d)*diagonal a m)| ≤
        (∑ j∈range (N+1),A j)*h^(2*N+e)*E := by
  rw [← triangle,truncSeries,← sum_sub_distrib,sum_mul,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  have le : j ≤ N := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hh _)]
  apply (mul_le_mul_of_nonneg_left (err j le) (pow_nonneg hh _)).trans_eq
  calc h^(2*j)*(A j*h^(2*(N-j)+e)*E) = A j*(h^(2*j)*h^(2*(N-j)+e))*E := by ring
    _ = _ := by rw [← pow_add,show 2*j+(2*(N-j)+e)=2*N+e by omega]

end
end EdgeConvolution
