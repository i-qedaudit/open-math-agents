import EdgeInverse
import EdgeParity
import EdgeConvolution

/-! Rational trial profiles with coherent cancellation at every order. -/
namespace EdgeCorrectors
open EdgeForms EdgeStencil EdgeInverse EdgeParity EdgeConvolution Real Finset
noncomputable section

def family : ℕ → Form
  | 0 => .u 0
  | n+1 => inverse (.scale (-1) (EdgeForms.sum (n+1) (fun j =>
       if _h : j<n+1 then coefficient (n+1-j) (family j) else EdgeForms.zero)))
termination_by n => n

theorem cancellation (m : ℕ) (t : ℝ) : diagonal (fun j k => val (coefficient k (family j)) t) m=0 := by
  cases m with
  | zero =>
    simp only [diagonal,sum_range_succ,sum_range_zero,zero_add,Nat.sub_self]
    rw [family,leading,← differential_value]
    norm_num [differential,EdgeForms.val]
  | succ n =>
    rw [diagonal,sum_range_succ,Nat.sub_self]
    conv in family (n+1) => rw [family]
    rw [right_inverse,EdgeForms.val,val_sum]
    simp only [Rat.cast_neg,Rat.cast_one,neg_one_mul]
    have eq : (∑ j∈range (n+1),val (if _h : j<n+1 then coefficient (n+1-j) (family j) else EdgeForms.zero) t) =
        ∑ j∈range (n+1),val (coefficient (n+1-j) (family j)) t := by
      apply sum_congr rfl
      intro j hj
      rw [dif_pos (mem_range.mp hj)]
    rw [eq,add_neg_cancel]

def trial (N : ℕ) (h t : ℝ) := truncSeries N h (fun j => val (family j) t)
def stencilSum (N : ℕ) (h t : ℝ) := truncSeries N h (fun j => stencil (family j) t h)
def boundarySum (N : ℕ) (h : ℝ) := truncSeries N h (fun j => current (family j) h)
def fluxForm (m : ℕ) := EdgeForms.sum (m+1) (fun j => boundary (m-j) (family j))

theorem trial_residual (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t h : ℝ, 0 ≤ t → 0 < h → h ≤ 1 →
    |stencilSum N h t| ≤ A*h^(2*N+4)*exp (-t) := by
  choose A pos bound using fun j : ℕ => stencil_expansion (family j) (N-j)
  refine ⟨∑ j∈range (N+1),A j,sum_nonneg (fun i _ => pos i),fun t h ht hh cap => ?_⟩
  have e := accumulate N 2 4 h (exp (-t)) hh.le A (fun j => stencil (family j) t h)
    (fun j k => val (coefficient k (family j)) t) (fun j _ => bound j t h ht hh cap)
  simpa only [cancellation,mul_zero,sum_const_zero,sub_zero,stencilSum] using e

theorem trial_current (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    |boundarySum N h-truncSeries N h (fun m => val (fluxForm m) 0)| ≤ A*h^(2*N+2) := by
  choose A pos bound using fun j : ℕ => current_expansion (family j) (N-j)
  refine ⟨∑ j∈range (N+1),A j,sum_nonneg (fun i _ => pos i),fun h hh cap => ?_⟩
  have e := accumulate N 0 2 h 1 hh.le A (fun j => current (family j) h)
    (fun j k => val (boundary k (family j)) 0) (fun j _ => by simpa using bound j h hh cap)
  simpa only [boundarySum,truncSeries,fluxForm,val_sum,diagonal,Nat.add_zero,mul_one] using e

end
end EdgeCorrectors
