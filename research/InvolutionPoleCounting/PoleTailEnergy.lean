import Mathlib

/-! Dirichlet energy and coercivity for finite Jacobi tail sections with off-diagonal minus one. -/
namespace PoleTailEnergy
open Finset

def form (n : ℕ) (d u : ℕ → ℝ) : ℝ :=
  (∑ i∈range (n+1),d i*(u i)^2) - 2*∑ i∈range n,u i*u (i+1)

theorem decompose (n : ℕ) (d u : ℕ → ℝ) :
    form n d u = (∑ i∈range (n+1),(d i-2)*(u i)^2) + (u 0)^2 + (u n)^2 +
      ∑ i∈range n,(u (i+1)-u i)^2 := by
  induction n with
  | zero => simp [form]; ring
  | succ n ih =>
    unfold form at *
    simp only [sum_range_succ] at *
    linear_combination ih

theorem lower (n : ℕ) (d u : ℕ → ℝ) (c : ℝ) (diag : ∀ i ≤ n, 2+c ≤ d i) :
    c*(∑ i∈range (n+1),(u i)^2) ≤ form n d u := by
  rw [decompose,Finset.mul_sum]
  have comp : (∑ i∈range (n+1),c*(u i)^2) ≤ ∑ i∈range (n+1),(d i-2)*(u i)^2 := by
    apply sum_le_sum
    intro i hi
    have h := diag i (by have := mem_range.mp hi; omega)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have edges : 0 ≤ ∑ i∈range n,(u (i+1)-u i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith [sq_nonneg (u 0),sq_nonneg (u n)]

end PoleTailEnergy
