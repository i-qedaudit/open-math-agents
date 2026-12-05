import PinnedPaths

namespace Wronskian
open Finset

noncomputable section

/-- Multiply one falling factorial per derivative. The last factor evaluates the resulting
    monomial at zero. The next input exponent is read from the right of the permutation. -/
def fallingWalk (p : ℕ) : List ℕ → ℕ → ℕ
  | [], d => if d=0 then 1 else 0
  | j::js, d => d.descFactorial p * fallingWalk p js (j+(d-p))

theorem compose_scale_nat (p : ℕ) (js : List ℕ) (a : ℕ) (f : ZPoly) :
    composeTerm p js ((a:ZPoly)*f) = (a:ZPoly)*composeTerm p js f := by
  induction js generalizing f with
  | nil => rfl
  | cons j js ih =>
    simp only [composeTerm, Polynomial.iterate_derivative_natCast_mul]
    rw [mul_left_comm, ih]

theorem compose_falling (p : ℕ) (js : List ℕ) (d : ℕ) :
    (composeTerm p js (Polynomial.X^d)).eval 0 = (fallingWalk p js d : ℤ) := by
  induction js generalizing d with
  | nil =>
    cases d <;> simp [composeTerm, fallingWalk]
  | cons j js ih =>
    rw [composeTerm, Polynomial.iterate_derivative_X_pow_eq_natCast_mul, mul_left_comm, ← pow_add,
      compose_scale_nat, Polynomial.eval_mul, Polynomial.eval_natCast, ih, fallingWalk, Nat.cast_mul]

def fallingWeight {m : ℕ} (p : ℕ) (σ : Equiv.Perm (Fin (m+1))) : ℕ :=
  fallingWalk p (List.ofFn (fun i : Fin m => backwardDegrees σ i.succ)) (backwardDegrees σ 0)

theorem word_weight (p m : ℕ) (σ : Equiv.Perm (Fin (m+1))) :
    operatorTerm p σ = (fallingWeight p σ:ℤ) := compose_falling ..

/-- Shah–Kiselev, equation (12). This uses the explicit falling factorial weights, the
    suffix inequalities defining the admissible paths, and the specified zero at step k. -/
theorem signed_pinned_sum (p k : ℕ) (hp : 0 < p) (hk : k ≤ 2*p-1) :
    (∑ σ ∈ pinnedPaths p (2*p-1) k,
      (Equiv.Perm.sign σ : ℤ) * (fallingWeight p σ:ℚ) / (monomialWronskian (2*p-1):ℚ)) =
      (-1:ℚ)^((k+1).choose 2+k*p) * (operatorConstant p:ℚ) := by
  simpa only [word_weight, Int.cast_mul, Int.cast_natCast] using pinned_path_conjecture p k hp hk

end
end Wronskian
