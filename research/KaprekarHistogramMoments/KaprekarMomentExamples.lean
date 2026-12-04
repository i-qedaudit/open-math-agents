import KaprekarMomentLeading
import KaprekarMomentPairs

/-! Exact exceptional bases and the decimal width-eight pair count. -/
namespace KaprekarMomentExamples
open KaprekarMomentFormula KaprekarMomentPolynomial KaprekarMomentLeading KaprekarMomentPairs
open Polynomial

private theorem binary_formula (n : ℕ) : formula 2 (n+2) 2=n+3 := by
  let q : ℚ[X] := X+C 3
  have e : momentPoly 2 2=q := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (ι:=Fin 2) (f:=fun i => (i.val : ℚ))
    · intro a b e; exact Fin.ext (Nat.cast_injective e)
    · intro i
      rw [polynomial_value]
      change _=eval _ (X+C 3 : ℚ[X])
      simp only [eval_add,eval_X,eval_C]
      exact_mod_cast (show formula 2 (i.val+2) 2=i.val+3 by fin_cases i <;> decide +kernel)
    · rw [(leading_term (b:=2) (k:=2) (by decide) (by decide)).1]
      change max 1 (X+C (3:ℚ)).natDegree<_
      rw [natDegree_X_add_C,Fintype.card_fin]; decide
  have point := congrArg (Polynomial.eval (n:ℚ)) e
  simp only [polynomial_value,q,eval_add,eval_X,eval_C] at point
  exact_mod_cast point

private theorem ternary_formula (n : ℕ) : formula 3 (n+2) 2=(n+4).choose 2+4*n+6 := by
  let q : ℚ[X] := choosePoly 4 2+C 4*X+C 6
  have e : momentPoly 3 2=q := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (ι:=Fin 3) (f:=fun i => (i.val : ℚ))
    · intro a b e; exact Fin.ext (Nat.cast_injective e)
    · intro i
      rw [polynomial_value]
      simp only [q,eval_add,eval_mul,eval_C,eval_X,choose_eval]
      exact_mod_cast (show formula 3 (i.val+2) 2=(i.val+4).choose 2+4*i.val+6 by fin_cases i <;> decide +kernel)
    · rw [(leading_term (b:=3) (k:=2) (by decide) (by decide)).1,Fintype.card_fin]
      have linear : (C (4:ℚ)*X).natDegree≤1 := by
        exact (natDegree_mul_le (p:=C (4:ℚ)) (q:=X)).trans (by simp)
      have bound : q.natDegree≤2 := natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (by rw [choose_degree]) (linear.trans (by decide))) (by rw [natDegree_C]; decide)
      change max 2 q.natDegree<3
      omega
  have point := congrArg (Polynomial.eval (n:ℚ)) e
  simp only [polynomial_value,q,eval_add,eval_mul,eval_C,eval_X,choose_eval] at point
  exact_mod_cast point

theorem binary (w : ℕ) : collisions (b:=2) (by decide) w=0 := by
  have e := distinct_pairs (b:=2) (by decide) w
  generalize w/2=m at e
  change 2*_+(m+1).choose 1=formula 2 m 2 at e
  rw [Nat.choose_one_right] at e
  cases m with
  | zero => change 2*_+1=1 at e; omega
  | succ m =>
    cases m with
    | zero => change 2*_+2=2 at e; omega
    | succ n => rw [binary_formula] at e; omega

theorem ternary (w : ℕ) : collisions (b:=3) (by decide) w=
    if 2≤w/2 then 2*(w/2)-1 else 0 := by
  have e := distinct_pairs (b:=3) (by decide) w
  generalize w/2=m at e ⊢
  cases m with
  | zero => change 2*_+1=1 at e; simp; omega
  | succ m =>
    cases m with
    | zero => change 2*_+3=3 at e; simp; omega
    | succ n =>
      rw [ternary_formula] at e
      simp only [show 2≤n+1+1 by omega,if_true]
      change 2*_+(n+4).choose 2=(n+4).choose 2+4*n+6 at e
      omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem decimal_eight : collisions (b:=10) (by decide) 8=602 := by
  have computed : formula 10 4 2=1919 := by decide +kernel
  have e := distinct_pairs (b:=10) (by decide) 8
  change 2*_+715=formula 10 4 2 at e
  omega

end KaprekarMomentExamples
