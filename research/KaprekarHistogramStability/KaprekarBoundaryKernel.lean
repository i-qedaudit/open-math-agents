import KaprekarMultiplicityKernels

/-! The first point omitted by the uniform polynomial threshold. -/
namespace KaprekarBoundaryKernel
open Finset Polynomial KaprekarMomentPolynomial KaprekarMultiplicityKernels

theorem minus_one (f : ℕ) : (choosePoly f f).eval (-1:ℚ)=if f=0 then 1 else 0 := by
  cases f with
  | zero => simp [choosePoly]
  | succ k =>
    simp only [choosePoly,eval_mul,eval_C,eval_comp,eval_add,eval_X,Nat.cast_succ,Nat.succ_ne_zero,if_false]
    rw [show (-1:ℚ)+((k:ℚ)+1)=k by ring,descPochhammer_eval_coe_nat_of_lt (Nat.lt_succ_self k),mul_zero]

def extreme (a v : ℕ) := (tuples a v).filter fun xs => excess xs+1=v

theorem first_omission (a f n : ℕ) :
    (fixedPoly a f (n+2)).eval (n:ℚ) - (count a f n (n+2):ℚ) =
      if f=0 then ((extreme a (n+2)).card:ℚ) else 0 := by
  have each (xs : List ℕ) (hx : xs∈tuples a (n+2)) :
      ((choosePoly f f).comp (X-C (excess xs:ℚ))).eval (n:ℚ) -
      ((if excess xs≤n then (n-excess xs+f).choose f else 0:ℕ):ℚ) =
        if f=0 ∧ excess xs+1=n+2 then 1 else 0 := by
    obtain ⟨_,pos,eq⟩ := (mem_tuples ..).mp hx
    have bound := excess_bound pos
    rw [eval_comp,eval_sub,eval_X,eval_C]
    by_cases fit : excess xs≤n
    · have ne : excess xs+1≠n+2 := by omega
      rw [if_pos fit,← Nat.cast_sub fit,choose_eval,sub_self,if_neg (fun h => ne h.2)]
    · have last : excess xs=n+1 := by omega
      rw [if_neg fit,last,Nat.cast_succ,show (n:ℚ)-((n:ℚ)+1)=-1 by ring,minus_one]
      by_cases z : f=0 <;> simp [z]
  simp only [fixedPoly,count,Polynomial.eval_finsetSum,Nat.cast_sum,← Finset.sum_sub_distrib]
  rw [sum_congr rfl each]
  by_cases z : f=0
  · simp [z,extreme]
  · simp [z]

end KaprekarBoundaryKernel
