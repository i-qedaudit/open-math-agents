import KaprekarBoundaryExtremes

/-! The penultimate possible factorization excess occurs only for product four. -/
namespace KaprekarStabilityPenultimate
open Finset Polynomial KaprekarMomentPolynomial KaprekarMultiplicityKernels
open KaprekarBoundaryKernel KaprekarBoundaryExtremes

theorem next_excess (xs : List ℕ) (pos : ∀ d∈xs,0<d) (tight : excess xs+2=xs.prod) :
    xs.prod=4 := by
  induction xs with
  | nil => simp [excess] at tight
  | cons x xs ih =>
    have ps (y : ℕ) (h : y∈xs) := pos y (List.mem_cons_of_mem x h)
    have xp := pos x List.mem_cons_self
    change x-1+excess xs+2=x*xs.prod at tight
    by_cases one : x=1
    · subst x; simp at tight ⊢; exact ih ps tight
    · have bound := excess_bound ps
      by_cases single : xs.prod=1
      · rw [single,mul_one] at tight
        omega
      · obtain ⟨i,xi⟩ : ∃ i,x=i+2 := ⟨x-2,by omega⟩
        obtain ⟨j,pj⟩ : ∃ j,xs.prod=j+2 := ⟨xs.prod-2,by omega⟩
        rw [xi,pj,show i+2-1=i+1 by omega] at tight
        rw [pj] at bound
        rw [List.prod_cons,xi,pj]
        nlinarith [Nat.zero_le (i*j)]

def edgeWeight (f : ℕ) : ℤ := if f=0 then 1 else if f=1 then -1 else 0

theorem minus_two (f : ℕ) : (choosePoly f f).eval (-2:ℚ)=(edgeWeight f:ℚ) := by
  cases f with
  | zero => simp [choosePoly,edgeWeight]
  | succ k =>
    cases k with
    | zero => norm_num [choosePoly,edgeWeight,descPochhammer_succ_left]
    | succ k =>
      simp only [choosePoly,eval_mul,eval_C,eval_comp,eval_add,eval_X,Nat.cast_succ]
      rw [show (-2:ℚ)+((k:ℚ)+1+1)=k by ring,
        descPochhammer_eval_coe_nat_of_lt (show k<k+1+1 by omega),mul_zero]
      simp [edgeWeight]

theorem second_omission (a f n : ℕ) (hn : 2≤n) :
    (fixedPoly a f (n+3)).eval (n:ℚ)-(count a f n (n+3):ℚ)=(a:ℚ)*(edgeWeight f:ℚ) := by
  have each (xs : List ℕ) (hx : xs∈tuples a (n+3)) :
      ((choosePoly f f).comp (X-C (excess xs:ℚ))).eval (n:ℚ)-
      ((if excess xs≤n then (n-excess xs+f).choose f else 0:ℕ):ℚ)=
        if excess xs+1=n+3 then (edgeWeight f:ℚ) else 0 := by
    obtain ⟨_,pos,eq⟩ := (mem_tuples ..).mp hx
    have bound := excess_bound pos
    rw [eval_comp,eval_sub,eval_X,eval_C]
    by_cases fit : excess xs≤n
    · have ne : excess xs+1≠n+3 := by omega
      rw [if_pos fit,← Nat.cast_sub fit,choose_eval,sub_self,if_neg ne]
    · have last : excess xs=n+2 := by
        by_contra! h
        have p := next_excess xs pos (by omega)
        omega
      rw [if_neg fit,last,Nat.cast_add,Nat.cast_ofNat,show (n:ℚ)-((n:ℚ)+2)=-2 by ring,minus_two]
      simp
  simp only [fixedPoly,count,Polynomial.eval_finsetSum,Nat.cast_sum,← Finset.sum_sub_distrib]
  rw [sum_congr rfl each,← Finset.sum_filter]
  change (∑ _xs∈extreme a (n+3),(edgeWeight f:ℚ))=_
  rw [classify (by omega),Finset.sum_const,nsmul_eq_mul,spike_count (by omega)]

end KaprekarStabilityPenultimate
