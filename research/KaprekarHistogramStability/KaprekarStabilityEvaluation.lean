import KaprekarBoundaryWidth

/-! A rational evaluator and uniqueness of the eventual polynomial at early widths. -/
namespace KaprekarStabilityEvaluation
open Finset Polynomial KaprekarMomentPolynomial KaprekarMultiplicityKernels KaprekarMomentImages
open KaprekarImageCodes KaprekarLevelGeometry KaprekarLevelWindows KaprekarLevelPolynomial
open KaprekarMomentTerms KaprekarMomentWindows KaprekarLevelBags KaprekarBoundaryWidth KaprekarLevelFormula

def binomialValue (f : ℕ) (x : ℚ) := (∏ i∈range f,(x+f-i)) / (f.factorial:ℚ)

theorem choose_value (f : ℕ) (x : ℚ) : (choosePoly f f).eval x=binomialValue f x := by
  simp [choosePoly,binomialValue,descPochhammer_eval_eq_prod_range,div_eq_inv_mul]

def kernelValue (a f v : ℕ) (x : ℚ) :=
  ∑ xs∈tuples a v,binomialValue f (x-excess xs)

def numericWindow (b a d : ℕ) (x : ℚ) (c : Term) (j : ℕ) :=
  if enabled b a d c then kernelValue (axes b a d c) (free b a d c) j x else 0

def evaluated (b v : ℕ) (x : ℚ) :=
  ((hit v 1+singleSum b (hit v):ℕ):ℚ)+
    ∑ a∈Icc 1 (half b), ∑ d∈Icc 1 (half b), combine (numericWindow b a d x) v

theorem eval_width (b v m : ℕ) : atWidth b v m=evaluated b v ((m:ℚ)-2) := by
  have win (a d : ℕ) (c : Term) (j : ℕ) (x : ℚ) :
      (windowPoly b a d c j).eval x=numericWindow b a d x c j := by
    by_cases ok : enabled b a d c <;>
      simp [windowPoly,numericWindow,ok,fixedPoly,kernelValue,Polynomial.eval_finsetSum,choose_value]
  simp only [atWidth,levelPoly,evaluated,familyPoly,combine,eval_add,eval_sub,eval_C,Polynomial.eval_finsetSum,win]

theorem extrapolate {b v t : ℕ} (hv : 1≤v) (q : ℚ[X])
    (e : ∀ m, t≤ m → q.eval (m:ℚ)=(formula b m v:ℚ)) (m : ℕ) :
    atWidth b v m=q.eval (m:ℚ) := by
  let p := (levelPoly b v).comp (X-C 2)
  let f := fun n : ℕ => ((n+max t (v+1):ℕ):ℚ)
  have inj : Function.Injective f := by
    intro i j eq
    have h : i+max t (v+1)=j+max t (v+1) := Nat.cast_injective eq
    omega
  have eq : p=q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective inj).mono
    rintro x ⟨n,rfl⟩
    change p.eval (f n)=q.eval (f n)
    change p.eval ((n+max t (v+1):ℕ):ℚ)=q.eval ((n+max t (v+1):ℕ):ℚ)
    simp only [p,eval_comp,eval_sub,eval_X,eval_C]
    exact (stable b hv (by omega)).trans (e _ (by omega)).symm
  have pt := congrArg (Polynomial.eval (m:ℚ)) eq
  simpa only [p,eval_comp,eval_sub,eval_X,eval_C,atWidth] using pt

end KaprekarStabilityEvaluation
