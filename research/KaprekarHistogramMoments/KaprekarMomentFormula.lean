import KaprekarMomentWindows
import KaprekarMomentImages
import KaprekarMomentPolynomial

/-! An explicit binomial formula for all moments and a rational polynomial from half-width two. -/
namespace KaprekarMomentFormula
open Finset Polynomial KaprekarImageCodes KaprekarFiberSizes KaprekarFiberFactors KaprekarFiberEndpoints
open KaprekarSlotCounts KaprekarMomentImages KaprekarMomentTerms KaprekarMomentWindows KaprekarMomentBasis
open KaprekarMomentPolynomial

def family (b a d n k : ℕ) := ((terms k).map (termValue b a d n)).sum

theorem pair_formula {b a d : ℕ} (pa : 1≤a) (ah : a≤half b) (pd : 1≤d) (dh : d≤half b)
    (m k : ℕ) : pairSum b m k a d=family b a d (m-2) k := by
  let pwr (p : Multiset ℕ) := product p (max (a-1) d) (interior b)
  let fn (p : Multiset ℕ) := monomial (pwr p) (lowExtra b a d p) (highExtra b a d p)
  let s := choices (lower a d) (rank b-lower a d) (m-2)
  have lr : lower a d≤rank b := by unfold lower rank half at *; omega
  have value (p : Multiset ℕ) (hp : p∈s) : weight b (.many a d p)^k=((terms k).map (fn p)).sum := by
    have rng := ((mem_choices ..).mp hp).1
    have lo : lowExtra b a d p≤1 := by unfold lowExtra; split <;> decide
    have hi : highExtra b a d p≤1 := by unfold highExtra; split <;> decide
    rw [many_weight pa ah pd dh (fun j hj => by have := rng j hj; exact ⟨this.1,by omega⟩)]
    exact (expanded (pwr p) _ _ k lo hi).symm
  change (∑ p∈s, weight b (.many a d p)^k)=_
  rw [sum_congr rfl value,commute]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  exact sum_monomial pd lr c (m-2)

def formula (b m k : ℕ) :=
  1 + (if 1 ≤ m then soloSum b k else 0) + if 2 ≤ m then
    ∑ a∈Icc 1 (half b), ∑ d∈Icc 1 (half b), family b a d (m-2) k else 0

theorem exact_moment {b : ℕ} (hb : 2≤b) (pad : Bool) (w k : ℕ) :
    moment hb pad w k=formula b (w/2) k := by
  rw [by_codes hb pad,formula]
  by_cases h : 2≤w/2
  · simp only [h,if_true]
    congr 1
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro d hd
    obtain ⟨pa,ah⟩ := mem_Icc.mp ha
    obtain ⟨pd,dh⟩ := mem_Icc.mp hd
    exact pair_formula pa ah pd dh _ _
  · simp [h]

noncomputable def termPoly (b a d : ℕ) (c : Term) : ℚ[X] :=
  if enabled b a d c then poly (exponents b a d c) 0 0 else 0

noncomputable def familyPoly (b a d k : ℕ) : ℚ[X] := ((terms k).map (termPoly b a d)).sum

noncomputable def momentPoly (b k : ℕ) : ℚ[X] :=
  C ((1+soloSum b k : ℕ) : ℚ) + ∑ a∈Icc 1 (half b), ∑ d∈Icc 1 (half b), familyPoly b a d k

private theorem eval_list {α : Type*} (s : List α) (f : α → ℚ[X]) (g : α → ℕ) (n : ℕ)
  (h : ∀ c, (f c).eval (n : ℚ)=(g c : ℚ)) :
    (s.map f).sum.eval (n : ℚ)=((s.map g).sum : ℚ) := by
  induction s with
  | nil => simp
  | cons a s ih => simp [h,ih]

theorem family_value (b a d k n : ℕ) :
    (familyPoly b a d k).eval (n:ℚ)=(family b a d n k:ℚ) := by
  apply eval_list
  intro c
  by_cases ok : enabled b a d c <;> simp [termPoly,termValue,ok,poly_eval]

theorem polynomial_value (b k n : ℕ) :
    (momentPoly b k).eval (n : ℚ)=(formula b (n+2) k : ℚ) := by
  simp [momentPoly,formula,Polynomial.eval_finsetSum,family_value]

theorem actual_polynomial {b : ℕ} (hb : 2≤b) (pad : Bool) {w : ℕ} (hw : 2≤w/2) (k : ℕ) :
    (moment hb pad w k : ℚ)=(momentPoly b k).eval ((w/2-2 : ℕ) : ℚ) := by
  rw [exact_moment,polynomial_value,show w/2-2+2=w/2 by omega]

end KaprekarMomentFormula
