import KaprekarBoundaryExtremes
import KaprekarLevelPolynomial

/-! An exact expression, uniform in the prescribed multiplicity, for the first boundary discrepancy. -/
namespace KaprekarBoundaryFormula
open Finset Polynomial KaprekarMomentTerms KaprekarMomentWindows KaprekarLevelGeometry
open KaprekarLevelPolynomial KaprekarLevelWindows KaprekarLevelFormula KaprekarImageCodes

def deficit (b a d : ℕ) (c : Term) : ℕ :=
  if enabled b a d c ∧ free b a d c=0 then axes b a d c else 0

theorem window_defect {v : ℕ} (hv : 2≤v) (b a d : ℕ) (c : Term) :
    (windowPoly b a d c v).eval ((v-2:ℕ):ℚ) - (windowCount b a d (v-2) c v:ℚ) =
    (deficit b a d c:ℚ) := by
  by_cases ok : enabled b a d c
  · rw [windowPoly,windowCount,deficit,if_pos ok,if_pos ok,KaprekarBoundaryExtremes.defect hv]
    by_cases z : free b a d c=0 <;> simp [ok,z]
  · simp [windowPoly,windowCount,deficit,ok]

theorem family_defect {b a d v : ℕ} (hb : 2≤b) (pa : 1≤a) (hv : 2≤v) :
    (familyPoly b a d v).eval ((v-2:ℕ):ℚ)-(family b a d (v-2) v:ℚ)=
      (deficit b a d broad:ℚ)-(deficit b a d low:ℚ) := by
  have h : deficit b a d high=0 := by
    by_cases ok : enabled b a d high <;> simp [deficit,ok,fun p => (high_dims hb pa p).1]
  have both0 : deficit b a d both=0 := by
    have ax : axes b a d both=0 := by
      rw [axes_eq hb]; simp [start,stop,both]
    simp [deficit,ax]
  have p := window_defect hv b a d
  have bp := p broad
  have lp := p low
  have up := p high
  have jp := p both
  rw [h,Nat.cast_zero] at up
  rw [both0,Nat.cast_zero] at jp
  simp only [familyPoly,family,combine,eval_add,eval_sub,Int.cast_add,Int.cast_sub,Int.cast_natCast,
    window_eval (show v-1≤v-2+1 by omega),window_eval (show v-2≤v-2+1 by omega)]
  linarith

def errorSum (b : ℕ) : ℤ := ∑ a∈Icc 1 (half b), ∑ d∈Icc 1 (half b),
  ((deficit b a d broad:ℤ)-(deficit b a d low:ℤ))

theorem boundary {b v : ℕ} (hb : 2≤b) (hv : 2≤v) :
    (levelPoly b v).eval ((v-2:ℕ):ℚ) - (formula b v v:ℚ) = (errorSum b:ℚ) := by
  rw [levelPoly,formula,if_pos (by omega : 1≤v),if_pos hv,eval_add,eval_C,Polynomial.eval_finsetSum]
  simp only [Nat.cast_add,Int.cast_add,Int.cast_natCast,Int.cast_sum,errorSum,Int.cast_sub,
    Polynomial.eval_finsetSum,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro d _
  exact family_defect hb (mem_Icc.mp ha).1 hv

end KaprekarBoundaryFormula
