import KaprekarStabilityEvaluation

/-! The singleton discrepancy at half-width one counts enabled windows without free labels. -/
namespace KaprekarStabilitySingleton
open Finset Polynomial KaprekarMomentPolynomial KaprekarMultiplicityKernels KaprekarMomentImages
open KaprekarImageCodes KaprekarLevelGeometry KaprekarLevelWindows KaprekarLevelPolynomial
open KaprekarMomentTerms KaprekarMomentWindows KaprekarLevelBags KaprekarBoundaryWidth KaprekarLevelFormula
open KaprekarBoundaryKernel KaprekarBoundaryExtremes

theorem tuples_zero (a : ℕ) : tuples a 0=∅ := by
  ext xs
  simp only [mem_tuples,notMem_empty,iff_false]
  rintro ⟨_,pos,e⟩
  have := List.prod_pos pos
  omega

theorem tuples_unit (a : ℕ) : tuples a 1={List.replicate a 1} := by
  ext xs
  rw [mem_tuples,Finset.mem_singleton]
  constructor
  · rintro ⟨len,_,p⟩; exact len ▸ ones_of_prod_one xs p
  · rintro rfl
    simp

def marker (b a d : ℕ) (c : Term) : ℕ :=
  if enabled b a d c ∧ free b a d c=0 then 1 else 0

private theorem zero_value (b a d : ℕ) (c : Term) :
    (windowPoly b a d c 0).eval (-1:ℚ)=0 := by
  by_cases e : enabled b a d c <;> simp [windowPoly,e,fixedPoly,tuples_zero]

private theorem one_value (b a d : ℕ) (c : Term) :
    (windowPoly b a d c 1).eval (-1:ℚ)=(marker b a d c:ℚ) := by
  by_cases e : enabled b a d c
  · simp [windowPoly,e,fixedPoly,tuples_unit,excess,minus_one,marker]
  · simp [windowPoly,e,marker]

def singleError (b : ℕ) : ℤ := ∑ a∈Icc 1 (half b), ∑ d∈Icc 1 (half b),
  ((marker b a d broad:ℤ)-marker b a d low-marker b a d high+marker b a d both)

theorem first_width (b : ℕ) : atWidth b 1 1-(formula b 1 1:ℚ)=(singleError b:ℚ) := by
  have pair (a d : ℕ) : (familyPoly b a d 1).eval (-1:ℚ)=
      (marker b a d broad:ℚ)-marker b a d low-marker b a d high+marker b a d both := by
    simp [familyPoly,combine,zero_value,one_value]
    ring
  rw [atWidth,Nat.cast_one,show (1:ℚ)-2=-1 by norm_num]
  simp only [levelPoly,formula,le_refl,if_true,show ¬2≤1 by decide,if_false,add_zero,eval_add,eval_C,
    eval_finsetSum,pair,Nat.cast_add,Int.cast_add,Int.cast_natCast,add_sub_cancel_left,
    singleError,Int.cast_sum,Int.cast_sub]

theorem broad_mark {b a d : ℕ} (hb : 2≤b) (pa : 1≤a) (ah : a≤half b) (dh : d≤half b) :
    marker b a d broad=if rank b=half b ∧ a=d+1 then 1 else 0 := by
  have en : enabled b a d broad := by simp [enabled,broad]
  simp only [marker,en,true_and,(broad_dims hb ah dh).2]
  unfold half rank at *; split_ifs <;> omega

theorem low_mark {b a d : ℕ} (hb : 4≤b) (pa : 1≤a) (ah : a≤half b) (pd : 1≤d) :
    marker b a d low=(if a=d ∧ a<half b then 1 else 0)+(if a=d+1 ∧ a<half b then 1 else 0) := by
  have en : enabled b a d low ↔ a<b-a ∧ d≤a := by simp [enabled,low]
  simp only [marker,en,free,axes_eq (by omega : 2≤b)]
  unfold width stop start lower low half rank at *
  simp only [Bool.false_eq_true,if_false,if_true] at *
  split_ifs <;> omega

theorem high_mark {b a d : ℕ} (hb : 2≤b) (pa : 1≤a) : marker b a d high=0 := by
  by_cases en : enabled b a d high
  · have ad := en.2 rfl
    rw [marker,if_neg]
    intro h; rw [(high_dims hb pa en).2] at h; omega
  · simp [marker,en]

theorem both_mark (b a d : ℕ) :
    marker b a d both=if a=d ∧ a<rank b then 1 else 0 := by
  have eq : (enabled b a d both ∧ free b a d both=0) ↔ a=d ∧ a<rank b := by
    rw [intersection_empty]
    simp [enabled,both,rank]; omega
  simp only [marker,eq]

end KaprekarStabilitySingleton
