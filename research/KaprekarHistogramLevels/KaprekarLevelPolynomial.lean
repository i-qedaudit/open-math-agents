import KaprekarLevelFormula

/-! A single rational polynomial for each base and prescribed positive size. -/
namespace KaprekarLevelPolynomial
open Polynomial Finset KaprekarLevelFormula KaprekarLevelGeometry KaprekarLevelWindows
open KaprekarMomentTerms KaprekarMomentWindows KaprekarMultiplicityKernels KaprekarMomentImages
open KaprekarLevelBags KaprekarImageCodes KaprekarFiberSpectrum

noncomputable def windowPoly (b a d : ℕ) (c : Term) (v : ℕ) : ℚ[X] :=
  if enabled b a d c then fixedPoly (axes b a d c) (free b a d c) v else 0

noncomputable def familyPoly (b a d v : ℕ) : ℚ[X] := combine (windowPoly b a d) v

noncomputable def levelPoly (b v : ℕ) : ℚ[X] :=
  C ((hit v 1+singleSum b (hit v):ℕ):ℚ) +
    ∑ a∈Icc 1 (half b), ∑ d∈Icc 1 (half b), familyPoly b a d v

theorem window_eval {v n : ℕ} (fit : v≤n+1) (b a d : ℕ) (c : Term) :
    (windowPoly b a d c v).eval (n:ℚ)=(windowCount b a d n c v:ℚ) := by
  by_cases en : enabled b a d c <;> simp [windowPoly,windowCount,en,polynomial_count fit]

theorem polynomial_value {n v : ℕ} (fit : v≤n+1) (b : ℕ) :
    (levelPoly b v).eval (n:ℚ)=(formula b (n+2) v:ℚ) := by
  have eq (a d : ℕ) : (familyPoly b a d v).eval (n:ℚ)=(family b a d n v:ℚ) := by
    simp [familyPoly,family,combine,window_eval fit,window_eval (show v-1≤n+1 by omega),
      window_eval (show v-2≤n+1 by omega)]
  simp [levelPoly,formula,Polynomial.eval_finsetSum,eq]

theorem actual_polynomial {b v w : ℕ} (hb : 2≤b) (pad : Bool) (hw : 2≤w/2)
    (stable : v+1≤w/2) : ((level b pad w v).ncard:ℚ)=(levelPoly b v).eval ((w/2-2:ℕ):ℚ) := by
  rw [polynomial_value (by omega : v≤w/2-2+1),show w/2-2+2=w/2 by omega]
  exact_mod_cast exact_level hb pad w v

end KaprekarLevelPolynomial
