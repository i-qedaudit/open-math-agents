import KaprekarImageFormula
import Mathlib.RingTheory.Polynomial.HilbertPoly

/-! The polynomial after half-width two, its leading coefficient, and the full generating series. -/
namespace KaprekarImagePolynomial
open KaprekarImageWords KaprekarImageCodes KaprekarImageFormula Polynomial

private noncomputable def tail (b : ℕ) : Polynomial ℚ :=
  C ((1+rank b : ℕ) : ℚ) + ∑ j ∈ Finset.range (half b),
    C ((2*(half b-(j+1)) : ℕ) : ℚ) * preHilbertPoly ℚ (rank b-(j+1)) 2

noncomputable def poly (b : ℕ) : Polynomial ℚ :=
  C (half b : ℚ)*preHilbertPoly ℚ (rank b) 2 + tail b

theorem poly_value (b m : ℕ) (enough : 2 ≤ m) : (poly b).eval (m : ℚ) = (formula b m : ℚ) := by
  have one : 1 ≤ m := by omega
  simp only [poly,tail,eval_add,eval_finsetSum,eval_mul,eval_C,preHilbertPoly_eq_choose_sub_add ℚ _ enough,
    formula,if_pos enough,if_pos one,Nat.sub_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_one]
  ring

private theorem tail_small {b : ℕ} (hb : 2≤b) : (tail b).natDegree < rank b := by
  have pos : 0<rank b := by unfold rank; omega
  have lim : (tail b).natDegree ≤ rank b-1 := by
    unfold tail
    apply natDegree_add_le_of_degree_le
    · rw [natDegree_C]; exact Nat.zero_le _
    · apply natDegree_sum_le_of_forall_le
      intro j _
      apply (natDegree_C_mul_le ..).trans
      rw [natDegree_preHilbertPoly]
      omega
  omega

theorem degree_and_leading {b : ℕ} (hb : 2≤b) :
    (poly b).natDegree=rank b ∧ (poly b).leadingCoeff=(half b : ℚ)/(rank b).factorial := by
  have pos : 0<half b := by unfold half; omega
  have nz : (half b : ℚ)≠0 := by exact_mod_cast pos.ne'
  have eq : (C (half b : ℚ)*preHilbertPoly ℚ (rank b) 2).natDegree=rank b := by
    rw [natDegree_C_mul nz,natDegree_preHilbertPoly]
  have small := (tail_small hb).trans_eq eq.symm
  simp only [poly,natDegree_add_eq_left_of_natDegree_lt small,eq,leadingCoeff_add_of_degree_lt' (degree_lt_degree small),
    leadingCoeff_mul,leadingCoeff_C,leadingCoeff_preHilbertPoly,div_eq_mul_inv, and_self]

private noncomputable def term (offset dimension : ℕ) : PowerSeries ℚ :=
  PowerSeries.X ^ offset * (PowerSeries.invOneSubPow ℚ (dimension+1) : PowerSeries ℚ)

private theorem term_coeff (h d m : ℕ) :
    (term h d).coeff m = if h ≤ m then ((m-h+d).choose d : ℚ) else 0 := by
  simp only [term,PowerSeries.coeff_X_pow_mul',PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk]
  rw [Nat.add_comm d]

noncomputable def series (b : ℕ) : PowerSeries ℚ :=
  term 0 0 + PowerSeries.C (rank b : ℚ)*term 1 0 +
    (PowerSeries.C (half b : ℚ)*term 2 (rank b) + ∑ j ∈ Finset.range (half b),
      PowerSeries.C ((2*(half b-(j+1)) : ℕ) : ℚ)*term 2 (rank b-(j+1)))

theorem series_coeff (b m : ℕ) : (series b).coeff m=(formula b m : ℚ) := by
  simp only [series,map_add,map_sum,PowerSeries.coeff_C_mul,term_coeff,formula,Nat.sub_zero,
    Nat.zero_le,if_true,Nat.add_zero,Nat.choose_zero_right,Nat.cast_one]
  by_cases one : 1 ≤ m <;> by_cases enough : 2 ≤ m <;>
    simp [one,enough]

theorem series_counts {b : ℕ} (hb : 2≤b) (pad : Bool) (m : ℕ) :
    (series b).coeff m=((wordImage b pad (2*m)).ncard : ℚ) := by
  rw [series_coeff,exhaustive_formula hb,show 2*m/2=m by omega]

end KaprekarImagePolynomial
