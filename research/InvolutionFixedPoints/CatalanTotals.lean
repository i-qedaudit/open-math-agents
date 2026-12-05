import TreeSeries

/-! Exact total of the exponent in the constant and first-order terms of a
primitive fixed-point skeleton. The Catalan family is enumerated by size. -/

namespace CatalanTotals
noncomputable section
open PowerSeries TreeSeries

def gap := 1-2*X*catSeries

theorem derivative_equation : derivative ℚ catSeries =
    catSeries^2 + 2*X*catSeries*derivative ℚ catSeries := by
  have h := congrArg (derivative ℚ) catalan_equation
  simp only [map_add,derivative_one,Derivation.leibniz,derivative_X,zero_add,smul_eq_mul] at h
  linear_combination h

theorem gap_inverse : gap*marked = 1 := by
  unfold gap marked
  linear_combination catalan_equation + X*derivative_equation

theorem gap_square : gap^2 = 1-4*X := by
  unfold gap
  linear_combination -4*X*catalan_equation

theorem odd_closed : 2*series oddWt = marked-1 := by
  rw [odd_equation]
  have h := gap_inverse
  unfold gap at h
  linear_combination -h

theorem height_closed : 2*series heightWt = marked^2-marked := by
  have hh : gap*series heightWt = series oddWt := by
    unfold gap; rw [odd_equation]; linear_combination height_equation
  linear_combination 2*marked*hh + marked*odd_closed - 2*series heightWt*gap_inverse

theorem aggregate : 2*(series heightWt+3*series oddWt) = marked^2+2*marked-3 := by
  linear_combination height_closed + 3*odd_closed

theorem square_recurrence :
    marked^2 = 1+X*(C (4:ℚ)*marked^2) := by
  have h : (1-4*X)*marked^2 = 1 := by
    rw [← gap_square,← mul_pow,gap_inverse,one_pow]
  rw [map_ofNat (PowerSeries.C (R:=ℚ)) 4]
  linear_combination h

theorem square_coeff (n : ℕ) : coeff n (marked^2) = (4:ℚ)^n := by
  induction n with
  | zero =>
    have h := congrArg (coeff (R:=ℚ) 0) square_recurrence
    simpa using h
  | succ n ih =>
    have h := congrArg (coeff (R:=ℚ) (n+1)) square_recurrence
    rw [map_add,coeff_succ_X_mul,coeff_C_mul,ih] at h
    simpa [coeff_one,pow_succ,mul_comm] using h

theorem marked_coeff (n : ℕ) : coeff n marked = ((n:ℚ)+1)*catalan n := by
  rw [marked,← size_series,map_add,cat_coeff,size_coeff]
  ring

theorem total_exponent (k : ℕ) :
    2*(coeff (k+1) (series heightWt) + 3*coeff (k+1) (series oddWt)) =
      (4:ℚ)^(k+1)+2*(k+2)*catalan (k+1) := by
  have h := congrArg (coeff (R:=ℚ) (k+1)) aggregate
  have c2 : (2:ℚ⟦X⟧) = C (2:ℚ) := (map_ofNat _ 2).symm
  have c3 : (3:ℚ⟦X⟧) = C (3:ℚ) := (map_ofNat _ 3).symm
  simp only [c2,c3,coeff_C_mul,map_add,map_sub,coeff_C,Nat.succ_ne_zero,if_false,sub_zero,
    square_coeff,marked_coeff] at h
  push_cast at h
  linear_combination h

theorem second_weight (k : ℕ) :
    (k+2)*catalan (k+1) - (coeff (k+1) (series heightWt)+3*coeff (k+1) (series oddWt)) =
      -((4:ℚ)^(k+1))/2 := by
  linear_combination -(1/2:ℚ)*total_exponent k

end
end CatalanTotals
