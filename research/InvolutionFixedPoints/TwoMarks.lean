import CatalanTotals
import DyckContraction

/-! The exact two-fixed-point complement after the specialization y=1. -/

namespace TwoMarks
noncomputable section
open PowerSeries TreeSeries CatalanTotals DyckContraction

theorem two_falls {R : Type*} [CommSemiring R] (w : ℕ → R) :
    run (step w) spike 4 0 = w 1^2+w 1*w 2 := by
  simp [run,step,spike]; ring

theorem cat_marked : catSeries*(1+marked) = 2*marked := by
  have h : catSeries*(1+gap) = 2 := by
    unfold gap
    linear_combination 2*catalan_equation
  linear_combination marked*h-catSeries*gap_inverse

theorem gap_derivative : derivative ℚ gap = -2*marked := by
  have h := congrArg (derivative ℚ) gap_square
  rw [pow_two] at h
  have d4 : derivative ℚ (4:ℚ⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R:=ℚ)) 4,derivative_C]
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,derivative_one,derivative_X,
    d4,mul_one,mul_zero,add_zero] at h
  have nz : (2:ℚ⟦X⟧) ≠ 0 := by
    intro hn
    have h2 : (2:ℚ) = 0 := PowerSeries.C_injective (by
      rwa [map_ofNat (PowerSeries.C (R:=ℚ)) 2,map_zero])
    norm_num at h2
  apply mul_left_cancel₀ nz
  linear_combination marked*h-2*derivative ℚ gap*gap_inverse

theorem marked_derivative : derivative ℚ marked = 2*marked^3 := by
  have h := congrArg (derivative ℚ) gap_inverse
  simp only [Derivation.leibniz,smul_eq_mul,derivative_one,gap_derivative] at h
  linear_combination marked*h-derivative ℚ marked*gap_inverse

theorem cube_relation : marked^3 = marked+X*(C (2:ℚ)*derivative ℚ marked) := by
  have h := square_recurrence
  rw [map_ofNat (PowerSeries.C (R:=ℚ)) 4] at h
  rw [map_ofNat (PowerSeries.C (R:=ℚ)) 2,marked_derivative]
  linear_combination marked*h

theorem cube_coeff (m : ℕ) : coeff m (marked^3) =
    (2*(m:ℚ)+1)*((m:ℚ)+1)*catalan m := by
  have h := congrArg (coeff (R:=ℚ) m) cube_relation
  cases m with
  | zero =>
    rw [map_add,coeff_zero_X_mul,add_zero,marked_coeff] at h
    simpa using h
  | succ n =>
    rw [map_add,coeff_succ_X_mul,coeff_C_mul,coeff_derivative,marked_coeff] at h
    push_cast at h ⊢
    linear_combination h

theorem complement_series :
    marked^3-(catSeries*marked^2+(catSeries-1)^2*marked^3) =
      2*marked^2-6*marked+3*catSeries+catSeries^2 := by
  linear_combination (marked-3-catSeries*(marked^2-marked+1))*cat_marked

theorem cat_square_coeff (m : ℕ) : coeff m (catSeries^2) = (catalan (m+1) : ℚ) := by
  have h := congrArg (coeff (R:=ℚ) (m+1)) catalan_equation
  simpa [coeff_succ_X_mul,coeff_one,cat_coeff,pow_two] using h.symm

theorem two_mark_count (m : ℕ) :
    coeff m (marked^3-(catSeries*marked^2+(catSeries-1)^2*marked^3)) =
      2*(4:ℚ)^m-6*(m.centralBinom:ℚ)+3*catalan m+catalan (m+1) := by
  have c2 : (2:ℚ⟦X⟧) = C (2:ℚ) := (map_ofNat _ 2).symm
  have c3 : (3:ℚ⟦X⟧) = C (3:ℚ) := (map_ofNat _ 3).symm
  have c6 : (6:ℚ⟦X⟧) = C (6:ℚ) := (map_ofNat _ 6).symm
  rw [complement_series,c2,c3,c6,map_add,map_add,map_sub,coeff_C_mul,coeff_C_mul,
    coeff_C_mul,square_coeff,marked_coeff,cat_coeff,cat_square_coeff]
  have hc : ((m:ℚ)+1)*catalan m = m.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom m
  rw [hc]

end
end TwoMarks
