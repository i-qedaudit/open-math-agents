import DerivativeTerms
import ChronologicalPoints
import PrimePowerResult

/-! Identify the integer with the signed nested derivatives of the published Wronskian formula. -/

namespace Wronskian
open Finset
variable {R : Type*} [CommRing R]

theorem pastPowers_zip (ts : List R) (js : List ℕ) :
    pastPowers ts js = ((suffixPoints ts).tail.zipWith (·^·) js).prod := by
  induction ts generalizing js with
  | nil => cases js <;> rfl
  | cons t ts ih =>
    cases js with
    | nil => simp [pastPowers, suffixPoints]
    | cons j js =>
      change ts.sum^j * pastPowers ts js = ((suffixPoints ts).zipWith (·^·) (j::js)).prod
      conv_rhs => rw [suffixPoints_head ts]
      rw [ih]
      rfl

theorem power_term_zip (ts : List R) (js : List ℕ) (d : ℕ) :
    translatedTerm ts js (Polynomial.X^d) = ((suffixPoints ts).zipWith (·^·) (d::js)).prod := by
  conv_rhs => rw [suffixPoints_head ts]
  simp [translatedTerm, evalZ, Polynomial.eval₂_pow, pastPowers_zip]

theorem power_term_product (m : ℕ) (d : Fin (m+1) → ℕ) :
    translatedTerm (coordinateList ℤ m) (List.ofFn (fun i : Fin m => d i.succ)) (Polynomial.X^(d 0)) =
      ∏ i, (suffixCoordinate m i)^(d i) := by
  rw [power_term_zip, ← List.ofFn_succ (f := d), ← suffixCoordinate_list m, zip_powers]

def backwardDegrees {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) (i : Fin (m+1)) : ℕ := (σ i.rev).val

theorem full_as_alternant (m : ℕ) : fullPolynomial ℤ m =
    ∑ σ : Equiv.Perm (Fin (m+1)), MvPolynomial.C (Equiv.Perm.sign σ : ℤ) *
      translatedTerm (coordinateList ℤ m) (List.ofFn (fun i : Fin m => backwardDegrees σ i.succ))
        (Polynomial.X^(backwardDegrees σ 0)) := by
  rw [← chronological_det, ← Matrix.det_transpose, Matrix.det_apply]
  apply sum_congr rfl
  intro σ _
  rw [power_term_product, Units.smul_def, zsmul_eq_mul]
  congr 1
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, backwardDegrees]
  have he := Equiv.prod_comp Fin.revPerm (fun i : Fin (m+1) => suffixCoordinate m i ^ (σ i.rev).val)
  simpa using he

/-- Each term starts with the innermost monomial. Successive entries to its left multiply an
ordinary iterated derivative by the corresponding monomial. The full sum uses permutation signs. -/
noncomputable def nestedAlternant (n m : ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin (m+1)), (Equiv.Perm.sign σ : ℤ) *
    (composeTerm n (List.ofFn (fun i : Fin m => backwardDegrees σ i.succ))
      (Polynomial.X^(backwardDegrees σ 0))).eval 0

theorem term_of_length (n m : ℕ) (js : List ℕ) (h : js.length = m) (f : ZPoly) :
    (n.factorial : ℤ)^m * MvPolynomial.coeff (uniform n) (translatedTerm (coordinateList ℤ m) js f) =
      (composeTerm n js f).eval 0 := by
  subst m
  exact translated_derivatives _ _ _

theorem alternant_coefficient (n m : ℕ) : (n.factorial : ℤ)^m *
    (fullPolynomial ℤ m).coeff (uniform n) = nestedAlternant n m := by
  rw [full_as_alternant, MvPolynomial.coeff_sum, mul_sum, nestedAlternant]
  apply sum_congr rfl
  intro σ _
  rw [MvPolynomial.coeff_C_mul, mul_left_comm]
  rw [term_of_length _ _ _ List.length_ofFn]

theorem operator_identity (n : ℕ) (hn : 0 < n) :
    (superfactorial (2*n) : ℤ) * (constant n : ℤ) = nestedAlternant n (2*n-1) := by
  rw [← alternant_coefficient]
  change _ = (n.factorial : ℤ)^(2*n-1)*integerCoefficient n
  rw [← naturalCoefficient_eq]
  exact_mod_cast constant_spec n hn

noncomputable def monomialWronskian (m : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin (m+1) =>
    (Polynomial.derivative^[i.val] (Polynomial.X^j.val : ZPoly)).eval 0).det

theorem monomialWronskian_eq (m : ℕ) : monomialWronskian m = (superfactorial (m+1) : ℤ) := by
  have he : (Matrix.of fun i j : Fin (m+1) =>
      (Polynomial.derivative^[i.val] (Polynomial.X^j.val : ZPoly)).eval 0) =
      Matrix.diagonal (fun i : Fin (m+1) => (i.val.factorial : ℤ)) := by
    ext i j
    rw [Matrix.of_apply, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative,
      Nat.zero_add, Nat.descFactorial_self, Polynomial.coeff_X_pow]
    by_cases h : i=j
    · subst j; simp
    · have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
      simp [h, hn]
  rw [monomialWronskian, he, Matrix.det_diagonal, superfactorial, Nat.cast_prod,
    Fin.prod_univ_eq_prod_range (fun j => (j.factorial : ℤ))]

/-- The original monomial evaluation divided by the Wronskian of 1, x, ..., x^(2n-1). -/
noncomputable def operatorConstant (n : ℕ) : ℤ :=
  nestedAlternant n (2*n-1) / monomialWronskian (2*n-1)

theorem operatorConstant_eq (n : ℕ) (hn : 0 < n) : operatorConstant n = constant n := by
  rw [operatorConstant, monomialWronskian_eq, show 2*n-1+1 = 2*n by omega, ← operator_identity n hn, Int.mul_ediv_cancel_left _ (by
    exact_mod_cast superfactorial_ne_zero (2*n))]

theorem operator_conjecture_8_6 (p : ℕ) [hp : Fact p.Prime] :
    padicValInt p (operatorConstant p) = p-1 := by
  rw [operatorConstant_eq p hp.out.pos, padicValInt.of_nat, conjecture_8_6]

theorem operator_prime_power_valuation (p a : ℕ) [hp : Fact p.Prime] (ha : a ≠ 0) :
    padicValInt p (operatorConstant (p^a)) = a*p^a-(p^a-1)/(p-1) := by
  rw [operatorConstant_eq _ (pow_pos hp.out.pos _), padicValInt.of_nat, prime_power_valuation p a ha]
  rfl

theorem operator_prime_power_congruence (p a : ℕ) [hp : Fact p.Prime] (ha : a ≠ 0) :
    operatorConstant (p^a) ≡ (p : ℤ)^(exponent p a) * ((-1 : ℤ)^(p*(p+1)/2))^a
      [ZMOD (p : ℤ)^(exponent p a+1)] := by
  rw [operatorConstant_eq _ (pow_pos hp.out.pos _)]
  exact prime_power_congruence p a ha

end Wronskian
