import IntegralNormalization

/-! Extract a power of a new increment to carry out an ordinary derivative at the preceding point. -/

namespace Wronskian
open Finset

abbrev ZPoly := Polynomial ℤ

noncomputable def evalZ {R : Type*} [CommRing R] (f : ZPoly) (x : R) : R :=
  f.eval₂ (Int.castRingHom R) x

theorem map_evalZ {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (f : ZPoly) (x : R) :
    h (evalZ f x) = evalZ f (h x) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp_all [evalZ, Polynomial.eval₂_add]
  | monomial n z => simp [evalZ, Polynomial.eval₂_monomial]

theorem derivative_at_shift {R : Type*} [CommRing R] (x : R) (f : ZPoly) (n : ℕ) :
    (n.factorial : R) * (evalZ f (Polynomial.X + Polynomial.C x)).coeff n =
      evalZ (Polynomial.derivative^[n] f) x := by
  let g := f.map (Int.castRingHom R)
  have ht : evalZ f (Polynomial.X + Polynomial.C x) = g.taylor x := by
    rw [Polynomial.taylor_apply, Polynomial.comp, Polynomial.eval₂_map]
    rfl
  rw [ht, Polynomial.taylor_coeff]
  unfold evalZ
  rw [Polynomial.eval₂_eq_eval_map, ← Polynomial.iterate_derivative_map]
  rw [← Polynomial.factorial_smul_hasseDeriv]
  simp [g, nsmul_eq_mul]

def pastPowers {R : Type*} [CommRing R] : List R → List ℕ → R
  | _::ts, j::js => ts.sum^j * pastPowers ts js
  | _, _ => 1

noncomputable def translatedTerm {R : Type*} [CommRing R] (ts : List R) (js : List ℕ)
    (f : ZPoly) : R := evalZ f ts.sum * pastPowers ts js

theorem map_pastPowers {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (ts : List R) (js : List ℕ) : h (pastPowers ts js) = pastPowers (ts.map h) js := by
  induction ts generalizing js with
  | nil => cases js <;> simp [pastPowers]
  | cons t ts ih => cases js <;> simp [pastPowers, ih, map_list_sum]

noncomputable def composeTerm (n : ℕ) : List ℕ → ZPoly → ZPoly
  | [], f => f
  | j::js, f => composeTerm n js (Polynomial.X^j * Polynomial.derivative^[n] f)

theorem split_coordinates (m : ℕ) :
    (coordinateList ℤ (m+1)).map (MvPolynomial.finSuccEquiv ℤ m) =
      Polynomial.X :: (coordinateList ℤ m).map Polynomial.C := by
  rw [coordinateList, List.ofFn_succ]
  simp [coordinateList, List.map_ofFn, Function.comp_def, MvPolynomial.finSuccEquiv_X_zero,
    MvPolynomial.finSuccEquiv_X_succ]

theorem uniform_cons (m n : ℕ) :
    (uniform (ι := Fin m) n).cons n = uniform n := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem step_coefficient (n j : ℕ) (js : List ℕ) (f : ZPoly) :
    MvPolynomial.C (n.factorial : ℤ) * ((MvPolynomial.finSuccEquiv ℤ js.length)
        (translatedTerm (coordinateList ℤ (js.length+1)) (j::js) f)).coeff n =
    translatedTerm (coordinateList ℤ js.length) js (Polynomial.X^j*Polynomial.derivative^[n] f) := by
  let ts := coordinateList ℤ js.length
  let h := (MvPolynomial.finSuccEquiv ℤ js.length).toRingHom
  have hv : (coordinateList ℤ (js.length+1)).map h =
      Polynomial.X :: ts.map Polynomial.C := split_coordinates _
  have hs : h (translatedTerm (coordinateList ℤ (js.length+1)) (j::js) f) =
      evalZ f (Polynomial.X+Polynomial.C ts.sum) *
        Polynomial.C (ts.sum^j*pastPowers ts js) := by
    unfold translatedTerm
    rw [map_mul, map_evalZ, map_pastPowers, map_list_sum, hv]
    simp only [pastPowers, List.sum_cons, ← map_list_sum, ← map_pastPowers, map_mul, map_pow]
  change _ * (h _).coeff n = _
  rw [hs, Polynomial.coeff_mul_C]
  have hd := derivative_at_shift ts.sum f n
  change ((n.factorial : ℤ) : Poly (Fin js.length) ℤ) * _ = _
  push_cast
  unfold translatedTerm evalZ
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  change _ = (ts.sum^j * evalZ (Polynomial.derivative^[n] f) ts.sum) * pastPowers ts js
  rw [← hd]
  unfold evalZ
  ring

theorem translated_derivatives (n : ℕ) (js : List ℕ) (f : ZPoly) :
    (n.factorial : ℤ)^js.length * MvPolynomial.coeff (uniform n)
        (translatedTerm (coordinateList ℤ js.length) js f) =
      (composeTerm n js f).eval 0 := by
  induction js generalizing f with
  | nil =>
    have he : uniform (ι := Fin 0) n = 0 := by ext i; exact Fin.elim0 i
    simp [translatedTerm, coordinateList, pastPowers, composeTerm, evalZ, he, Polynomial.eval₂_at_zero,
      ← Polynomial.coeff_zero_eq_eval_zero]
    change MvPolynomial.coeff 0 (MvPolynomial.C (f.coeff 0) : Poly (Fin 0) ℤ) = f.coeff 0
    rw [MvPolynomial.coeff_C, if_pos rfl]
  | cons j js ih =>
    have hc := congrArg (MvPolynomial.coeff (uniform n)) (step_coefficient n j js f)
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.finSuccEquiv_coeff_coeff, uniform_cons] at hc
    rw [List.length_cons, pow_succ, mul_assoc, hc, composeTerm]
    exact ih _

end Wronskian
