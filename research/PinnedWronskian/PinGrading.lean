import PinnedCoefficient

namespace Wronskian
open Finset MvPolynomial

noncomputable section

theorem grading_monomial_prod {I S : Type*} [CommSemiring S] (s : Finset I) (d : I → ℕ) (c : I → S) :
    ∏ i ∈ s, Polynomial.monomial (d i) (c i) =
      Polynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.monomial_zero_left]
  | insert i s hi ih => simp [hi, ih, Polynomial.monomial_mul_monomial]

def gradeBy {I : Type*} (w : I → ℕ) :
    MvPolynomial I ℤ →ₐ[ℤ] Polynomial (MvPolynomial I ℤ) :=
  aeval (fun i => Polynomial.monomial (w i) (X i))

def gradeIndex {I : Type*} (w : I → ℕ) (d : I →₀ ℕ) := d.sum (fun i e => w i * e)

theorem grade_monomial {I : Type*} (w : I → ℕ) (d : I →₀ ℕ) (c : ℤ) :
    gradeBy w (monomial d c) = Polynomial.monomial (gradeIndex w d) (monomial d c) := by
  rw [gradeBy, aeval_monomial]
  simp only [Finsupp.prod, Polynomial.monomial_pow, grading_monomial_prod]
  change Polynomial.C (MvPolynomial.C c) * _ = _
  rw [Polynomial.C_mul_monomial, monomial_eq]
  rfl

theorem coeff_of_grade {I : Type*} (w : I → ℕ) (P : MvPolynomial I ℤ) (d : I →₀ ℕ) (n : ℕ) :
    coeff d ((gradeBy w P).coeff n) = if gradeIndex w d=n then coeff d P else 0 := by
  classical
  conv_lhs => rw [← P.support_sum_monomial_coeff, map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [grade_monomial, Polynomial.coeff_monomial]
  have hterm (e : I →₀ ℕ) :
      coeff d (if gradeIndex w e=n then monomial e (coeff e P) else 0) =
        if e=d then (if gradeIndex w d=n then coeff d P else 0) else 0 := by
    by_cases he : e=d
    · subst e
      split_ifs <;> simp_all
    · split_ifs <;> simp_all [coeff_monomial, eq_comm]
  simp only [hterm, Finset.sum_ite_eq']
  by_cases h : d ∈ P.support
  · simp [h]
  · simp [h, notMem_support_iff.mp h]

theorem top_coeff_pow {S : Type*} [CommSemiring S] (f : Polynomial S) (d n : ℕ)
    (hd : f.natDegree ≤ d) : (f^n).coeff (d*n) = (f.coeff d)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ, Polynomial.coeff_mul_add_eq_of_natDegree_le _ hd, ih, pow_succ]
    exact (Polynomial.natDegree_pow_le).trans (by simpa only [Nat.mul_comm n d] using Nat.mul_le_mul_left n hd)

theorem top_coeff_prod {I S : Type*} [CommSemiring S] (s : Finset I)
    (f : I → Polynomial S) (d : I → ℕ) (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, (f j).natDegree ≤ d j := fun j hj => hd j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, prod_insert hi, Polynomial.coeff_mul_add_eq_of_natDegree_le
      (hd i (mem_insert_self ..)) ((Polynomial.natDegree_prod_le ..).trans (sum_le_sum hs)), ih hs]

/-- A reset retains exactly the terms of the required degree in the marked variables. -/
theorem coefficient_of_pin {I J : Type*} [Fintype J] (w : I → ℕ) (d : I →₀ ℕ)
    (v b : J → MvPolynomial I ℤ) (g e : J → ℕ)
    (hcut : ∀ i, gradeBy w (b i) = Polynomial.monomial (g i) (b i))
    (hdeg : ∀ i, (gradeBy w (v i)).natDegree ≤ g i)
    (htop : ∀ i, (gradeBy w (v i)).coeff (g i) = b i) :
    coeff d (∏ i, b i ^ e i) = if (∑ i, g i*e i)=gradeIndex w d then
      coeff d (∏ i, v i ^ e i) else 0 := by
  let n := ∑ i, g i*e i
  have hb : gradeBy w (∏ i, b i ^ e i) = Polynomial.monomial n (∏ i, b i^e i) := by
    simp only [map_prod, map_pow, hcut, Polynomial.monomial_pow, grading_monomial_prod, n]
  have hv : (gradeBy w (∏ i, v i ^ e i)).coeff n = ∏ i, b i ^ e i := by
    simp only [map_prod, map_pow]
    rw [show n=∑ i, g i*e i from rfl, top_coeff_prod]
    · simp only [top_coeff_pow _ _ _ (hdeg _), htop]
    · intro i _
      exact (Polynomial.natDegree_pow_le).trans (by
        simpa only [Nat.mul_comm (e i) (g i)] using Nat.mul_le_mul_left (e i) (hdeg i))
  by_cases he : n=gradeIndex w d
  · rw [if_pos he, ← hv, coeff_of_grade, if_pos he.symm]
  · rw [if_neg he]
    have h := coeff_of_grade w (∏ i, b i ^ e i) d (gradeIndex w d)
    rw [hb, Polynomial.coeff_monomial, if_neg he, coeff_zero, if_pos rfl] at h
    exact h.symm

end
end Wronskian
