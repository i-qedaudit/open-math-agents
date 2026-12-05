import NaturalCoefficient
import FactorialValuation
import FiniteDifferences

/-! The exact Vandermonde normalization defines a natural number for every positive order. -/

namespace Wronskian
open Finset MvPolynomial

theorem vand_ofFn {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    vand (List.ofFn v) = ∏ i, ∏ j ∈ Ioi i, (v j-v i) := by
  induction n with
  | zero => simp [vand]
  | succ n ih =>
    rw [List.ofFn_succ, vand, differences, List.map_ofFn, Fin.prod_ofFn, ih,
      Fin.prod_univ_succ (fun i => ∏ j ∈ Ioi i, (v j-v i))]
    simp

theorem vand_det {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    vand (List.ofFn v) = (Matrix.vandermonde v).det := by
  rw [vand_ofFn, Matrix.det_vandermonde]

theorem integral_vand (x : ℤ) (w : List ℤ) : (superfactorial (w.length+1) : ℤ) ∣ vand (x::w) := by
  have h := Matrix.superFactorial_dvd_vandermonde_det (x::w).get
  rw [← vand_det, List.ofFn_get] at h
  simpa [superfactorial] using h

theorem full_linear_degree {ι R : Type*} [CommRing R]
    (w : List (Poly ι R)) (hw : ∀ z ∈ w, z.totalDegree ≤ 1) :
    (vand w).totalDegree ≤ w.length.choose 2 := by
  induction w with
  | nil => simp [vand]
  | cons x w ih =>
    have ht : ∀ z ∈ w, z.totalDegree ≤ 1 := fun z hz => hw z (by simp [hz])
    rw [List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right, vand]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (differences_degree x w (hw x (by simp)) ht)
      (ih ht))

theorem full_degree (n : ℕ) (hn : 0<n) :
    (fullPolynomial ℤ (2*n-1)).totalDegree ≤ (2*n-1)*n := by
  let m := 2*n-1
  have ht : ∀ t ∈ coordinateList ℤ m, t.totalDegree ≤ 1 := by
    intro t ht
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ht
    subst t
    simp
  have hp : ∀ t ∈ 0::visit 0 (coordinateList ℤ m), t.totalDegree ≤ 1 := by
    intro t ht'
    rcases List.mem_cons.mp ht' with rfl | h
    · simp
    · exact visit_linear _ _ (by simp) ht _ h
  apply (full_linear_degree _ hp).trans_eq
  simp only [List.length_cons, visit_length, coordinateList, List.length_ofFn, m]
  rw [show 2*n-1+1=2*n by omega, Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _
    (by decide : 0<2), mul_comm]

theorem eval_full (m : ℕ) (x : Fin m → ℤ) :
    eval x (fullPolynomial ℤ m) = vand (0::visit 0 (List.ofFn x)) := by
  simp [fullPolynomial, map_vand, map_visit, coordinateList, List.map_ofFn, Function.comp_def]

theorem normalization_dvd (n : ℕ) (hn : 0 < n) : superfactorial (2*n) ∣
    n.factorial^(2*n-1) * naturalCoefficient n := by
  let m := 2*n-1
  have hm : m+1 = 2*n := by dsimp [m]; omega
  have h := weighted_coefficient (fullPolynomial ℤ m) n (by simpa using full_degree n hn)
  rw [Fintype.card_fin] at h
  have hd : (superfactorial (2*n) : ℤ) ∣ (n.factorial : ℤ)^m * integerCoefficient n := by
    rw [integerCoefficient, ← h]
    apply dvd_sum
    intro xs _
    apply dvd_mul_of_dvd_right
    rw [eval_full]
    simpa only [visit_length, List.length_ofFn, hm] using
      integral_vand 0 (visit 0 (List.ofFn (fun i => ((xs i).val : ℤ))))
  rw [← naturalCoefficient_eq] at hd
  exact_mod_cast hd

/-- The positive-order Wronskian normalization, expressed using the central integer coefficient. -/
noncomputable def constant (n : ℕ) : ℕ :=
  (n.factorial^(2*n-1)*naturalCoefficient n) / superfactorial (2*n)

theorem constant_spec (n : ℕ) (hn : 0<n) : superfactorial (2*n)*constant n =
    n.factorial^(2*n-1)*naturalCoefficient n :=
  Nat.mul_div_cancel' (normalization_dvd n hn)

end Wronskian
