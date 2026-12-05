import PinnedCoefficient
import WronskianOperators

namespace Wronskian
open Finset MvPolynomial

noncomputable section

def armRows (cut : Bool) (r k : ℕ) : List (ArmPoly r k) :=
  (0 :: visit 0 (leftSteps r k)) ++ visit (if cut then 0 else (leftSteps r k).sum) (rightSteps r k)

@[simp] theorem armRows_length (cut : Bool) (r k : ℕ) : (armRows cut r k).length = r+k+1 := by
  simp [armRows, leftSteps, rightSteps]

def armPoint (cut : Bool) (r k : ℕ) (i : Fin (r+k+1)) : ArmPoly r k :=
  (armRows cut r k)[i.val]'(by simpa using i.isLt)

theorem armPoint_list (cut : Bool) (r k : ℕ) : List.ofFn (armPoint cut r k) = armRows cut r k := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

theorem armRows_straight (r k : ℕ) :
    armRows false r k = 0 :: visit 0 (leftSteps r k ++ rightSteps r k) := by
  simp [armRows, visit_append]

theorem armRows_det (cut : Bool) (r k : ℕ) : vand (armRows cut r k) =
    ∑ σ : Equiv.Perm (Fin (r+k+1)), C (Equiv.Perm.sign σ : ℤ) *
      ∏ i, (armPoint cut r k i)^(σ i).val := by
  rw [← armPoint_list, vand_det, ← Matrix.det_transpose, Matrix.det_apply]
  apply sum_congr rfl
  intro σ _
  simp [Units.smul_def, zsmul_eq_mul, Matrix.vandermonde_apply]

def edgeEquiv (r k : ℕ) : Fin (r+k) ≃ Fin r ⊕ Fin k := Fin.revPerm.trans finSumFinEquiv.symm

theorem reverse_coordinates (r k : ℕ) :
    (coordinateList ℤ (r+k)).map (rename (edgeEquiv r k)) = (leftSteps r k ++ rightSteps r k).reverse := by
  rw [coordinateList, List.map_ofFn, leftSteps, rightSteps, ← List.ofFn_fin_append, ← list_rev_ofFn]
  congr 1
  funext i
  change rename (edgeEquiv r k) (X i) = Fin.append _ _ i.rev
  rw [rename_X]
  change X (finSumFinEquiv.symm i.rev) = Fin.append _ _ i.rev
  generalize i.rev=j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp

theorem map_suffix_points {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : List R) :
    (suffixPoints a).map f = suffixPoints (a.map f) := by
  induction a with
  | nil => simp [suffixPoints]
  | cons x a ih => simp [suffixPoints, ih, map_list_sum]

theorem suffix_points_snoc {R : Type*} [CommRing R] (a : List R) (t : R) :
    suffixPoints (a++[t]) = ((suffixPoints a).map (fun z => t+z)) ++ [0] := by
  induction a with
  | nil => simp [suffixPoints]
  | cons x a ih => simp [suffixPoints, ih, add_comm, add_left_comm]

theorem suffix_reverse_prefix {R : Type*} [CommRing R] (a : List R) :
    (suffixPoints a.reverse).reverse = 0 :: visit 0 a := by
  induction a with
  | nil => simp [suffixPoints, visit]
  | cons t a ih =>
    rw [List.reverse_cons, suffix_points_snoc, List.reverse_append, ← List.map_reverse, ih]
    simp [visit, visit_shift]

theorem arm_suffix_coordinate (r k : ℕ) (i : Fin (r+k+1)) :
    rename (edgeEquiv r k) (suffixCoordinate (r+k) i.rev) = armPoint false r k i := by
  have he : List.ofFn (fun j : Fin (r+k+1) => rename (edgeEquiv r k) (suffixCoordinate (r+k) j.rev)) =
      List.ofFn (armPoint false r k) := by
    change List.ofFn ((rename (edgeEquiv r k)) ∘ (fun j : Fin (r+k+1) => suffixCoordinate (r+k) j.rev)) = _
    rw [← List.map_ofFn, list_rev_ofFn, suffixCoordinate_list, List.map_reverse, armPoint_list, armRows_straight]
    change (((suffixPoints _).map (rename (edgeEquiv r k)).toRingHom).reverse) = _
    rw [map_suffix_points]
    change (suffixPoints ((coordinateList ℤ (r+k)).map (rename (edgeEquiv r k)))).reverse = _
    rw [reverse_coordinates, suffix_reverse_prefix]
  exact congrFun (List.ofFn_injective he) i

theorem coeff_uniform_equiv {I J : Type*} [Fintype I] [Fintype J] (p : ℕ) (e : I ≃ J)
    (P : MvPolynomial I ℤ) : coeff (uniform p) (rename e P) = coeff (uniform p) P := by
  have h : (uniform p).mapDomain e = uniform p := by ext i; rw [Finsupp.mapDomain_equiv_apply]; rfl
  rw [← h, coeff_rename_mapDomain _ e.injective]

def operatorTerm {m : ℕ} (p : ℕ) (σ : Equiv.Perm (Fin (m+1))) : ℤ :=
  (composeTerm p (List.ofFn (fun i : Fin m => backwardDegrees σ i.succ))
      (Polynomial.X^(backwardDegrees σ 0))).eval 0

theorem arm_term_identity (p r k : ℕ) (σ : Equiv.Perm (Fin (r+k+1))) :
    (p.factorial:ℤ)^(r+k) * coeff (uniform p) (∏ i, (armPoint false r k i)^(σ i).val) = operatorTerm p σ := by
  let m := r+k
  have H := term_of_length p m (List.ofFn (fun i : Fin m => backwardDegrees σ i.succ))
    List.length_ofFn (Polynomial.X^(backwardDegrees σ 0))
  rw [power_term_product] at H
  have heq : (∏ i, (armPoint false r k i)^(σ i).val) = rename (edgeEquiv r k)
      (∏ i, (suffixCoordinate m i)^(backwardDegrees σ i)) := by
    simp_rw [← arm_suffix_coordinate, map_prod, map_pow]
    simpa [backwardDegrees, m] using (Equiv.prod_comp Fin.revPerm
      (fun i : Fin (m+1) => (rename (edgeEquiv r k) (suffixCoordinate m i))^(σ i.rev).val))
  rw [heq, coeff_uniform_equiv]
  exact H

end
end Wronskian
