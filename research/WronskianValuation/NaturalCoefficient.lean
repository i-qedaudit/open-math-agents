import CentralCoefficient

/-! An expression with nonnegative coefficients for the interval Vandermonde. -/

namespace Wronskian
open Finset MvPolynomial

def prefixProduct {R : Type*} [CommSemiring R] (x : R) : List R → R
  | [] => 1
  | t::ts => (x+t) * prefixProduct (x+t) ts

def intervalProduct {R : Type*} [CommSemiring R] : List R → R
  | [] => 1
  | t::ts => prefixProduct 0 (t::ts) * intervalProduct ts

theorem differences_visit {R : Type*} [CommRing R] (x d : R) (ts : List R) :
    differences x (visit (x+d) ts) = prefixProduct d ts := by
  induction ts generalizing d with
  | nil => rfl
  | cons t ts ih =>
    simp only [visit, differences_cons, prefixProduct, add_assoc, add_sub_cancel_left, ih]

theorem vand_visit {R : Type*} [CommRing R] (x : R) (ts : List R) :
    vand (x::visit x ts) = intervalProduct ts := by
  induction ts generalizing x with
  | nil => simp [vand, visit, intervalProduct]
  | cons t ts ih =>
    change differences x (visit x (t::ts)) * vand ((x+t)::visit (x+t) ts) = _
    rw [ih, show differences x (visit x (t::ts)) = prefixProduct 0 (t::ts) by
      simpa only [add_zero] using differences_visit x 0 (t::ts)]
    rfl

theorem map_prefixProduct {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : R) (ts : List R) :
    f (prefixProduct x ts) = prefixProduct (f x) (ts.map f) := by
  induction ts generalizing x with
  | nil => simp [prefixProduct]
  | cons t ts ih => simp [prefixProduct, ih]

theorem map_intervalProduct {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (ts : List R) : f (intervalProduct ts) = intervalProduct (ts.map f) := by
  induction ts with
  | nil => simp [intervalProduct]
  | cons t ts ih => simp [intervalProduct, map_prefixProduct, ih]

noncomputable def naturalCoefficient (n : ℕ) : ℕ :=
  let ts : List (MvPolynomial (Fin (2*n-1)) ℕ) := List.ofFn X
  (intervalProduct ts).coeff (uniform n)

theorem naturalCoefficient_eq (n : ℕ) : (naturalCoefficient n : ℤ) = integerCoefficient n := by
  rw [integerCoefficient, fullPolynomial, vand_visit]
  unfold naturalCoefficient
  change (Nat.castRingHom ℤ) (coeff _ _) = _
  rw [← coeff_map, map_intervalProduct]
  simp [coordinateList, List.map_ofFn, Function.comp_def]

theorem naturalCoefficient_mod (p a : ℕ) [Fact p.Prime] (ha : a ≠ 0) :
    (naturalCoefficient (p^a) : ZMod p) = 1 := by
  have h := (CharP.intCast_eq_intCast (ZMod p) p).mpr (coefficient_prime_power p a ha)
  simpa [← naturalCoefficient_eq] using h

theorem naturalCoefficient_unit (p a : ℕ) [hp : Fact p.Prime] (ha : a ≠ 0) :
    ¬ p ∣ naturalCoefficient (p^a) := by
  intro hd
  apply coefficient_unit p a ha
  rw [← naturalCoefficient_eq]
  exact_mod_cast hd

end Wronskian
