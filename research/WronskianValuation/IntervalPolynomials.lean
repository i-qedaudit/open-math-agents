import Positions
import GridCoefficient

/-! Consecutive interval forms and the coefficient after removing all adjacent factors. -/

namespace Wronskian
open Finset MvPolynomial

variable {R : Type*} [CommRing R] {ι : Type*}
abbrev Poly (ι R : Type*) [CommRing R] := MvPolynomial ι R

noncomputable def coordinateList (R : Type*) [CommRing R] (m : ℕ) : List (Poly (Fin m) R) :=
  List.ofFn X

noncomputable def fullPolynomial (R : Type*) [CommRing R] (m : ℕ) : Poly (Fin m) R :=
  vand (0 :: visit 0 (coordinateList R m))

noncomputable def reducedPolynomial (R : Type*) [CommRing R] (m : ℕ) : Poly (Fin m) R :=
  far (0 :: visit 0 (coordinateList R m))

theorem differences_degree (x : Poly ι R) (w : List (Poly ι R)) (hx : x.totalDegree ≤ 1)
    (hw : ∀ y ∈ w, y.totalDegree ≤ 1) : (differences x w).totalDegree ≤ w.length := by
  induction w with
  | nil => simp
  | cons y w ih =>
    have hy := hw y (by simp)
    have ht := ih (fun z hz => hw z (by simp [hz]))
    have hd := (totalDegree_sub y x).trans (max_le hy hx)
    change ((y-x)*differences x w).totalDegree ≤ w.length+1
    exact (totalDegree_mul (y-x) (differences x w)).trans (by omega)

theorem visit_linear (x : Poly ι R) (ts : List (Poly ι R)) (hx : x.totalDegree ≤ 1)
    (ht : ∀ t ∈ ts, t.totalDegree ≤ 1) : ∀ y ∈ visit x ts, y.totalDegree ≤ 1 := by
  induction ts generalizing x with
  | nil => simp [visit]
  | cons t ts ih =>
    have hs := (totalDegree_add x t).trans (max_le hx (ht t (by simp)))
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · exact h ▸ hs
    · exact ih _ hs (fun z hz => ht z (by simp [hz])) y h

theorem far_linear_degree (x : Poly ι R) (w : List (Poly ι R)) (hx : x.totalDegree ≤ 1)
    (hw : ∀ y ∈ w, y.totalDegree ≤ 1) : (far (x::w)).totalDegree ≤ w.length.choose 2 := by
  induction w generalizing x with
  | nil => simp [far]
  | cons y w ih =>
    have ht : ∀ z ∈ w, z.totalDegree ≤ 1 := fun z hz => hw z (by simp [hz])
    have hb := ih y (hw y (by simp)) ht
    change (differences x w * far (y::w)).totalDegree ≤ (w.length+1).choose 2
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (differences_degree x w hx ht) hb)

theorem reduced_degree [Nontrivial R] (m : ℕ) :
    (reducedPolynomial R m).totalDegree ≤ m.choose 2 := by
  have ht : ∀ t ∈ coordinateList R m, t.totalDegree ≤ 1 := by
    intro t ht
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ht
    subst t
    simp
  simpa [reducedPolynomial, coordinateList] using
    far_linear_degree 0 _ (by simp) (visit_linear 0 _ (by simp) ht)

theorem interval_degree_bound [Nontrivial R] (n : ℕ) (hn : 0 < n) :
    (reducedPolynomial R (2*n-1)).totalDegree ≤ (2*n-1)*(n-1) := by
  apply (reduced_degree _).trans_eq
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hm : 2*(k+1)-1 = 2*k+1 := by omega
  rw [hm, Nat.choose_two_right]
  simp only [Nat.succ_sub_one]
  rw [mul_left_comm _ 2, Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem diagonal_shift (n : ℕ) (hn : 0 < n) (m : ℕ) :
    (fullPolynomial R m).coeff (uniform n) = (reducedPolynomial R m).coeff (uniform (n-1)) := by
  have hu : (uniform (ι := Fin m) n) = uniform 1 + uniform (n-1) := by
    ext i
    change n = 1 + (n-1)
    omega
  have hm : (coordinateList R m).prod = monomial (uniform 1) 1 := by
    rw [coordinateList, Fin.prod_ofFn, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp
  rw [fullPolynomial, vand_split, gaps_visit, hm, hu, coeff_monomial_mul, one_mul]
  rfl

theorem eval_reduced (m : ℕ) (t : Fin m → R) :
    eval t (reducedPolynomial R m) = far (0 :: visit 0 (List.ofFn t)) := by
  simp [reducedPolynomial, map_far, map_visit, coordinateList, List.map_ofFn, Function.comp_def]

theorem map_full {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) :
    MvPolynomial.map f (fullPolynomial R m) = fullPolynomial S m := by
  simp [fullPolynomial, map_vand, map_visit, coordinateList, List.map_ofFn, Function.comp_def]

noncomputable def integerCoefficient (n : ℕ) : ℤ :=
  (fullPolynomial ℤ (2*n-1)).coeff (uniform n)

theorem cast_integerCoefficient (S : Type*) [CommRing S] (n : ℕ) :
    (integerCoefficient n : S) = (fullPolynomial S (2*n-1)).coeff (uniform n) := by
  rw [← map_full (Int.castRingHom S), coeff_map]
  rfl

end Wronskian
