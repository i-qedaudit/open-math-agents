import ParentTree

namespace TreeWronskian.ParentTree

open Finset MvPolynomial Wronskian
open scoped BigOperators Classical

noncomputable def coefficient {m : ℕ} (T : ParentTree m) (R : Type*) [CommRing R] (q : ℕ) : R :=
  (orderedVand (T.position (X : Fin m → MvPolynomial (Fin m) R))).coeff (uniform q)

theorem remove_tree_edges {m : ℕ} (T : ParentTree m) (R : Type*) [CommRing R] (q : ℕ) (hq : 0<q) :
    T.coefficient R q = (nonedgeProduct T.graph (T.position (X : Fin m → MvPolynomial (Fin m) R))).coeff
      (uniform (q-1)) := by
  classical
  have hu : (uniform (ι := Fin m) q) = uniform 1 + uniform (q-1) := by
    ext i
    change q = 1+(q-1)
    omega
  have hmon : (∏ j : Fin m, (X j : MvPolynomial (Fin m) R)) = monomial (uniform 1) 1 := by
    rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp
  unfold coefficient
  rw [split_edges T]
  have hedge (j : Fin m) : T.position X j.succ - T.position X (T.parent j) = (X j : MvPolynomial (Fin m) R) := by
    rw [position_succ]
    abel
  simp only [hedge]
  rw [hmon,hu,coeff_monomial_mul,one_mul]

theorem coefficient_zero_without_matching {m : ℕ} (T : ParentTree m) (K : Type*) [Field K] [Fintype K]
    (hm : m+1=2*Fintype.card K) (hn : ¬perfectMatching T.graph) : T.coefficient K (Fintype.card K) = 0 := by
  rw [remove_tree_edges T K _ Fintype.card_pos]
  exact reduced_vanish hm T.graph T.graph_earlier T.graph_triangleFree hn _ T.position_degree

theorem map_position {m : ℕ} (T : ParentTree m) {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (t : Fin m → R) (v : Fin (m+1)) : g (T.position t v)=T.position (g ∘ t) v := by
  refine (measure (fun j : Fin (m+1) => j.val)).wf.induction (C := fun b => g (T.position t b)=T.position (g ∘ t) b) v ?_
  intro v ih
  revert ih
  refine Fin.cases (by simp [position_zero]) (fun j ih => ?_) v
  rw [position_succ,position_succ,map_add,ih _ (T.before j)]
  rfl

theorem map_coefficient {m : ℕ} (T : ParentTree m) {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (q : ℕ) : g (T.coefficient R q)=T.coefficient S q := by
  classical
  unfold coefficient orderedVand
  rw [← MvPolynomial.coeff_map]
  simp only [map_prod,map_sub,map_position,Function.comp_def,MvPolynomial.map_X]

theorem prime_power_vanish {m : ℕ} (T : ParentTree m) (p a : ℕ) [Fact p.Prime] (ha : a≠0)
    (hm : m+1=2*p^a) (hn : ¬perfectMatching T.graph) : T.coefficient ℤ (p^a) ≡ 0 [ZMOD p] := by
  let K := GaloisField p a
  let : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K=p^a := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p a ha
  apply (CharP.intCast_eq_intCast K p).mp
  rw [Int.cast_zero]
  change (Int.castRingHom K) (T.coefficient ℤ (p^a))=0
  rw [map_coefficient,← hc]
  exact coefficient_zero_without_matching T K (by simpa [hc] using hm) hn

end TreeWronskian.ParentTree
