import ExtensionWords
import IntegralNormalization

namespace TreeWronskian.ParentTree

open Equiv Finset Wronskian MvPolynomial
open scoped BigOperators Classical

theorem vand_ordered {n : ℕ} {R : Type*} [CommRing R] (f : Fin n → R) :
    vand (List.ofFn f) = orderedVand f := by
  rw [vand_ofFn,orderedVand]
  have hi (i : Fin n) : Ioi i = univ.filter (fun j => i<j) := by ext; simp
  have hj (j : Fin n) : Iio j = univ.filter (fun i => i<j) := by ext; simp
  simp only [hi,hj,prod_filter]
  rw [prod_comm]

theorem vand_permuted {n : ℕ} {R : Type*} [CommRing R] (f : Fin n → R) (σ : Perm (Fin n)) :
    vand (List.ofFn (fun i => f (σ i))) = ((Perm.sign σ : ℤ) : R) * orderedVand f := by
  rw [←vand_ordered,vand_det,vand_det]
  change ((Matrix.vandermonde f).submatrix σ id).det=_
  exact Matrix.det_permute σ _

def pathTerm {n : ℕ} {R : Type*} [CommRing R] (f : Fin n → R) (σ : Perm (Fin n)) : R :=
  ((Perm.sign σ : ℤ) : R) * far (List.ofFn fun i => f (σ i))

theorem map_nonedge {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (G : SimpleGraph (Fin n)) (f : Fin n → R) :
    g (nonedgeProduct G f) = nonedgeProduct G (g ∘ f) := by simp [column_product]

theorem map_pathTerm {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (f : Fin n → R) (σ : Perm (Fin n)) :
    g (pathTerm f σ) = pathTerm (g ∘ f) σ := by
  simp [pathTerm,map_far,List.map_ofFn,Function.comp_def]

theorem gaps_tail {m : ℕ} {R : Type*} [CommRing R] (f : Fin (m+1) → R)
    (σ : Perm (Fin (m+1))) (h0 : σ 0=0) :
    gaps (List.ofFn (fun i => f (σ i))) = gapsFrom (f 0) ((tailWord σ).map f) := by
  rw [List.ofFn_succ,h0,gaps]
  simp [tailWord,List.map_ofFn,Function.comp_def]

/-- Multiplying Greene's identity by the common Vandermonde clears all edge denominators. -/
theorem distinct_expansion {m : ℕ} {K : Type*} [Field K] (T : ParentTree m) (f : Fin (m+1) → K)
    (hf : Function.Injective f) :
    nonedgeProduct T.graph f = ∑ σ ∈ T.extensionPerms, pathTerm f σ := by
  classical
  have hG := greene_forest T.predecessor (nonroots m) T.predecessor_lt f hf (f 0)
    (fun i hi he => (mem_erase.mp hi).1 (hf he))
  rw [denom_all,←extension_words,sum_image T.tailWord_inj] at hG
  have hn : (∏ j, (f j.succ - f (T.parent j))) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (fun h => (T.before i).ne (hf h).symm))
  calc
    _ = orderedVand f * (∏ j, (f j.succ-f (T.parent j)))⁻¹ := by
      rw [split_edges T f]
      field_simp
    _ = _ := by
      rw [←hG,mul_sum]
      refine sum_congr rfl fun σ hσ => ?_
      let w := List.ofFn (fun i => f (σ i))
      have hw : gaps w ≠ 0 := gaps_ne_zero _ (List.nodup_ofFn.mpr (hf.comp σ.injective))
      have hs : ((Perm.sign σ : ℤ) : K) * vand w = orderedVand f := by
        change _ * vand (List.ofFn (fun i => f (σ i))) = _
        rw [vand_permuted,←mul_assoc]
        rcases Int.units_eq_one_or (Perm.sign σ) with he | he <;> simp [he]
      rw [←gaps_tail f σ (mem_filter.mp hσ).2.1]
      change orderedVand f * (gaps w)⁻¹ = ((Perm.sign σ : ℤ) : K) * far w
      rw [←hs,vand_split]
      field_simp

/-- The polynomial identity extends to coinciding vertex labels by specialization. -/
theorem full_expansion {m : ℕ} {K : Type*} [Field K] (T : ParentTree m) (f : Fin (m+1) → K) :
    nonedgeProduct T.graph f = ∑ σ ∈ T.extensionPerms, pathTerm f σ := by
  classical
  let A := MvPolynomial (Fin (m+1)) K
  let F := FractionRing A
  let g := algebraMap A F
  let a : Fin (m+1) → A := X
  have hg : Function.Injective g := IsFractionRing.injective A F
  have h : nonedgeProduct T.graph a = ∑ σ ∈ T.extensionPerms, pathTerm a σ := by
    apply hg
    rw [map_nonedge,map_sum]
    simp only [map_pathTerm]
    exact distinct_expansion T (g ∘ a) (hg.comp (MvPolynomial.X_injective (R := K) (σ := Fin (m+1))))
  have h' := congrArg (eval f) h
  rw [map_nonedge,map_sum] at h'
  simp only [map_pathTerm] at h'
  have he : eval f ∘ a = f := by
    funext i
    change MvPolynomial.eval f (MvPolynomial.X i : A) = f i
    simp
  rwa [he] at h'

end TreeWronskian.ParentTree
