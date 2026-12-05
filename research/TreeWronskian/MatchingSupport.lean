import ForestFractions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace TreeWronskian

open Finset
open scoped BigOperators Classical

def triangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj a c → ¬G.Adj b c

def monochromaticEdges {V K : Type*} (G : SimpleGraph V) (f : V → K) : Prop :=
  ∀ a b, a ≠ b → f a=f b → G.Adj a b

def perfectMatching {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ mate : V → V, Function.Involutive mate ∧ ∀ v, G.Adj v (mate v)

noncomputable def fiber {V K : Type*} [Fintype V] (f : V → K) (a : K) : Finset V :=
  univ.filter (fun v => f v=a)

theorem fiber_card_le_two {V K : Type*} [Fintype V] (G : SimpleGraph V) (hg : triangleFree G)
    (f : V → K) (hf : monochromaticEdges G f) (a : K) : (fiber f a).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp h
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hj).2
  have h3 := (mem_filter.mp hk).2
  exact hg i j k (hf i j hij (h1.trans h2.symm)) (hf i k hik (h1.trans h3.symm)) (hf j k hjk (h2.trans h3.symm))

theorem fiber_card_two {V K : Type*} [Fintype V] [Fintype K] (hd : Fintype.card V = 2*Fintype.card K)
    (G : SimpleGraph V) (hg : triangleFree G) (f : V → K) (hf : monochromaticEdges G f) (a : K) :
    (fiber f a).card = 2 := by
  have hle := fiber_card_le_two G hg f hf
  have hh : (∑ b, (fiber f b).card) = Fintype.card V := by
    simp only [fiber]
    have h := sum_card_fiberwise_eq_card_filter (univ : Finset V) (univ : Finset K) f
    simpa using h
  by_contra! hn
  have hlt : (∑ b, (fiber f b).card) < ∑ _ : K, (2:ℕ) :=
    sum_lt_sum (fun b _ => hle b) ⟨a,mem_univ _,lt_of_le_of_ne (hle a) hn⟩
  simp only [hh,sum_const,card_univ,nsmul_eq_mul] at hlt
  change Fintype.card V < Fintype.card K * 2 at hlt
  omega

theorem partner_unique {V K : Type*} [Fintype V] (f : V → K)
    (hcard : ∀ a, (fiber f a).card=2) (i : V) : ∃! j, j≠i ∧ f j=f i := by
  classical
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (hcard (f i))
  have heq (k : V) : f k=f i ↔ k=a ∨ k=b := by
    calc
      _ ↔ k ∈ fiber f (f i) := by simp [fiber]
      _ ↔ _ := by rw [he]; simp
  rcases (heq i).mp rfl with hi | hi
  · refine ⟨b,⟨by simpa [hi] using hab.symm,(heq b).mpr (Or.inr rfl)⟩,fun j hj => ?_⟩
    exact ((heq j).mp hj.2).resolve_left (by simpa [hi] using hj.1)
  · refine ⟨a,⟨by simpa [hi] using hab,(heq a).mpr (Or.inl rfl)⟩,fun j hj => ?_⟩
    exact ((heq j).mp hj.2).resolve_right (by simpa [hi] using hj.1)

theorem matching_of_coloring {V K : Type*} [Fintype V] [Fintype K] (hd : Fintype.card V = 2*Fintype.card K)
    (G : SimpleGraph V) (hg : triangleFree G) (f : V → K) (hf : monochromaticEdges G f) :
    ∃ mate : V → V, Function.Involutive mate ∧ ∀ v, G.Adj v (mate v) ∧ f (mate v)=f v := by
  have hu := partner_unique f (fiber_card_two hd G hg f hf)
  let m (i : V) := (hu i).choose
  have good (i : V) : m i ≠ i ∧ f (m i)=f i := (hu i).choose_spec.1
  refine ⟨m, fun i => (hu (m i)).unique (good (m i)) ⟨(good i).1.symm,(good i).2.symm⟩, fun i => ?_⟩
  exact ⟨hf i (m i) (good i).1.symm (good i).2.symm,(good i).2⟩

noncomputable def nonedgeProduct {n : ℕ} {K : Type*} [CommRing K] (G : SimpleGraph (Fin n)) (f : Fin n → K) : K :=
  ∏ i, ∏ j, if i<j ∧ ¬G.Adj i j then f j-f i else 1

theorem nonedge_nonzero_iff {n : ℕ} {K : Type*} [Field K] (G : SimpleGraph (Fin n)) (f : Fin n → K) :
    nonedgeProduct G f ≠ 0 ↔ monochromaticEdges G f := by
  unfold nonedgeProduct
  constructor
  · intro h
    have distinct (i j : Fin n) (hlt : i<j) (he : f i=f j) : G.Adj i j := by
      by_contra hn
      have hc := prod_ne_zero_iff.mp (prod_ne_zero_iff.mp h i (mem_univ _)) j (mem_univ _)
      simp [hlt,hn,he] at hc
    intro i j hij he
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact distinct i j hlt he
    · exact G.adj_symm (distinct j i hgt he.symm)
  · intro h
    refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => ?_
    by_cases hn : i<j ∧ ¬G.Adj i j
    · rw [if_pos hn]
      exact sub_ne_zero.mpr (fun he => hn.2 (h i j hn.1.ne he.symm))
    · rw [if_neg hn]
      exact one_ne_zero

theorem nonedge_zero_without_matching {n : ℕ} {K : Type*} [Field K] [Fintype K] (hd : n=2*Fintype.card K)
    (G : SimpleGraph (Fin n)) (hg : triangleFree G) (hn : ¬perfectMatching G) (f : Fin n → K) :
    nonedgeProduct G f=0 := by
  by_contra h
  have hf := (nonedge_nonzero_iff G f).mp h
  obtain ⟨m,hm,hh⟩ := matching_of_coloring (by simpa using hd) G hg f hf
  exact hn ⟨m,hm,fun i => (hh i).1⟩

end TreeWronskian
