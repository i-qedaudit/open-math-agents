import PairEncoding
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace LateGrowing

open Finset

noncomputable section

def patterns (n k t : ℕ) : Finset Pattern :=
  ((range n).powersetCard t).sigma (fun D => ((range n) \ D).powersetCard (k-2*t))

def codes (n k t : ℕ) : Finset PairCode := (patterns n k t).sigma (fun p => p.2.powerset)

def fullCount (n : ℕ) (U : Finset ℕ) : ℕ := (codeOf n U).1.1.card

def pairClass (n k t : ℕ) : Finset (Finset ℕ) :=
  ((range (2*n)).powersetCard k).filter (fun U => fullCount n U=t)

def classWeight (n k t : ℕ) : ℕ := n.choose t * (n-t).choose (k-2*t) * 2^(k-2*t)

theorem pattern_cards {n k t : ℕ} {p : Pattern} (hp : p ∈ patterns n k t) :
    p.1 ⊆ range n ∧ p.1.card=t ∧ p.2 ⊆ (range n) \ p.1 ∧ p.2.card=k-2*t := by
  obtain ⟨hd,hj⟩ := Finset.mem_sigma.mp hp
  exact ⟨(mem_powersetCard.mp hd).1, (mem_powersetCard.mp hd).2,
    (mem_powersetCard.mp hj).1, (mem_powersetCard.mp hj).2⟩

theorem mem_codes {n k t : ℕ} {c : PairCode} :
    c ∈ codes n k t ↔ validCode n c ∧ c.1.1.card=t ∧ c.1.2.card=k-2*t := by
  constructor
  · intro h
    obtain ⟨hp,hP⟩ := Finset.mem_sigma.mp h
    obtain ⟨hD,hd,hJ,hj⟩ := pattern_cards hp
    refine ⟨⟨hD,hJ.trans Finset.sdiff_subset,?_,mem_powerset.mp hP⟩,hd,hj⟩
    exact Finset.disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (hJ hy)).2 hx)
  · rintro ⟨⟨hD,hJ,hdis,hP⟩,hd,hj⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hD,hd⟩,
      mem_powersetCard.mpr ⟨fun _ hx => mem_sdiff.mpr ⟨hJ hx, fun h => Finset.disjoint_left.mp hdis h hx⟩, hj⟩⟩,
      mem_powerset.mpr hP⟩

theorem fullCount_bound {n k : ℕ} {U : Finset ℕ} (h : U ∈ (range (2*n)).powersetCard k) :
    2*fullCount n U ≤ k := by
  obtain ⟨hsub,hk⟩ := mem_powersetCard.mp h
  have he := expand_card (codeOf_valid n U)
  rw [expand_codeOf hsub, hk] at he
  unfold fullCount
  omega

theorem code_class {n k t : ℕ} {U : Finset ℕ} (hU : U ∈ pairClass n k t) :
    codeOf n U ∈ codes n k t := by
  obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hU
  obtain ⟨hsub,hk⟩ := mem_powersetCard.mp hs
  change (codeOf n U).1.1.card=t at ht
  have he := expand_card (codeOf_valid n U)
  rw [expand_codeOf hsub, hk, ht] at he
  exact mem_codes.mpr ⟨codeOf_valid n U, ht, by omega⟩

theorem class_expand {n k t : ℕ} {c : PairCode} (hc : c ∈ codes n k t) (ht : 2*t ≤ k) :
    expandCode n c ∈ pairClass n k t := by
  obtain ⟨hv,hd,hj⟩ := mem_codes.mp hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨expand_subset hv,
    by rw [expand_card hv, hd, hj]; omega⟩, by rw [fullCount, codeOf_expand hv, hd]⟩

theorem patterns_card (n k t : ℕ) : (patterns n k t).card = n.choose t * (n-t).choose (k-2*t) := by
  rw [patterns, Finset.card_sigma]
  calc
    _ = ∑ _ ∈ (range n).powersetCard t, (n-t).choose (k-2*t) := by
      apply Finset.sum_congr rfl
      intro D hD
      obtain ⟨hd,hc⟩ := mem_powersetCard.mp hD
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hd, card_range, hc]
    _ = _ := by simp [Finset.card_powersetCard]

theorem codes_card (n k t : ℕ) : (codes n k t).card = classWeight n k t := by
  rw [codes, Finset.card_sigma]
  calc
    _ = ∑ _ ∈ patterns n k t, 2^(k-2*t) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.card_powerset, (pattern_cards hp).2.2.2]
    _ = _ := by simp [classWeight, patterns_card]

theorem class_card {n k t : ℕ} (ht : 2*t≤k) : (pairClass n k t).card = classWeight n k t := by
  rw [← codes_card]
  exact Finset.card_bij' (fun U _ => codeOf n U) (fun c _ => expandCode n c) (fun _ hU => code_class hU)
    (fun _ h => class_expand h ht)
    (fun _ hU => expand_codeOf (mem_powersetCard.mp (Finset.mem_filter.mp hU).1).1)
    (fun _ hc => codeOf_expand (mem_codes.mp hc).1)

theorem sum_weights_eq_choose (n k : ℕ) :
    ∑ t ∈ range (k/2+1), classWeight n k t = (2*n).choose k := by
  have hc : ((range (2*n)).powersetCard k).card = (2*n).choose k := by simp [Finset.card_powersetCard]
  rw [← hc]
  rw [Finset.card_eq_sum_card_fiberwise (f := fullCount n) (t := range (k/2+1)) (fun U hU => by
    exact mem_range.mpr (by have := fullCount_bound hU; omega))]
  exact Finset.sum_congr rfl (fun t ht => (class_card (n := n) (k := k) (t := t)
    (by have := mem_range.mp ht; omega)).symm)

end

end LateGrowing
