import Mathlib

/-! Minimum-distance estimates for the slices of a sparse cyclotomic relation. -/

namespace YoungSparse

variable {α K : Type*} [AddCommGroup K]

theorem support_distance (f g : α →₀ K) :
    (f-g).support.card ≤ f.support.card + g.support.card := by
  classical
  apply le_trans (Finset.card_le_card (show (f-g).support ⊆ f.support ∪ g.support from ?_))
    (Finset.card_union_le _ _)
  intro i hi
  by_contra! h
  have hf : f i = 0 := Finsupp.notMem_support_iff.mp (fun z => h (Finset.mem_union_left _ z))
  have hg : g i = 0 := Finsupp.notMem_support_iff.mp (fun z => h (Finset.mem_union_right _ z))
  have hh := Finsupp.mem_support_iff.mp hi
  exact hh (by simp [hf,hg])

theorem equal_singleton_slices {p q : ℕ} (gap : p+2 ≤ q)
    (a : Fin p → α →₀ K) (hn : ∀ i, 1 ≤ (a i).support.card)
    (weight : ∑ i, (a i).support.card < 2*p)
    (separation : ∀ i j, a i ≠ a j → q ≤ ((a i)-(a j)).support.card) :
    ∃ j, (a j).support.card=1 ∧ ∀ i, a i=a j := by
  classical
  have hsmall : ∃ j, (a j).support.card=1 := by
    by_contra! h
    have lb : ∀ j, 2 ≤ (a j).support.card := fun j => by
      have := h j
      have := hn j
      omega
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => lb j)
    simp at sum
    omega
  obtain ⟨j,hj⟩ := hsmall
  refine ⟨j,hj,?_⟩
  intro i
  by_contra h
  have dist := (separation i j h).trans (support_distance (a i) (a j))
  have bound (k : Fin p) :
      1 + (if k=i then (a i).support.card-1 else 0) ≤ (a k).support.card := by
    split_ifs with hki
    · subst k
      have := hn i
      omega
    · simpa using hn k
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => bound k)
  simp [Finset.sum_add_distrib] at total
  omega

end YoungSparse
