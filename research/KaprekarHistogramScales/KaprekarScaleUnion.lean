import KaprekarScaleApproximation

/-! Finite sampling bounds for disjoint families and the number of exponents below a cutoff. -/
namespace KaprekarScaleUnion
open Finset

theorem count_bounds {α ι : Type*} [DecidableEq α] (all : Finset α) (idx : Finset ι)
    (s : ι → Finset α) (P : α → Prop) [DecidablePred P]
    (sub : ∀ i∈idx, s i ⊆ all) (apart : (idx:Set ι).PairwiseDisjoint s) :
    (∑ i∈idx, ((s i).filter P).card) ≤ (all.filter P).card ∧
      (all.filter P).card ≤ (∑ i∈idx, ((s i).filter P).card) + (all.card - ∑ i∈idx, (s i).card) := by
  classical
  let core := idx.biUnion s
  have within : core ⊆ all := by
    intro x hx
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hx
    exact sub i hi mem
  have c : core.card = ∑ i∈idx, (s i).card := card_biUnion apart
  have accepted : (core.filter P).card = ∑ i∈idx, ((s i).filter P).card := by
    rw [show core = idx.biUnion s from rfl,filter_biUnion,card_biUnion]
    intro i hi j hj ne
    exact (apart hi hj ne).mono (filter_subset ..) (filter_subset ..)
  have cover : all.filter P ⊆ (core.filter P) ∪ (all \ core) := by
    intro x hx
    obtain ⟨h,p⟩ := mem_filter.mp hx
    by_cases g : x∈core
    · exact mem_union_left _ (mem_filter.mpr ⟨g,p⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,g⟩)
  have le := (card_le_card cover).trans (card_union_le ..)
  rw [card_sdiff_of_subset within,c,accepted] at le
  exact ⟨accepted ▸ card_le_card (filter_subset_filter (p:=P) within),le⟩

theorem fraction_bounds {α ι : Type*} [DecidableEq α] (all : Finset α) (idx : Finset ι)
    (s : ι → Finset α) (P : α → Prop) [DecidablePred P] (pos : 0 < all.card)
    (sub : ∀ i∈idx, s i ⊆ all) (apart : (idx:Set ι).PairwiseDisjoint s) :
    (∑ i∈idx, (((s i).filter P).card:ℚ) / all.card) ≤ ((all.filter P).card:ℚ) / all.card ∧
      ((all.filter P).card:ℚ) / all.card ≤ (∑ i∈idx, (((s i).filter P).card:ℚ) / all.card) +
        (1 - ∑ i∈idx, ((s i).card:ℚ) / all.card) := by
  classical
  have inside : idx.biUnion s ⊆ all := biUnion_subset_iff_forall_subset.mpr sub
  have tot := card_le_card inside
  rw [card_biUnion apart] at tot
  have cp : (0:ℚ) < all.card := by exact_mod_cast pos
  obtain ⟨lo,hi⟩ := count_bounds all idx s P sub apart
  simp only [← sum_div]
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast lo) cp.le
  · have high : ((all.filter P).card:ℚ) ≤
        (∑ i∈idx, (((s i).filter P).card:ℚ)) + (all.card - ∑ i∈idx, ((s i).card:ℚ)) := by
      have h := (Nat.cast_le (α:=ℚ)).mpr hi
      simpa only [Nat.cast_add,Nat.cast_sub tot,Nat.cast_sum] using h
    refine (div_le_div_of_nonneg_right high cp.le).trans_eq ?_
    rw [add_div,sub_div,div_self cp.ne']

theorem exponent_count (s p q : ℕ) (pos : 0 < q) :
    (∑ a∈range s, if a*q ≤ p then (1:ℚ) else 0) = (min s (p/q+1):ℕ) := by
  have eq : (range s).filter (fun a => a*q ≤ p) = range (min s (p/q+1)) := by
    ext a
    simp only [mem_filter,mem_range,lt_min_iff,← Nat.le_div_iff_mul_le pos]
    omega
  rw [sum_boole,eq,card_range]

end KaprekarScaleUnion
