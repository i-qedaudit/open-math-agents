import BlockPermutations
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Ring.Parity

namespace SignedReturns

open scoped BigOperators Classical

def reflected {N : ℕ} (A : Finset (Fin N)) : Finset (Fin N) := A.map Fin.revPerm.toEmbedding

def closed {N : ℕ} (A : Finset (Fin N)) : Prop := ∀ i : Fin N, i.rev ∈ A ↔ i ∈ A

theorem mem_reflected {N : ℕ} {A : Finset (Fin N)} {i : Fin N} :
    i ∈ reflected A ↔ i.rev ∈ A := Finset.mem_map_equiv

theorem closed_compl {N : ℕ} {A : Finset (Fin N)} (h : closed A) : closed Aᶜ := by
  intro i
  simp only [Finset.mem_compl, h i]

def lower (N : ℕ) : Finset (Fin N) := Finset.univ.map (Fin.castLEEmb (Nat.div_le_self N 2))

def middle (N : ℕ) : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i = i.rev

theorem lower_mem {N : ℕ} (i : Fin N) : i ∈ lower N ↔ i.val < N/2 := by
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    exact ha ▸ a.isLt
  · intro h
    exact Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩

theorem lower_card (N : ℕ) : (lower N).card = N/2 := by simp [lower]

theorem middle_mem {N : ℕ} (i : Fin N) : i ∈ middle N ↔ i = i.rev := by simp [middle]

theorem middle_card (N : ℕ) : (middle N).card = N%2 := by
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' N
  · have he : middle (2*q) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hh := congrArg Fin.val ((middle_mem i).mp hi)
      simp [Fin.rev] at hh
      omega
    simp [he]
  · let c : Fin (2*q+1) := ⟨q, by omega⟩
    have he : middle (2*q+1) = {c} := by
      ext i
      rw [middle_mem, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
      change i.val = 2*q+1-(i.val+1) ↔ i.val=q
      omega
    simp [he]

theorem locations {N : ℕ} (i : Fin N) : i ∈ lower N ∨ i ∈ middle N ∨ i.rev ∈ lower N := by
  rw [lower_mem, middle_mem, lower_mem, Fin.ext_iff]
  change i.val < N/2 ∨ i.val = N-(i.val+1) ∨ N-(i.val+1) < N/2
  omega

theorem lower_disjoint_mirror {N : ℕ} {i : Fin N} (h : i ∈ lower N) : i.rev ∉ lower N := by
  rw [lower_mem] at h ⊢
  change ¬N-(i.val+1) < N/2
  omega

theorem middle_not_lower {N : ℕ} {i : Fin N} (h : i ∈ middle N) : i ∉ lower N := by
  intro hl
  have he := (middle_mem i).mp h
  exact (lower_disjoint_mirror hl) (he ▸ hl)

def doubleSet {N : ℕ} (A : Finset (Fin N)) : Finset (Fin N) := A ∪ reflected A

theorem double_closed {N : ℕ} (A : Finset (Fin N)) : closed (doubleSet A) := by
  intro i
  simp only [doubleSet, Finset.mem_union, mem_reflected, Fin.rev_rev, or_comm]

theorem double_card {N : ℕ} (A : Finset (Fin N)) (h : A ⊆ lower N) :
    (doubleSet A).card = 2*A.card := by
  have hd : Disjoint A (reflected A) := by
    apply Finset.disjoint_left.mpr
    intro i hi hr
    exact (lower_disjoint_mirror (h hi)) (h (mem_reflected.mp hr))
  rw [doubleSet, Finset.card_union_of_disjoint hd, reflected, Finset.card_map, two_mul]

theorem double_mid_disjoint {N : ℕ} (A : Finset (Fin N)) (h : A ⊆ lower N) :
    Disjoint (doubleSet A) (middle N) := by
  apply Finset.disjoint_left.mpr
  intro i hi hm
  rcases Finset.mem_union.mp hi with ha | hb
  · exact middle_not_lower hm (h ha)
  · have he := (middle_mem i).mp hm
    exact middle_not_lower hm (h (he ▸ mem_reflected.mp hb))

theorem closed_decomposition {N : ℕ} (S : Finset (Fin N)) (hs : closed S) :
    S = doubleSet (S ∩ lower N) ∪ (S ∩ middle N) := by
  ext i
  simp only [doubleSet, Finset.mem_union, Finset.mem_inter, mem_reflected, hs i]
  have h := locations i
  tauto

noncomputable def includeMiddle {N : ℕ} (m : ℕ) (A : Finset (Fin N)) : Finset (Fin N) :=
  doubleSet A ∪ (if m%2 = 1 then middle N else ∅)

theorem pack_closed {N : ℕ} (m : ℕ) (A : Finset (Fin N)) : closed (includeMiddle m A) := by
  intro i
  unfold includeMiddle
  simp only [Finset.mem_union, double_closed A i]
  by_cases h : m%2 = 1
  · rw [if_pos h]
    apply or_congr Iff.rfl
    rw [middle_mem, middle_mem, Fin.rev_rev]
    exact eq_comm
  · rw [if_neg h]
    simp

theorem pack_lower {N : ℕ} (m : ℕ) (A : Finset (Fin N)) (h : A ⊆ lower N) :
    includeMiddle m A ∩ lower N = A := by
  ext i
  by_cases hm : m%2 = 1 <;> simp only [includeMiddle, hm, if_true, if_false, doubleSet,
    Finset.mem_inter, Finset.mem_union, mem_reflected, Finset.notMem_empty, or_false]
  all_goals
    have ha : i ∈ A → i ∈ lower N := fun hi => h hi
    have hb : i.rev ∈ A → i ∉ lower N := fun hi hl => lower_disjoint_mirror hl (h hi)
    have hc : i ∈ middle N → i ∉ lower N := middle_not_lower
    tauto

theorem pack_card {N m : ℕ} (A : Finset (Fin N)) (h : A ⊆ lower N) (ha : A.card = m/2)
    (hp : m%2 ≤ N%2) : (includeMiddle m A).card = m := by
  by_cases hm : m%2 = 1
  · rw [includeMiddle, if_pos hm, Finset.card_union_of_disjoint (double_mid_disjoint A h),
      double_card A h, ha, middle_card]
    omega
  · rw [includeMiddle, if_neg hm, Finset.union_empty, double_card A h, ha]
    omega

theorem closed_sizes {N m : ℕ} (S : Finset (Fin N)) (hs : closed S) (hc : S.card=m) :
    (S ∩ lower N).card = m/2 ∧ (S ∩ middle N).card = m%2 ∧ m%2 ≤ N%2 := by
  have hlo : S ∩ lower N ⊆ lower N := Finset.inter_subset_right
  have hm := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := middle N))
  rw [middle_card] at hm
  have hd : Disjoint (doubleSet (S ∩ lower N)) (S ∩ middle N) :=
    (double_mid_disjoint _ hlo).mono_right Finset.inter_subset_right
  have hh := congrArg Finset.card (closed_decomposition S hs)
  rw [Finset.card_union_of_disjoint hd, double_card _ hlo, hc] at hh
  omega

theorem repack {N m : ℕ} (S : Finset (Fin N)) (hs : closed S) (hc : S.card=m) :
    includeMiddle m (S ∩ lower N) = S := by
  obtain ⟨_, hmid, _⟩ := closed_sizes S hs hc
  rw [includeMiddle]
  conv_rhs => rw [closed_decomposition S hs]
  congr 1
  by_cases hp : m%2 = 1
  · rw [if_pos hp]
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    rw [hmid, middle_card]
    omega
  · rw [if_neg hp]
    exact (Finset.card_eq_zero.mp (by omega : (S ∩ middle N).card = 0)).symm

end SignedReturns
