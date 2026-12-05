import PointedWords
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

namespace LateGrowing

open Finset

noncomputable section

def words (A : Finset ℤ) : Finset (List ℤ) := A.toList.permutations.toFinset

theorem mem_words {A : Finset ℤ} {w : List ℤ} : w ∈ words A ↔ Covers A w := by
  simp only [words, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro hp
    exact Covers.perm (w := A.toList) ⟨A.nodup_toList, A.toList_toFinset⟩ hp.symm
  · intro hc
    apply List.perm_of_nodup_nodup_toFinset_eq hc.1 A.nodup_toList
    simp [hc.2]

theorem card_words (A : Finset ℤ) : (words A).card = A.card.factorial := by
  rw [words, List.toFinset_card_of_nodup (List.nodup_permutations _ A.nodup_toList),
    List.length_permutations, Finset.length_toList]

def weakWords (A : Finset ℤ) : Finset (List ℤ) := by classical exact (words A).filter Weak

def countWeak (A : Finset ℤ) : ℕ := (weakWords A).card

theorem mem_weakWords {A : Finset ℤ} {w : List ℤ} :
    w ∈ weakWords A ↔ Covers A w ∧ Weak w := by classical simp [weakWords, mem_words]

theorem Covers.length_eq {A : Finset ℤ} {w : List ℤ} (h : Covers A w) : w.length = A.card := by
  rw [← h.2, List.toFinset_card_of_nodup h.1]

def total (A : Finset ℤ) : ℤ := ∑ i ∈ A, i

theorem Covers.sum_eq {A : Finset ℤ} {w : List ℤ} (h : Covers A w) : w.sum = total A := by
  rw [total, ← h.2, List.sum_toFinset _ h.1]
  simp

theorem Covers.split {A : Finset ℤ} {u v : List ℤ} (h : Covers A (u ++ v)) :
    u.toFinset ⊆ A ∧ Covers u.toFinset u ∧ Covers (A \ u.toFinset) v := by
  have ⟨hu, hv, hd⟩ := List.nodup_append.mp h.1
  have ht := h.2
  simp only [List.toFinset_append] at ht
  refine ⟨ht ▸ Finset.subset_union_left, ⟨hu, rfl⟩, hv, ?_⟩
  rw [← ht]
  ext i
  simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro hi
    exact ⟨Or.inr hi, fun hi' => hd i hi' i hi rfl⟩
  · tauto

theorem Covers.join {A B : Finset ℤ} {u v : List ℤ} (hB : B ⊆ A)
    (hu : Covers B u) (hv : Covers (A \ B) v) : Covers A (u ++ v) := by
  refine ⟨List.nodup_append.mpr ⟨hu.1, hv.1, ?_⟩, ?_⟩
  · intro i hi j hj he
    subst j
    have hu' : i ∈ B := hu.2 ▸ List.mem_toFinset.mpr hi
    have hv' : i ∈ A \ B := hv.2 ▸ List.mem_toFinset.mpr hj
    exact (Finset.mem_sdiff.mp hv').2 hu'
  · rw [List.toFinset_append, hu.2, hv.2, Finset.union_comm, Finset.sdiff_union_of_subset hB]

def remnants (A : Finset ℤ) : Finset (Finset ℤ) :=
  A.powerset.filter (fun B => B ≠ A ∧ total B = 0)

theorem mem_remnants {A B : Finset ℤ} : B ∈ remnants A ↔ B ⊆ A ∧ B ≠ A ∧ total B = 0 := by
  simp [remnants]

theorem covers_nonempty {A B : Finset ℤ} {v : List ℤ} (hB : B ⊆ A) (hv : Covers (A \ B) v) :
    v ≠ [] ↔ B ≠ A := by
  rw [← List.length_pos_iff, hv.length_eq, Finset.card_sdiff_of_subset hB]
  constructor
  · intro h he
    rw [he] at h
    omega
  · intro h
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hB, h⟩)
    omega

theorem total_sdiff_zero {A B : Finset ℤ} (h : B ⊆ A) (ha : total A = 0) (hb : total B = 0) :
    total (A \ B) = 0 := by
  have he : total (A \ B) + total B = total A := Finset.sum_sdiff h
  omega

end

end LateGrowing
