import Mathlib

/-! The separator coordinates and the two outer strips of a line. -/
namespace RectResidues
open Finset

/-- A maximal line has t separators and t+1 words of length k. -/
def span (k t : ℕ) : ℕ := (k+1)*t+k

def separators (k t : ℕ) : Finset ℕ :=
  (range (span k t)).filter fun i => i%(k+1)=k

def ordinary (k t : ℕ) : Finset ℕ := range (span k t) \ separators k t

def nearEnd (k n i : ℕ) : Prop := i<n ∧ (i<k ∨ n ≤ i+k)

theorem block_residue (k j : ℕ) {r : ℕ} (hr : r ≤ k) : ((k+1)*j+r)%(k+1)=r := by
  simp [Nat.add_mod, Nat.mod_eq_of_lt (show r<k+1 by omega)]

theorem split_index (k i : ℕ) : (k+1)*(i/(k+1))+i%(k+1)=i := by
  simpa only [Nat.add_comm] using Nat.mod_add_div i (k+1)

theorem quotient_le {k t i : ℕ} (hi : i < span k t) : i/(k+1) ≤ t := by
  have h : i < (t+1)*(k+1) := by unfold span at hi; rw [Nat.succ_mul,Nat.mul_comm t]; omega
  have hq : i/(k+1)<t+1 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).2 h
  exact Nat.le_of_lt_succ hq

theorem mem_separators {k t i : ℕ} : i ∈ separators k t ↔ i<span k t ∧ i%(k+1)=k := by
  simp [separators]

theorem mem_ordinary {k t i : ℕ} : i ∈ ordinary k t ↔ i<span k t ∧ i%(k+1) ≠ k := by
  simp [ordinary,separators]
  tauto

theorem separator_image (k t : ℕ) :
    separators k t = (range t).image (fun j => (k+1)*j+k) := by
  ext i
  rw [mem_separators,mem_image]
  constructor
  · rintro ⟨hi,e⟩
    have q := quotient_le hi
    have eq := split_index k i
    rw [e] at eq
    have ne : i/(k+1) ≠ t := by
      intro ht
      rw [ht] at eq
      exact (Nat.ne_of_lt hi) (by simpa only [span] using eq.symm)
    exact ⟨_,mem_range.mpr (by omega : i/(k+1)<t),eq⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) (Nat.succ_pos k)) k,
      block_residue k j (le_refl k)⟩

theorem separator_card (k t : ℕ) : (separators k t).card=t := by
  rw [separator_image,card_image_of_injective,card_range]
  intro i j e
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (Nat.add_right_cancel e)

theorem separator_subset {k s t : ℕ} (h : s ≤ t) : separators k s ⊆ separators k t := by
  rw [separator_image,separator_image]
  exact image_subset_image (range_mono h)

theorem ordinary_card (k t : ℕ) : (ordinary k t).card=k*(t+1) := by
  have h := card_sdiff_add_card_eq_card (filter_subset (fun i => i%(k+1)=k) (range (span k t)))
  change (ordinary k t).card + (separators k t).card = _ at h
  rw [separator_card,card_range,span,Nat.succ_mul] at h
  rw [Nat.mul_succ]
  omega

theorem same_separated {k i j : ℕ} (lt : i<j) (eq : i%(k+1)=j%(k+1)) : i+k+1 ≤ j := by
  have dv := (Nat.modEq_iff_dvd' (n:=k+1) lt.le).mp eq
  have le := Nat.le_of_dvd (show 0<j-i by omega) dv
  omega

theorem near_ordinary {k t i : ℕ} (near : nearEnd k (span k t) i) : i ∈ ordinary k t := by
  obtain ⟨hi,left|right⟩ := near
  · exact mem_ordinary.mpr ⟨hi,by rw [Nat.mod_eq_of_lt (show i<k+1 by omega)]; omega⟩
  · refine mem_ordinary.mpr ⟨hi,?_⟩
    let b := (k+1)*t
    change i<b+k at hi
    change b+k ≤ i+k at right
    have decomp : i=b+(i-b) := by omega
    have eq := block_residue k t (show i-b ≤ k by omega)
    change (b+(i-b))%(k+1)=i-b at eq
    rw [←decomp] at eq
    omega

end RectResidues
