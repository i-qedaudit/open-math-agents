import LatePermutations

namespace LateGrowing

open Finset

noncomputable section

def letter (m i : ℕ) : ℤ := (m:ℤ)-1-2*(i:ℤ)

theorem mem_alphabet {m : ℕ} {x : ℤ} : x ∈ alphabet m ↔ ∃ i<m, letter m i = x := by
  simp only [alphabet, labels, List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by unfold letter center; ring⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(i:ℤ)+1, ⟨i,hi,rfl⟩, by unfold letter center; ring⟩

theorem total_lattice {m : ℕ} (B : Finset ℤ) (hB : B ⊆ alphabet m) :
    ∃ t : ℤ, total B = (B.card:ℤ)*((m:ℤ)-1)+2*t := by
  induction B using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x B hx ih =>
    obtain ⟨t, ht⟩ := ih (Finset.insert_subset_iff.mp hB).2
    obtain ⟨i, _, he⟩ := mem_alphabet.mp (Finset.insert_subset_iff.mp hB).1
    refine ⟨t-i, ?_⟩
    rw [total, Finset.sum_insert hx, ← total, ht, Finset.card_insert_of_notMem hx, ← he, letter]
    push_cast
    ring

theorem forbidden_size (r k : ℕ) : zeroSets (alphabet (2*r+2)) (2*k+1) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro B hB
  obtain ⟨⟨hsub, hc⟩, hz⟩ := mem_zeroSets.mp hB
  obtain ⟨t, he⟩ := total_lattice B hsub
  rw [hz, hc] at he
  push_cast at he
  ring_nf at he
  omega

theorem forbidden_probability (r k : ℕ) : zeroProbability (alphabet (2*r+2)) (2*k+1) = 0 := by
  simp [zeroProbability, forbidden_size]

theorem middle_letter (r : ℕ) : (0:ℤ) ∈ alphabet (2*r+1) := by
  apply mem_alphabet.mpr
  exact ⟨r, by omega, by simp [letter]⟩

theorem odd_singletons (r : ℕ) : zeroSets (alphabet (2*r+1)) 1 = {{0}} := by
  ext B
  rw [mem_zeroSets, mem_singleton]
  constructor
  · rintro ⟨⟨_, hc⟩, ht⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
    simpa [total] using ht
  · rintro rfl
    simp [middle_letter, total]

theorem odd_singleton_probability (r : ℕ) :
    ((2*r+1 : ℕ):ℝ)*zeroProbability (alphabet (2*r+1)) 1 = 1 := by
  have hp : (2*(r:ℝ)+1) ≠ 0 := by positivity
  simp [zeroProbability, odd_singletons, hp]

private def pairAt (m i : ℕ) : Finset ℤ := {letter m i, -letter m i}

private theorem positive_letter {m i : ℕ} (hi : i < m/2) : 0 < letter m i := by
  unfold letter
  omega

theorem opposite_letter {m i : ℕ} (hi : i < m) : -letter m i ∈ alphabet m := by
  apply mem_alphabet.mpr
  refine ⟨m-1-i, by omega, ?_⟩
  unfold letter
  omega

theorem pair_count (m : ℕ) : (zeroSets (alphabet m) 2).card = m/2 := by
  classical
  have he : (range (m/2)).image (pairAt m) = zeroSets (alphabet m) 2 := by
    ext B
    constructor
    · rintro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      have hi' := mem_range.mp hi
      have hx := positive_letter hi'
      have hin : i < m := by omega
      have hne : letter m i ≠ -letter m i := by omega
      apply mem_zeroSets.mpr
      exact ⟨⟨(Finset.insert_subset_iff.mpr ⟨mem_alphabet.mpr ⟨i,hin,rfl⟩, Finset.singleton_subset_iff.mpr (opposite_letter hin)⟩),
        by simp [pairAt, hne]⟩, by simp [total, pairAt, hne]⟩
    · intro h
      obtain ⟨⟨hsub, hc⟩, hz⟩ := mem_zeroSets.mp h
      obtain ⟨x,y,hne,rfl⟩ := Finset.card_eq_two.mp hc
      have hxy : x+y=0 := by simpa [total, hne] using hz
      have fromPos (u v : ℤ) (hu : 0<u) (hval : u+v=0) (hb : u ∈ alphabet m) :
          {u,v} ∈ (range (m/2)).image (pairAt m) := by
        obtain ⟨i, _, hi⟩ := mem_alphabet.mp hb
        exact Finset.mem_image.mpr ⟨i, mem_range.mpr (by unfold letter at hi; omega), by
          rw [pairAt, hi, show -u=v by omega]⟩
      by_cases hp : 0<x
      · exact fromPos x y hp hxy (hsub (by simp))
      · rw [Finset.pair_comm]
        exact fromPos y x (by omega) (by omega) (hsub (by simp))
  rw [← he, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj he
  have hpi := positive_letter (mem_range.mp hi)
  have hpj := positive_letter (mem_range.mp hj)
  have hmem : letter m i ∈ pairAt m j := he ▸ (show letter m i ∈ pairAt m i by simp [pairAt])
  simp only [pairAt, mem_insert, mem_singleton] at hmem
  unfold letter at hmem hpi hpj
  omega

theorem pair_probability (m : ℕ) :
    zeroProbability (alphabet m) 2 = (m/2 : ℕ) / (m.choose 2 : ℝ) := by
  simp [zeroProbability, pair_count]

end

end LateGrowing
