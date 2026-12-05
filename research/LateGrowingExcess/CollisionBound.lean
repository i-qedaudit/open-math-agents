import OrderedSlices

namespace LateGrowing

open Finset

noncomputable section

private def equalPair (m s t : ℕ) (p : Fin s × Fin s) : Finset (Fin s → ℕ) :=
  if p.1 = p.2 then ∅ else (slice m s t).filter (fun f => f p.1 = f p.2)

private theorem equal_pair_bound (m s t : ℕ) (p : Fin s × Fin s) :
    (equalPair m s t p).card ≤ m^(s-2) := by
  classical
  obtain ⟨i,j⟩ := p
  by_cases hij : i=j
  · simp [equalPair, hij]
  let rem := ((univ : Finset (Fin s)).erase i).erase j
  let tag (f : Fin s → ℕ) (x : ↥rem) := f x.1
  have info {f : Fin s → ℕ} (h : f ∈ equalPair m s t (i,j)) :
      ((∀ x, f x < m) ∧ ∑ x, f x = t) ∧ f i = f j := by
    simpa [equalPair, hij, mem_slice] using h
  have hmap : Set.MapsTo tag (equalPair m s t (i,j)) (Fintype.piFinset (fun _ : ↥rem => range m)) := by
    intro f hf
    exact Fintype.mem_piFinset.mpr (fun x => mem_range.mpr ((info hf).1.1 x.1))
  have decomp (f : Fin s → ℕ) : (∑ x ∈ rem, f x) + f j + f i = ∑ x, f x := by
    rw [Finset.sum_erase_add _ _ (show j ∈ (univ : Finset (Fin s)).erase i by simp [Ne.symm hij]),
      Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have inj : (equalPair m s t (i,j) : Set (Fin s → ℕ)).InjOn tag := by
    intro f hf g hg he
    have hrest (x) (hx : x ∈ rem) : f x = g x := congrFun he ⟨x,hx⟩
    have hs : (∑ x ∈ rem, f x) = (∑ x ∈ rem, g x) := Finset.sum_congr rfl hrest
    have h₁ := decomp f
    have h₂ := decomp g
    obtain ⟨⟨_, hfSum⟩, hfPair⟩ := info hf
    obtain ⟨⟨_, hgSum⟩, hgPair⟩ := info hg
    rw [hs, hfSum, hfPair] at h₁
    rw [hgSum, hgPair] at h₂
    have hi : f i = g i := by omega
    have hj : f j = g j := by omega
    funext x
    by_cases hxi : x=i
    · simpa [hxi] using hi
    by_cases hxj : x=j
    · simpa [hxj] using hj
    exact hrest x (by simp [rem, hxi, hxj])
  have hc : rem.card=s-2 := by
    rw [Finset.card_erase_of_mem (show j ∈ (univ : Finset (Fin s)).erase i by simp [Ne.symm hij]),
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
    omega
  simpa [Fintype.card_piFinset, hc] using Finset.card_le_card_of_injOn tag hmap inj

theorem collision_bound (m s t : ℕ) :
    (slice m s t).card ≤ (orderedSlice m s t).card + s^2 * m^(s-2) := by
  classical
  have cover : slice m s t \ orderedSlice m s t ⊆
      (univ : Finset (Fin s × Fin s)).biUnion (equalPair m s t) := by
    intro f hf
    obtain ⟨hbox, hn⟩ := mem_sdiff.mp hf
    have hnin : ¬Function.Injective f := fun h => hn (mem_orderedSlice.mpr ⟨hbox,h⟩)
    simp only [Function.Injective] at hnin
    push Not at hnin
    obtain ⟨i,j,he,hij⟩ := hnin
    exact Finset.mem_biUnion.mpr ⟨(i,j), mem_univ _, by simp [equalPair, hij, hbox, he]⟩
  have hle : (slice m s t \ orderedSlice m s t).card ≤ s^2 * m^(s-2) := by
    calc
      _ ≤ _ := Finset.card_le_card cover
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin s × Fin s, m^(s-2) := Finset.sum_le_sum (fun p _ => equal_pair_bound m s t p)
      _ = _ := by simp [pow_two]
  have hsub : orderedSlice m s t ⊆ slice m s t := fun _ h => (mem_orderedSlice.mp h).1
  rw [Finset.card_sdiff_of_subset hsub] at hle
  have := Finset.card_le_card hsub
  omega

end

end LateGrowing
