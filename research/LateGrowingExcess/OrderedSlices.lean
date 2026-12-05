import BoxCoefficients
import LatticeParity
import Mathlib.Data.Fintype.Perm

namespace LateGrowing

open Finset

noncomputable section

def offsets (m s t : ℕ) : Finset (Finset ℕ) :=
  ((range m).powersetCard s).filter (fun U => ∑ i ∈ U, i = t)

theorem mem_offsets {m s t} {U : Finset ℕ} :
    U ∈ offsets m s t ↔ (U ⊆ range m ∧ U.card=s) ∧ ∑ i ∈ U, i=t := by simp [offsets]

def orderedSlice (m s t : ℕ) : Finset (Fin s → ℕ) := by
  classical exact (slice m s t).filter Function.Injective

theorem mem_orderedSlice {m s t} {f : Fin s → ℕ} :
    f ∈ orderedSlice m s t ↔ f ∈ slice m s t ∧ Function.Injective f := by classical simp [orderedSlice]

def supportSet {s : ℕ} (f : Fin s → ℕ) : Finset ℕ := univ.image f

theorem sum_support {s : ℕ} {f : Fin s → ℕ} (hf : Function.Injective f) :
    ∑ j ∈ supportSet f, j = ∑ i, f i := Finset.sum_image hf.injOn

private theorem support_words {m s t} {f : Fin s → ℕ} (hf : f ∈ orderedSlice m s t) :
    supportSet f ∈ offsets m s t := by
  obtain ⟨hs, hi⟩ := mem_orderedSlice.mp hf
  obtain ⟨hb, ht⟩ := mem_slice.mp hs
  refine mem_offsets.mpr ⟨⟨?_, by simp [supportSet, card_image_of_injective _ hi]⟩,
    (sum_support hi).trans ht⟩
  rintro _ hj
  obtain ⟨i, _, rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (hb i)

private theorem support_equiv {s : ℕ} {U : Finset ℕ} (e : Fin s ≃ U) :
    supportSet (fun i => (e i).1) = U := by
  ext x
  simp only [supportSet, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, h⟩ => h ▸ (e i).2, fun hx => ⟨e.symm ⟨x,hx⟩, by simp⟩⟩

private theorem support_fiber {m s t} {U : Finset ℕ} (hU : U ∈ offsets m s t) :
    ((orderedSlice m s t).filter (fun f => supportSet f = U)).card = s.factorial := by
  classical
  obtain ⟨⟨hsub, hc⟩, hsum⟩ := mem_offsets.mp hU
  let fiber := (orderedSlice m s t).filter (fun f => supportSet f = U)
  let toFiber (e : Fin s ≃ U) : ↥fiber := by
    refine ⟨fun i => (e i).1, Finset.mem_filter.mpr ⟨mem_orderedSlice.mpr ⟨mem_slice.mpr ⟨?_, ?_⟩, ?_⟩,
      support_equiv e⟩⟩
    · intro i
      exact mem_range.mp (hsub (e i).2)
    · rw [← sum_support (f := fun i => (e i).1) (Subtype.val_injective.comp e.injective), support_equiv e, hsum]
    · exact Subtype.val_injective.comp e.injective
  have hb : Function.Bijective toFiber := by
    constructor
    · intro e g h
      ext i
      exact congrFun (congrArg Subtype.val h) i
    · rintro ⟨f,hf⟩
      obtain ⟨hin, he⟩ := Finset.mem_filter.mp hf
      have hi := (mem_orderedSlice.mp hin).2
      have belongs (i) : f i ∈ U := he ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
      let lift (i) : U := ⟨f i, belongs i⟩
      have hl : Function.Bijective lift := by
        refine ⟨fun i j hh => hi (congrArg Subtype.val hh), ?_⟩
        intro x
        obtain ⟨i, _, hx⟩ := Finset.mem_image.mp (he.symm ▸ x.2 : x.1 ∈ supportSet f)
        exact ⟨i, Subtype.ext hx⟩
      exact ⟨Equiv.ofBijective lift hl, rfl⟩
  let e : Fin s ≃ U := Fintype.equivOfCardEq (by simp [hc])
  calc
    _ = Fintype.card (Fin s ≃ U) := by
      simpa only [Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective toFiber hb)).symm
    _ = Fintype.card (Equiv.Perm (Fin s)) :=
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm)
    _ = _ := by simp [Fintype.card_perm]

theorem ordered_count (m s t : ℕ) : (orderedSlice m s t).card = (offsets m s t).card * s.factorial := by
  rw [Finset.card_eq_sum_card_fiberwise (f := supportSet) (t := offsets m s t) (fun _ h => support_words h)]
  calc
    _ = ∑ _ ∈ offsets m s t, s.factorial := Finset.sum_congr rfl (fun _ h => support_fiber h)
    _ = _ := by simp

def CenteredTarget (m s t : ℕ) : Prop := 2*(t:ℤ) = (s:ℤ)*((m:ℤ)-1)

theorem letter_injective (m : ℕ) : Function.Injective (letter m) := by
  intro i j h
  unfold letter at h
  omega

theorem total_image_letters (m : ℕ) (U : Finset ℕ) :
    total (U.image (letter m)) = (U.card:ℤ)*((m:ℤ)-1)-2*(∑ i ∈ U, i : ℕ) := by
  rw [total, Finset.sum_image (letter_injective m).injOn]
  simp [letter, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem alphabet_offsets {m s t : ℕ} (ht : CenteredTarget m s t) :
    (offsets m s t).image (fun U => U.image (letter m)) = zeroSets (alphabet m) s := by
  unfold CenteredTarget at ht
  ext B
  constructor
  · intro h
    obtain ⟨U, hU, rfl⟩ := mem_image.mp h
    obtain ⟨⟨hb,hc⟩,hs⟩ := mem_offsets.mp hU
    refine mem_zeroSets.mpr ⟨⟨?_, by simp [card_image_of_injective _ (letter_injective m), hc]⟩, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact mem_alphabet.mpr ⟨i, mem_range.mp (hb hi), rfl⟩
    · rw [total_image_letters, hc, hs]
      omega
  · intro h
    obtain ⟨⟨hb,hc⟩,hz⟩ := mem_zeroSets.mp h
    let U := (range m).filter (fun i => letter m i ∈ B)
    have him : U.image (letter m) = B := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i, hi, he⟩ := mem_alphabet.mp (hb hx)
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, he.symm ▸ hx⟩, he⟩
    have hcard : U.card = s := by
      rw [← card_image_of_injective U (letter_injective m), him, hc]
    have hsum := total_image_letters m U
    rw [him, hz, hcard] at hsum
    exact mem_image.mpr ⟨U, mem_offsets.mpr ⟨⟨Finset.filter_subset .., hcard⟩, by omega⟩, him⟩

theorem central_ordered_count {m s t : ℕ} (ht : CenteredTarget m s t) :
    (orderedSlice m s t).card = (zeroSets (alphabet m) s).card * s.factorial := by
  rw [ordered_count, ← alphabet_offsets ht, Finset.card_image_of_injective _ (Finset.image_injective (letter_injective m))]

end

end LateGrowing
