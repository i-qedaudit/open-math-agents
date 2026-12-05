import OrderedSlices

namespace LateGrowing

open Finset

noncomputable section

abbrev Pattern := (_ : Finset ℕ) × Finset ℕ
abbrev PairCode := (_ : Pattern) × Finset ℕ

def indicesSum (S : Finset ℕ) : ℕ := ∑ i ∈ S, i

def lowerHalf (n : ℕ) (U : Finset ℕ) := (range n).filter (fun i => i ∈ U)
def upperHalf (n : ℕ) (U : Finset ℕ) := (range n).filter (fun i => n+i ∈ U)
def glueHalves (n : ℕ) (L H : Finset ℕ) := L ∪ H.image (fun i => n+i)

def codeOf (n : ℕ) (U : Finset ℕ) : PairCode :=
  let L := lowerHalf n U
  let H := upperHalf n U
  ⟨⟨L ∩ H, (L \ H) ∪ (H \ L)⟩, H \ L⟩

def validCode (n : ℕ) (c : PairCode) : Prop :=
  c.1.1 ⊆ range n ∧ c.1.2 ⊆ range n ∧ Disjoint c.1.1 c.1.2 ∧ c.2 ⊆ c.1.2

def expandCode (n : ℕ) (c : PairCode) : Finset ℕ :=
  glueHalves n (c.1.1 ∪ (c.1.2 \ c.2)) (c.1.1 ∪ c.2)

theorem halves_glue {n : ℕ} {L H : Finset ℕ} (hl : L ⊆ range n) (hh : H ⊆ range n) :
    lowerHalf n (glueHalves n L H) = L ∧ upperHalf n (glueHalves n L H) = H := by
  constructor
  · ext x
    simp only [lowerHalf, glueHalves, mem_filter, mem_range, mem_union, mem_image]
    constructor
    · rintro ⟨hx, h | ⟨i,_,he⟩⟩
      · exact h
      · omega
    · intro hx
      exact ⟨mem_range.mp (hl hx), Or.inl hx⟩
  · ext x
    simp only [upperHalf, glueHalves, mem_filter, mem_range, mem_union, mem_image, Nat.add_right_inj,
      exists_eq_right]
    constructor
    · rintro ⟨_, h | h⟩
      · have := mem_range.mp (hl h)
        omega
      · exact h
    · intro hx
      exact ⟨mem_range.mp (hh hx), Or.inr hx⟩

theorem glue_halves {n : ℕ} {U : Finset ℕ} (hu : U ⊆ range (2*n)) :
    glueHalves n (lowerHalf n U) (upperHalf n U) = U := by
  ext x
  simp only [glueHalves, lowerHalf, upperHalf, mem_union, mem_filter, mem_range, mem_image]
  constructor
  · rintro (⟨_, hx⟩ | ⟨i, ⟨_, hx⟩, rfl⟩) <;> exact hx
  · intro hx
    have hlt := mem_range.mp (hu hx)
    by_cases h : x<n
    · exact Or.inl ⟨h,hx⟩
    · have he : n+(x-n)=x := by omega
      exact Or.inr ⟨x-n, ⟨by omega, he.symm ▸ hx⟩, he⟩

theorem codeOf_valid (n : ℕ) (U : Finset ℕ) : validCode n (codeOf n U) := by
  have hl : lowerHalf n U ⊆ range n := Finset.filter_subset ..
  have hh : upperHalf n U ⊆ range n := Finset.filter_subset ..
  refine ⟨Finset.inter_subset_left.trans hl, Finset.union_subset (Finset.sdiff_subset.trans hl)
    (Finset.sdiff_subset.trans hh), ?_, Finset.subset_union_right⟩
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [codeOf, mem_inter, mem_union, mem_sdiff] at hx hy
  tauto

theorem expand_codeOf {n : ℕ} {U : Finset ℕ} (hu : U ⊆ range (2*n)) :
    expandCode n (codeOf n U) = U := by
  rw [← glue_halves hu]
  conv_lhs => rw [glue_halves hu]
  unfold expandCode codeOf
  congr 1 <;> ext x <;> simp only [mem_union, mem_inter, mem_sdiff] <;> tauto

theorem codeOf_expand {n : ℕ} {c : PairCode} (hc : validCode n c) : codeOf n (expandCode n c) = c := by
  obtain ⟨⟨D,J⟩,P⟩ := c
  obtain ⟨hD,hJ,hd,hP⟩ := hc
  change D ⊆ range n at hD
  change J ⊆ range n at hJ
  change Disjoint D J at hd
  change P ⊆ J at hP
  have hh := halves_glue (L := D ∪ (J \ P)) (Finset.union_subset hD (Finset.sdiff_subset.trans hJ))
    (Finset.union_subset hD (hP.trans hJ))
  simp only [codeOf, expandCode, hh.1, hh.2, Sigma.mk.injEq, heq_eq_eq]
  have d (x) : x ∈ D → x ∉ J := fun h => Finset.disjoint_left.mp hd h
  constructor
  · constructor <;> ext x <;> simp only [mem_union, mem_sdiff, mem_inter] <;> specialize d x <;>
      have h := @hP x <;> tauto
  · ext x
    simp only [mem_sdiff, mem_union]
    specialize d x
    have h := @hP x
    tauto

theorem expand_subset {n : ℕ} {c : PairCode} (hc : validCode n c) : expandCode n c ⊆ range (2*n) := by
  intro x hx
  obtain ⟨hD,hJ,_,hP⟩ := hc
  change x ∈ (c.1.1 ∪ (c.1.2 \ c.2)) ∪ (c.1.1 ∪ c.2).image (fun i => n+i) at hx
  rcases mem_union.mp hx with hl | hh
  · have h := Finset.union_subset hD (Finset.sdiff_subset.trans hJ) hl
    exact mem_range.mpr (by have := mem_range.mp h; omega)
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hh
    have h := Finset.union_subset hD (hP.trans hJ) hi
    exact mem_range.mpr (by have := mem_range.mp h; omega)

theorem translate_injective (n : ℕ) : Function.Injective (fun i : ℕ => n+i) := fun _ _ => Nat.add_left_cancel

private theorem halves_disjoint {n : ℕ} {L H : Finset ℕ} (hl : L ⊆ range n) :
    Disjoint L (H.image (fun i => n+i)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  have := mem_range.mp (hl hx)
  omega

theorem expand_card {n : ℕ} {c : PairCode} (hc : validCode n c) :
    (expandCode n c).card = 2*c.1.1.card+c.1.2.card := by
  obtain ⟨hD,hJ,hd,hP⟩ := hc
  rw [expandCode, glueHalves, Finset.card_union_of_disjoint
    (halves_disjoint (Finset.union_subset hD (Finset.sdiff_subset.trans hJ))),
    Finset.card_image_of_injective _ (translate_injective n),
    Finset.card_union_of_disjoint (hd.mono_right Finset.sdiff_subset),
    Finset.card_union_of_disjoint (hd.mono_right hP), Finset.card_sdiff_of_subset hP]
  have := Finset.card_le_card hP
  omega

theorem expand_sum {n : ℕ} {c : PairCode} (hc : validCode n c) :
    indicesSum (expandCode n c) = 2*indicesSum c.1.1 + indicesSum c.1.2 + n*c.1.1.card + n*c.2.card := by
  obtain ⟨hD,hJ,hd,hP⟩ := hc
  have hdiff : indicesSum (c.1.2 \ c.2)+indicesSum c.2=indicesSum c.1.2 := Finset.sum_sdiff hP
  unfold indicesSum at hdiff ⊢
  rw [expandCode, glueHalves, Finset.sum_union
    (halves_disjoint (Finset.union_subset hD (Finset.sdiff_subset.trans hJ))),
    Finset.sum_image (translate_injective n).injOn, Finset.sum_add_distrib]
  simp only [Finset.sum_union (hd.mono_right Finset.sdiff_subset), Finset.sum_union (hd.mono_right hP),
    Finset.sum_const, nsmul_eq_mul]
  rw [Nat.mul_comm n c.1.1.card, Nat.mul_comm n c.2.card]
  simp only [Nat.cast_id]
  omega

end

end LateGrowing
