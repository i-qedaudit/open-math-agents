import UniformRatio

namespace LateGrowing

open Finset

noncomputable section

def reducible (B : Finset ℤ) : Prop := ∃ C ⊆ B, C ≠ ∅ ∧ C ≠ B ∧ total C = 0

def badSets (A : Finset ℤ) (s : ℕ) : Finset (Finset ℤ) := by
  classical exact (zeroSets A s).filter reducible

theorem mem_badSets {A B : Finset ℤ} {s : ℕ} :
    B ∈ badSets A s ↔ B ∈ zeroSets A s ∧ reducible B := by classical simp [badSets]

private def restore (p : (_ : Finset ℤ) × Finset ℤ) : Finset ℤ :=
  insert (-total p.2) (insert (-total (p.1 \ p.2)) p.1)

theorem bad_count_bound (A : Finset ℤ) (k : ℕ) :
    (badSets A (k+2)).card ≤ A.card.choose k * 2^k := by
  classical
  let codes := (A.powersetCard k).sigma (fun U => U.powerset)
  have cover : badSets A (k+2) ⊆ codes.image restore := by
    intro B hB
    obtain ⟨hz, C, hCB, hC, hne, htC⟩ := mem_badSets.mp hB
    obtain ⟨⟨hBA, hcard⟩, htB⟩ := mem_zeroSets.mp hz
    let D := B \ C
    have htD : total D = 0 := total_sdiff_zero hCB htB htC
    have hd : Disjoint C D := Finset.disjoint_left.mpr (fun _ hx h => (Finset.mem_sdiff.mp h).2 hx)
    have hD : D.Nonempty := Finset.sdiff_nonempty.mpr (fun h => hne (Subset.antisymm hCB h))
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hC
    obtain ⟨j, hj⟩ := hD
    let P := C.erase i
    let Q := D.erase j
    let U := P ∪ Q
    have hd' : Disjoint P Q := hd.mono (Finset.erase_subset ..) (Finset.erase_subset ..)
    have hall : C ∪ D = B := by rw [Finset.union_comm, Finset.sdiff_union_of_subset hCB]
    have hsize : U.card = k := by
      have whole := Finset.card_union_of_disjoint hd
      rw [hall, hcard] at whole
      have hcpos := Finset.card_pos.mpr ⟨i, hi⟩
      have hdpos := Finset.card_pos.mpr ⟨j, hj⟩
      rw [Finset.card_union_of_disjoint hd', Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hj]
      omega
    have hUA : U ⊆ A := Finset.union_subset ((Finset.erase_subset ..).trans (hCB.trans hBA))
      ((Finset.erase_subset ..).trans (Finset.sdiff_subset.trans hBA))
    have hdiff : U \ P = Q := by
      ext x
      simp only [U, mem_sdiff, mem_union]
      have h : x ∈ P → x ∉ Q := fun hx => Finset.disjoint_left.mp hd' hx
      tauto
    have hsumP : -total P = i := by
      have h : total P+i = 0 := (Finset.sum_erase_add C (fun x => x) hi).trans htC
      omega
    have hsumQ : -total Q = j := by
      have h : total Q+j = 0 := (Finset.sum_erase_add D (fun x => x) hj).trans htD
      omega
    refine Finset.mem_image.mpr ⟨⟨U,P⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨hUA,hsize⟩, Finset.mem_powerset.mpr Finset.subset_union_left⟩, ?_⟩
    change insert (-total P) (insert (-total (U \ P)) U) = B
    rw [hdiff, hsumP, hsumQ, ← hall]
    ext x
    change x ∈ insert i (insert j (C.erase i ∪ D.erase j)) ↔ x ∈ C ∪ D
    simp only [mem_insert, mem_union, mem_erase]
    grind
  calc
    _ ≤ (codes.image restore).card := Finset.card_le_card cover
    _ ≤ codes.card := Finset.card_image_le
    _ = _ := by
      rw [Finset.card_sigma]
      simp_rw [Finset.card_powerset]
      calc
        _ = ∑ _ ∈ A.powersetCard k, 2^k := Finset.sum_congr rfl (fun U hU => by
          rw [(Finset.mem_powersetCard.mp hU).2])
        _ = _ := by simp [Finset.card_powersetCard]

theorem bad_singleton (A : Finset ℤ) : badSets A 1 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro B hB
  obtain ⟨hz, C, hsub, hne, hproper, _⟩ := mem_badSets.mp hB
  have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hproper⟩)
  have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hsize := (mem_zeroSets.mp hz).1.2
  omega

theorem mass_error {A : Finset ℤ} {s : ℕ} (hp : 0<s) :
    0 ≤ mass A s - zeroProbability A s ∧
    mass A s - zeroProbability A s ≤ 63 * (badSets A s).card / A.card.choose s := by
  classical
  have equality : mass A s - zeroProbability A s =
      (∑ B ∈ zeroSets A s, (ratio B - 1)) / A.card.choose s := by
    rw [mass, zeroProbability, ← sub_div, Finset.sum_sub_distrib]
    simp
  rw [equality]
  have nonneg {B} (hB : B ∈ zeroSets A s) : 0 ≤ ratio B-1 := by
    obtain ⟨⟨_, hb⟩, hz⟩ := mem_zeroSets.mp hB
    linarith [one_le_ratio hz (show 0 < B.card by omega)]
  have bd (B) (hB : B ∈ zeroSets A s) :
      ratio B - 1 ≤ if reducible B then 63 else 0 := by
    obtain ⟨⟨_, hb⟩, hz⟩ := mem_zeroSets.mp hB
    split_ifs with hr
    · linarith [ratio_uniform B hz]
    · rw [ratio_eq_one_of_no_block hz (by omega) (fun C hC he hn ht => hr ⟨C,hC,he,hn,ht⟩)]
      norm_num
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ h => nonneg h) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)⟩
  calc
    _ ≤ ∑ B ∈ zeroSets A s, (if reducible B then (63:ℝ) else 0) := Finset.sum_le_sum bd
    _ = _ := by simp [← Finset.sum_filter, badSets, mul_comm]

end

end LateGrowing
