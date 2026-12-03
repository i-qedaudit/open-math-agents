import A182126Score120

/-! Bounds at square-indexed checkpoints propagate to every intermediate prefix. -/

namespace A182126Wraps
open Finset OeisA182126

theorem hits_monotone (f : ℕ → ℕ) {x y : ℕ} (h : x ≤ y) (v : ℕ) :
    hits f x v ⊆ hits f y v := by
  intro i hi
  obtain ⟨hr, hf⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le h), hf⟩

theorem hits_increment (f : ℕ → ℕ) {x y : ℕ} (_h : x ≤ y) (v : ℕ) :
    (hits f y v).card ≤ (hits f x v).card + (y-x) := by
  have sub : hits f y v ⊆ hits f x v ∪ Ico x y := by
    intro i hi
    obtain ⟨hr,hf⟩ := mem_filter.mp hi
    by_cases early : i < x
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_range.mpr early,hf⟩))
    · exact mem_union.mpr (Or.inr (mem_Ico.mpr ⟨Nat.le_of_not_gt early,mem_range.mp hr⟩))
  simpa only [Nat.card_Ico] using (card_le_card sub).trans (card_union_le _ _)

theorem square_checkpoint {x j bad good : ℕ} (lo : j^2 ≤ x) (hi : x < (j+1)^2)
    (hmode : IsMostFrequent x bad)
    (hgap : ((hits gapProduct (j^2) bad).card : ℝ) + ((2*j+1:ℕ):ℝ) +
       (if good=120 then (4:ℝ) else 8)*Real.sqrt (prime ((j+1)^2+2)) <
       ((hits gapProduct (j^2) good).card : ℝ)) : False := by
  have increm := hits_increment gapProduct lo bad
  have distance : x-j^2 ≤ 2*j+1 := by
    have upper : x ≤ j^2 + (2*j+1) := by nlinarith
    omega
  have hb : ((hits gapProduct x bad).card : ℝ) ≤
      (hits gapProduct (j^2) bad).card + ((2*j+1:ℕ):ℝ) := by
    exact_mod_cast increm.trans (Nat.add_le_add_left distance _)
  have hg : ((hits gapProduct (j^2) good).card : ℝ) ≤ (hits gapProduct x good).card := by
    exact_mod_cast card_le_card (hits_monotone gapProduct lo good)
  have hp : Real.sqrt (prime (x+2)) ≤ Real.sqrt (prime ((j+1)^2+2)) :=
    Real.sqrt_le_sqrt (by exact_mod_cast prime_mono (Nat.add_le_add_right hi.le 2))
  by_cases hw : good = 120
  · subst good
    simp only [if_true] at hgap
    exact mode_from_120_margin hmode (by linarith)
  · simp only [if_neg hw] at hgap
    exact mode_from_unwrapped_margin hmode (by linarith)

end A182126Wraps
