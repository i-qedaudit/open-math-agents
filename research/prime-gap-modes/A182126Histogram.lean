import A182126Wraps

/-! A uniform comparison of actual residue frequencies with unwrapped gap-product frequencies. -/

namespace A182126Wraps
open Finset OeisA182126

noncomputable def hits (f : ℕ → ℕ) (x v : ℕ) : Finset ℕ :=
  (range x).filter fun i => f (i+1) = v

theorem actual_hits (x v : ℕ) : countA x v = (hits a x v).card := by
  classical
  unfold countA hits
  refine card_bij (fun n _ => n-1) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hir, hpos, ha⟩ := mem_filter.mp hi
    have hil := mem_range.mp hir
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hpos]⟩
  · intro i hi j hj eq
    have h1 := (mem_filter.mp hi).2.1
    have h2 := (mem_filter.mp hj).2.1
    omega
  · intro i hi
    obtain ⟨hr,ha⟩ := mem_filter.mp hi
    have hl := mem_range.mp hr
    exact ⟨i+1, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, ha⟩, by omega⟩

theorem hits_le_of_agree (f g : ℕ → ℕ) (x v : ℕ) (errors : Finset ℕ)
    (agree : ∀ i < x, i ∉ errors → f (i+1) = g (i+1)) :
    (hits f x v).card ≤ (hits g x v).card + errors.card := by
  classical
  have hsub : hits f x v ⊆ hits g x v ∪ errors := by
    intro i hi
    obtain ⟨hr,hf⟩ := mem_filter.mp hi
    by_cases bad : i ∈ errors
    · exact mem_union.mpr (Or.inr bad)
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hr, (agree i (mem_range.mp hr) bad).symm.trans hf⟩))
  exact (card_le_card hsub).trans (card_union_le _ _)

theorem agree_except_wrap (x i : ℕ) (hi : i < x) (h : i ∉ wraps x) :
    a (i+1) = gapProduct (i+1) := by
  have hl : gapProduct (i+1) < prime (i+3) := by
    by_contra! hbad
    exact h (mem_filter.mpr ⟨mem_range.mpr hi, hbad⟩)
  exact (gap_mod (by omega : 0 < i+1)).trans (Nat.mod_eq_of_lt hl)

theorem uniform_histogram_error (x v : ℕ) :
    |(countA x v : ℝ) - ((hits gapProduct x v).card : ℝ)| ≤ 4*Real.sqrt (prime (x+2)) := by
  rw [actual_hits]
  have ha := hits_le_of_agree a gapProduct x v (wraps x) (agree_except_wrap x)
  have hg := hits_le_of_agree gapProduct a x v (wraps x)
    (fun i hi h => (agree_except_wrap x i hi h).symm)
  have hac : ((hits a x v).card : ℝ) ≤ (hits gapProduct x v).card + ((wraps x).card : ℝ) := by
    exact_mod_cast ha
  have hgc : ((hits gapProduct x v).card : ℝ) ≤ (hits a x v).card + ((wraps x).card : ℝ) := by
    exact_mod_cast hg
  have hw := rare_wraps x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem mode_from_unwrapped_margin {x bad good : ℕ} (hm : IsMostFrequent x bad)
    (hgap : ((hits gapProduct x bad).card : ℝ) + 8*Real.sqrt (prime (x+2)) <
      ((hits gapProduct x good).card : ℝ)) : False := by
  have hb := (abs_le.mp (uniform_histogram_error x bad)).2
  have hg := (abs_le.mp (uniform_histogram_error x good)).1
  have hm' : (countA x good : ℝ) ≤ countA x bad := by exact_mod_cast hm good
  linarith

end A182126Wraps
