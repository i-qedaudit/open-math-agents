import WordAlphabets

namespace LateGrowing

open Finset

noncomputable section

def splitMark (A : Finset ℤ) (hA : total A = 0) (p : ↥(weakWords A) × Fin A.card) :
    {x // Marked A x} := by
  refine ⟨(p.1.1.take p.2, p.1.1.drop p.2), ?_⟩
  obtain ⟨hw, hn⟩ := mem_weakWords.mp p.1.2
  have hlt : (p.2 : ℕ) < p.1.1.length := hw.length_eq.symm ▸ p.2.2
  exact ⟨by simpa using hw, by simpa using hn, by simpa using hw.sum_eq.trans hA,
    fun he => (Nat.not_le_of_lt hlt) (List.drop_eq_nil_iff.mp he)⟩

def markEquiv (A : Finset ℤ) (hA : total A = 0) :
    (↥(weakWords A) × Fin A.card) ≃ {x // Marked A x} where
  toFun := splitMark A hA
  invFun x := ⟨⟨x.1.1 ++ x.1.2, mem_weakWords.mpr ⟨x.2.1, x.2.2.1⟩⟩,
    ⟨x.1.1.length, by
      have hl := x.2.1.length_eq
      have hp := List.length_pos_iff.mpr x.2.2.2.2
      simp only [List.length_append] at hl
      omega⟩⟩
  left_inv p := by
    have hl : (p.2 : ℕ) ≤ p.1.1.length := by
      rw [(mem_weakWords.mp p.1.2).1.length_eq]
      exact p.2.2.le
    apply Prod.ext
    · exact Subtype.ext (List.take_append_drop ..)
    · exact Fin.ext (by simp only [splitMark, List.length_take, Nat.min_eq_left hl])
  right_inv x := by
    apply Subtype.ext
    exact Prod.ext List.take_left List.drop_left

abbrev BlockCodes (A : Finset ℤ) :=
  (B : ↥(remnants A)) × (↥(weakWords B.1) × ↥(words (A \ B.1)))

def assemble (A : Finset ℤ) (hA : total A = 0) (z : BlockCodes A) : {y // Rooted A y} := by
  refine ⟨(z.2.1.1,z.2.2.1), ?_⟩
  obtain ⟨hb, he, hz⟩ := mem_remnants.mp z.1.2
  obtain ⟨hu, hw⟩ := mem_weakWords.mp z.2.1.2
  have hv := mem_words.mp z.2.2.2
  exact ⟨hu.join hb hv, hw, hu.sum_eq.trans hz,
    hv.sum_eq.trans (total_sdiff_zero hb hA hz), (covers_nonempty hb hv).mpr he⟩

theorem assemble_bijective (A : Finset ℤ) (hA : total A = 0) :
    Function.Bijective (assemble A hA) := by
  constructor
  · rintro ⟨B,u,v⟩ ⟨C,w,y⟩ he
    have hpair := congrArg Subtype.val he
    change (u.1,v.1) = (w.1,y.1) at hpair
    have hfirst : u.1 = w.1 := congrArg Prod.fst hpair
    have hsecond : v.1 = y.1 := congrArg Prod.snd hpair
    have hBC : B = C := by
      apply Subtype.ext
      rw [← (mem_weakWords.mp u.2).1.2, ← (mem_weakWords.mp w.2).1.2, hfirst]
    subst C
    exact congrArg (Sigma.mk B) (Prod.ext (Subtype.ext hfirst) (Subtype.ext hsecond))
  · rintro ⟨⟨u,v⟩, hc, hw, hz, _, hv⟩
    obtain ⟨hb, hcu, hcv⟩ := hc.split
    have he := (covers_nonempty hb hcv).mp hv
    have ht : total u.toFinset = 0 := hcu.sum_eq.symm.trans hz
    refine ⟨⟨⟨u.toFinset, mem_remnants.mpr ⟨hb, he, ht⟩⟩, ⟨u, mem_weakWords.mpr ⟨hcu, hw⟩⟩,
      ⟨v, mem_words.mpr hcv⟩⟩, ?_⟩
    rfl

/-- Point a letter and rotate its zero-sum block. The empty remnant contributes the full factorial. -/
theorem pointed_recurrence (A : Finset ℤ) (hA : total A = 0) :
    A.card * countWeak A =
      ∑ B ∈ remnants A, countWeak B * (A \ B).card.factorial := by
  let e := (markEquiv A hA).trans ((pointing A).trans
    (Equiv.ofBijective (assemble A hA) (assemble_bijective A hA)).symm)
  have hc := Fintype.card_congr e
  change Fintype.card (↥(weakWords A) × Fin A.card) = Fintype.card (BlockCodes A) at hc
  simp only [BlockCodes, Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe, Fintype.card_fin,
    card_words] at hc
  rw [Nat.mul_comm]
  rw [← Finset.sum_attach (remnants A) (fun B => countWeak B * (A \ B).card.factorial)]
  simpa [countWeak, Finset.sum_coe_sort] using hc

end

end LateGrowing
