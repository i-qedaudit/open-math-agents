import ZeroProbability

namespace LateGrowing

open Finset

noncomputable section

theorem ratio_le_card {A : Finset ℤ} (hp : 0 < A.card) : ratio A ≤ A.card := by
  have hc : countWeak A ≤ A.card.factorial := by
    rw [← card_words, countWeak]
    exact Finset.card_le_card (by classical exact Finset.filter_subset ..)
  have hf : (A.card.factorial : ℝ) = (A.card : ℝ) * (A.card-1).factorial := by
    generalize A.card = n at hp ⊢
    cases n with
    | zero => omega
    | succ n => simp [Nat.factorial_succ]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (A.card-1).factorial)).mpr
  rw [← hf]
  exact_mod_cast hc

theorem harmonic_quarter {m : ℕ} (hm : 64 ≤ m) :
    (∑ s ∈ Ico 1 m, (1 : ℝ)/s) ≤ ((m : ℝ)+2)/4 := by
  rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ 8 by decide) (show 8 ≤ m by omega)]
  have hsmall : (∑ s ∈ Ico (1:ℕ) 8, (1 : ℝ)/s) ≤ 7 := by
    calc
      _ ≤ ∑ _ ∈ Ico (1:ℕ) 8, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        have hp : (1 : ℝ) ≤ s := by exact_mod_cast (mem_Ico.mp hs).1
        exact (div_le_one (by linarith)).mpr hp
      _ = 7 := by simp
  have hlarge : (∑ s ∈ Ico 8 m, (1 : ℝ)/s) ≤ (m:ℝ)/8 := by
    calc
      _ ≤ ∑ _ ∈ Ico 8 m, (1 : ℝ)/8 := by
        apply Finset.sum_le_sum
        intro s hs
        have hp : (8 : ℝ) ≤ s := by exact_mod_cast (mem_Ico.mp hs).1
        exact one_div_le_one_div_of_le (by norm_num) hp
      _ ≤ _ := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have he : ((m-8 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 8
        linarith
  have hm' : (64 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem ratio_uniform (A : Finset ℤ) (hz : total A = 0) : ratio A ≤ 64 := by
  generalize hn : A.card = n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hp : n = 0
    · have hempty : A = ∅ := Finset.card_eq_zero.mp (hn.trans hp)
      simp [hempty, ratio]
    by_cases hsmall : n < 64
    · have h := ratio_le_card (A := A) (by omega)
      rw [hn] at h
      have hsmall' : (n : ℝ) < 64 := by exact_mod_cast hsmall
      linarith
    have he := excess_formula A hz (by omega)
    have hm (s : ℕ) (hs : s ∈ Ico 1 A.card) :
        mass A s ≤ 64 * (2 / (A.card+2 : ℝ)) := by
      have hr : ∀ B ∈ zeroSets A s, ratio B ≤ 64 := by
        intro B hB
        obtain ⟨⟨_, hc⟩, ht⟩ := mem_zeroSets.mp hB
        exact ih s (by obtain ⟨_, hl⟩ := mem_Ico.mp hs; omega) B ht hc
      exact (mass_le hr).trans (mul_le_mul_of_nonneg_left
        (zero_probability_bound hz (mem_Ico.mp hs).1 (mem_Ico.mp hs).2) (by norm_num))
    have hs : (∑ s ∈ Ico 1 A.card, mass A s / s) ≤
        (64 * (2 / (A.card+2 : ℝ))) * (∑ s ∈ Ico 1 A.card, (1:ℝ) / s) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s hmem
      simpa [div_eq_mul_inv, mul_assoc] using
        div_le_div_of_nonneg_right (hm s hmem) (Nat.cast_nonneg (α := ℝ) s)
    have hq := harmonic_quarter (m := A.card) (by omega)
    have hprod := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 64 * (2 / (A.card+2 : ℝ)))
    have hcollapse : (64 * (2 / (A.card+2 : ℝ))) * ((A.card+2 : ℝ)/4) = 32 := by
      field_simp
      ring
    rw [hcollapse] at hprod
    linarith

end

end LateGrowing
