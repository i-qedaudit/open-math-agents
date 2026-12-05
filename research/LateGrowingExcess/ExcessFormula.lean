import PointedRecurrence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic

namespace LateGrowing

open Finset

noncomputable section

def ratio (A : Finset ℤ) : ℝ := (countWeak A : ℝ) / (A.card-1).factorial

def zeroSets (A : Finset ℤ) (s : ℕ) : Finset (Finset ℤ) :=
  (A.powersetCard s).filter (fun B => total B = 0)

def zeroProbability (A : Finset ℤ) (s : ℕ) : ℝ :=
  ((zeroSets A s).card : ℝ) / A.card.choose s

def mass (A : Finset ℤ) (s : ℕ) : ℝ :=
  (∑ B ∈ zeroSets A s, ratio B) / A.card.choose s

theorem mem_zeroSets {A B : Finset ℤ} {s : ℕ} :
    B ∈ zeroSets A s ↔ (B ⊆ A ∧ B.card = s) ∧ total B = 0 := by simp [zeroSets]

@[simp] theorem countWeak_empty : countWeak ∅ = 1 := by
  have hw : weakWords ∅ = {[]} := by
    ext w
    simp only [mem_weakWords, mem_singleton]
    constructor
    · intro h
      exact List.length_eq_zero_iff.mp (by simpa using h.1.length_eq)
    · rintro rfl
      refine ⟨⟨by simp, by simp⟩, ?_⟩
      intro j _
      simp [height]
  simp [countWeak, hw]

@[simp] theorem total_empty : total ∅ = 0 := by simp [total]

theorem ratio_nonneg (A : Finset ℤ) : 0 ≤ ratio A := by unfold ratio; positivity

theorem mass_nonneg (A : Finset ℤ) (s : ℕ) : 0 ≤ mass A s := by
  exact div_nonneg (Finset.sum_nonneg fun B _ => ratio_nonneg B) (Nat.cast_nonneg _)

private theorem fac_eq {m : ℕ} (hm : 0 < m) :
    (m.factorial : ℝ) = (m : ℝ) * (m-1).factorial := by
  cases m with
  | zero => omega
  | succ n => simp [Nat.factorial_succ]

private def weight (A B : Finset ℤ) : ℝ :=
  (countWeak B : ℝ) * (A.card - B.card).factorial / A.card.factorial

private theorem sum_weights (A : Finset ℤ) (hA : total A = 0) (hp : 0 < A.card) :
    ratio A = ∑ B ∈ remnants A, weight A B := by
  have hrec : (A.card : ℝ) * (countWeak A : ℝ) =
      ∑ B ∈ remnants A, (countWeak B : ℝ) * ((A \ B).card.factorial : ℝ) := by
    exact_mod_cast pointed_recurrence A hA
  calc
    ratio A = ((A.card : ℝ) * countWeak A) / A.card.factorial := by
      rw [ratio, fac_eq hp]
      have hp' : (A.card : ℝ) ≠ 0 := by positivity
      field_simp
    _ = _ := by
      rw [hrec, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro B hB
      simp [weight, Finset.card_sdiff_of_subset (mem_remnants.mp hB).1]

private theorem weight_by_card {A B : Finset ℤ} {s : ℕ} (hb : B ⊆ A) (hs : B.card = s)
    (hp : 0 < s) : weight A B = ratio B / A.card.choose s / s := by
  have hle : s ≤ A.card := hs ▸ Finset.card_le_card hb
  have hfac : (A.card.choose s : ℝ) * s.factorial * (A.card-s).factorial = A.card.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hchoose : (A.card.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hle).ne'
  have hsf : ((s-1).factorial : ℝ) ≠ 0 := by positivity
  have hcomp : ((A.card-s).factorial : ℝ) ≠ 0 := by positivity
  have hs' : (s : ℝ) ≠ 0 := by positivity
  rw [weight, ratio, hs, ← hfac, fac_eq hp]
  field_simp

private theorem remnant_fiber {A : Finset ℤ} {s : ℕ} (hs : s < A.card) :
    (remnants A).filter (fun B => B.card = s) = zeroSets A s := by
  ext B
  simp only [mem_filter, mem_remnants, mem_zeroSets]
  constructor
  · tauto
  · rintro ⟨⟨h, hr⟩, hz⟩
    exact ⟨⟨h, fun he => by subst B; omega, hz⟩, hr⟩

/-- The exact excess is a sum of expected normalized counts over uniform zero-sum subalphabets. -/
theorem excess_formula (A : Finset ℤ) (hA : total A = 0) (hp : 0 < A.card) :
    ratio A - 1 = ∑ s ∈ Ico 1 A.card, mass A s / s := by
  have hr (B) (h : B ∈ remnants A) : B.card ∈ range A.card := by
    exact mem_range.mpr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨(mem_remnants.mp h).1, (mem_remnants.mp h).2.1⟩))
  have hz : zeroSets A 0 = {∅} := by simp [zeroSets, Finset.powersetCard_zero]
  have hzero : ∑ B ∈ (remnants A).filter (fun B => B.card = 0), weight A B = 1 := by
    rw [remnant_fiber hp, hz, Finset.sum_singleton]
    simp [weight, Nat.factorial_ne_zero]
  rw [sum_weights A hA hp, ← sum_fiberwise_of_maps_to hr,
    ← sum_range_add_sum_Ico _ (show 1 ≤ A.card by omega)]
  simp only [sum_range_one, hzero, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨hpos, hlt⟩ := mem_Ico.mp hs
  rw [remnant_fiber hlt, mass, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro B hB
  exact weight_by_card (mem_zeroSets.mp hB).1.1 (mem_zeroSets.mp hB).1.2 hpos

theorem one_le_ratio {A : Finset ℤ} (hA : total A = 0) (hp : 0 < A.card) : 1 ≤ ratio A := by
  have hn : 0 ≤ ∑ s ∈ Ico 1 A.card, mass A s / s :=
    Finset.sum_nonneg fun s _ => div_nonneg (mass_nonneg A s) (Nat.cast_nonneg _)
  linarith [excess_formula A hA hp]

theorem ratio_eq_one_of_no_block {A : Finset ℤ} (hA : total A = 0) (hp : 0 < A.card)
    (h : ∀ B ⊆ A, B ≠ ∅ → B ≠ A → total B ≠ 0) : ratio A = 1 := by
  have he := excess_formula A hA hp
  have hz : ∀ s ∈ Ico 1 A.card, mass A s / s = 0 := by
    intro s hs
    obtain ⟨hpos, hlt⟩ := mem_Ico.mp hs
    have hempty : zeroSets A s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      obtain ⟨⟨hsub, hc⟩, ht⟩ := mem_zeroSets.mp hB
      exact h B hsub (fun he => by subst B; simp at hc; omega) (fun he => by subst B; omega) ht
    simp [mass, hempty]
  rw [Finset.sum_eq_zero hz] at he
  linarith

end

end LateGrowing
