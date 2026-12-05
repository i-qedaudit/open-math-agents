import YoungSparse

/-! Counting exceptional slices in a binary cyclotomic relation. -/

namespace YoungSparseSlices

open scoped Classical symmDiff

variable {α K : Type*} [AddCommGroup K]

noncomputable def deviations {p : ℕ} (s : Fin p → α →₀ K) (j : Fin p) : ℕ :=
  (Finset.univ.filter fun i => s i ≠ s j).card

theorem deviation_budget {p q : ℕ} (s : Fin p → α →₀ K) (j : Fin p)
    (hmin : ∀ i, (s j).support.card ≤ (s i).support.card)
    (hsep : ∀ i, s i ≠ s j → q ≤ (s i - s j).support.card) :
    p * (s j).support.card + deviations s j * (q - 2 * (s j).support.card)
      ≤ ∑ i, (s i).support.card := by
  have point (i : Fin p) :
      (s j).support.card + (if s i ≠ s j then q - 2 * (s j).support.card else 0)
        ≤ (s i).support.card := by
    split_ifs with h
    · have := (hsep i h).trans (YoungSparse.support_distance (s i) (s j))
      have := hmin i
      omega
    · simpa using hmin i
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  simpa [deviations, Finset.sum_add_distrib, Finset.sum_ite] using total

theorem at_most_one_of_weight_24 {p q : ℕ} (s : Fin p → α →₀ K) (j : Fin p)
    (prime_gap : (p = 7 ∧ 11 ≤ q) ∨ (p = 11 ∧ 13 ≤ q))
    (hpos : 0 < (s j).support.card)
    (hmin : ∀ i, (s j).support.card ≤ (s i).support.card)
    (hsep : ∀ i, s i ≠ s j → q ≤ (s i - s j).support.card)
    (weight : ∑ i, (s i).support.card ≤ 24) : deviations s j ≤ 1 := by
  have refine_bound (v : ℕ) (hv : v ≤ q) := (deviation_budget (q := v) s j hmin
    (fun i hi => hv.trans (hsep i hi))).trans weight
  set r := (s j).support.card
  rcases prime_gap with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
  · have h := refine_bound 11 hq
    have hr : r ≤ 3 := by omega
    interval_cases r <;> simp_all <;> omega
  · have h := refine_bound 13 hq
    have hr : r ≤ 2 := by omega
    interval_cases r <;> simp_all <;> omega

theorem at_most_three_of_weight_36 (s : Fin 7 → α →₀ K) (j : Fin 7)
    (hpos : 0 < (s j).support.card)
    (hmin : ∀ i, (s j).support.card ≤ (s i).support.card)
    (hsep : ∀ i, s i ≠ s j → 11 ≤ (s i - s j).support.card)
    (weight : ∑ i, (s i).support.card ≤ 36) : deviations s j ≤ 3 := by
  have h := (deviation_budget s j hmin hsep).trans weight
  set r := (s j).support.card
  have hr : r ≤ 5 := by omega
  interval_cases r <;> simp_all <;> omega

theorem support_retained_on_line [DecidableEq α] (s t line : Finset α) :
    ((s ∆ t) ∩ line).card - t.card ≤ (s ∩ line).card := by
  refine (Finset.le_card_sdiff t ((s ∆ t) ∩ line)).trans (Finset.card_le_card ?_)
  intro x hx
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_symmDiff] at hx ⊢
  tauto

end YoungSparseSlices
