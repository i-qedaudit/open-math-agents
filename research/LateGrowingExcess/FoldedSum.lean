import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace LateGrowing

open Finset Filter
open scoped Topology

noncomputable section

def lowerPart (m : ℕ) (w : ℕ → ℝ) (s : ℕ) : ℝ :=
  if 0 < s ∧ 2*s ≤ m then w s / s else 0

def upperPart (m : ℕ) (w : ℕ → ℝ) (s : ℕ) : ℝ :=
  if 0 < s ∧ 2*s < m then w (m-s) / (m-s : ℕ) else 0

theorem reflect_sum (m : ℕ) (v : ℕ → ℝ) :
    ∑ s ∈ Ico 1 m, v (m-s) = ∑ s ∈ Ico 1 m, v s := by
  apply Finset.sum_bij' (fun s _ => m-s) (fun s _ => m-s)
  · intro s hs
    simp only [mem_Ico] at hs ⊢
    omega
  · intro s hs
    simp only [mem_Ico] at hs ⊢
    omega
  · intro s hs
    have := (mem_Ico.mp hs).2
    omega
  · intro s hs
    have := (mem_Ico.mp hs).2
    omega
  · intro s _
    rfl

theorem fold_sum (m : ℕ) (w : ℕ → ℝ) :
    ∑' s, (lowerPart m w s + upperPart m w s) = ∑ s ∈ Ico 1 m, w s / s := by
  rw [tsum_eq_sum (s := Ico 1 m) (fun s hs => by
        have hl : ¬(0 < s ∧ 2*s ≤ m) := by simp only [mem_Ico] at hs; omega
        have hu : ¬(0 < s ∧ 2*s < m) := by omega
        simp [lowerPart, upperPart, hl, hu]),
    Finset.sum_add_distrib, ← reflect_sum m (upperPart m w), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨hpos, hlt⟩ := mem_Ico.mp hs
  have hdiff : m-(m-s) = s := by omega
  by_cases hc : 2*s ≤ m
  · have hu : ¬(0 < m-s ∧ 2*(m-s) < m) := by omega
    simp only [lowerPart, upperPart, if_pos (And.intro (show 0 < s by omega) hc), if_neg hu, add_zero]
  · have hu : 0 < m-s ∧ 2*(m-s) < m := by omega
    simp only [lowerPart, upperPart, if_neg (show ¬(0 < s ∧ 2*s ≤ m) by omega), if_pos hu, hdiff, zero_add]

def envelope (K : ℝ) (s : ℕ) : ℝ := K / Real.sqrt s / s

theorem summable_envelope (K : ℝ) : Summable (envelope K) := by
  have h := (Real.summable_nat_rpow_inv.mpr (show (1:ℝ) < 1 + (1:ℝ)/2 by norm_num)).mul_left K
  apply h.congr
  intro s
  by_cases hz : s=0
  · subst s
    norm_num [envelope]
  · have hs : (0:ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [envelope, Real.rpow_add hs, Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring

theorem lower_upper_bound {m s : ℕ} {w : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ j, 0 < j → j < m → 0 ≤ w j ∧ w j ≤ K / Real.sqrt (min j (m-j) : ℕ)) :
    ‖lowerPart m w s + upperPart m w s‖ ≤ envelope K s + envelope K s := by
  have he : 0 ≤ envelope K s := by unfold envelope; positivity
  have hl : 0 ≤ lowerPart m w s ∧ lowerPart m w s ≤ envelope K s := by
    unfold lowerPart
    split_ifs with hc
    · obtain ⟨hp, hle⟩ := hc
      obtain ⟨h0, ht⟩ := hw s hp (by omega)
      rw [min_eq_left (by omega)] at ht
      exact ⟨div_nonneg h0 (by positivity), div_le_div_of_nonneg_right ht (by positivity)⟩
    · exact ⟨le_rfl, he⟩
  have hu : 0 ≤ upperPart m w s ∧ upperPart m w s ≤ envelope K s := by
    unfold upperPart
    split_ifs with hc
    · obtain ⟨hp, hlt⟩ := hc
      obtain ⟨h0, ht⟩ := hw (m-s) (by omega) (by omega)
      rw [show m-(m-s) = s by omega, min_eq_right (by omega)] at ht
      have hs : (0 : ℝ) < s := by exact_mod_cast hp
      have hl' : (s : ℝ) ≤ (m-s : ℕ) := by exact_mod_cast (show s ≤ m-s by omega)
      exact ⟨div_nonneg h0 (by positivity),
        (div_le_div_of_nonneg_right ht (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) hs hl')⟩
    · exact ⟨le_rfl, he⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg hl.1 hu.1)]
  exact add_le_add hl.2 hu.2

/-- Reflection moves the large-subset tail to fixed indices where its denominator diverges. -/
theorem folded_limit {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (w : ℕ → ℕ → ℝ) (d : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ n j, 0 < j → j < m n → 0 ≤ w n j ∧ w n j ≤ K / Real.sqrt (min j (m n-j) : ℕ))
    (hd : ∀ s, 0 < s → Tendsto (w · s) atTop (𝓝 (d s))) :
    Tendsto (fun n => ∑ s ∈ Ico 1 (m n), w n s / s) atTop (𝓝 (∑' s : ℕ, d s / s)) := by
  let f (n s : ℕ) := lowerPart (m n) (w n) s + upperPart (m n) (w n) s
  have hlocal (s : ℕ) : Tendsto (f · s) atTop (𝓝 (d s / s)) := by
    by_cases hz : s = 0
    · subst s
      simp [f, lowerPart, upperPart]
    have hp := Nat.pos_of_ne_zero hz
    have hlarge : ∀ᶠ n in atTop, 2*s < m n := hm.eventually_gt_atTop _
    have hl : Tendsto (fun n => lowerPart (m n) (w n) s) atTop (𝓝 (d s / s)) := by
      apply ((hd s hp).div_const _).congr'
      filter_upwards [hlarge] with n hn
      simp [lowerPart, hp, hn.le]
    have hdiv := (tendsto_const_div_atTop_nhds_zero_nat (K / Real.sqrt s)).comp
      ((tendsto_sub_atTop_nat s).comp hm)
    have hu : Tendsto (fun n => upperPart (m n) (w n) s) atTop (𝓝 0) := by
      apply squeeze_zero' _ _ hdiv
      · filter_upwards [hlarge] with n hn
        have h := (hw n (m n-s) (by omega) (by omega)).1
        simp [upperPart, hp, hn]
        positivity
      · filter_upwards [hlarge] with n hn
        have h := (hw n (m n-s) (by omega) (by omega)).2
        rw [show m n-(m n-s) = s by omega, min_eq_right (by omega)] at h
        simpa [upperPart, hp, hn, Function.comp_def] using
          div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ (m n-s : ℕ))
    simpa [f] using hl.add hu
  have ht := tendsto_tsum_of_dominated_convergence
    ((summable_envelope K).add (summable_envelope K)) hlocal
    (Filter.Eventually.of_forall (fun n s => lower_upper_bound (m := m n) (w := w n) (s := s) hK (hw n)))
  simpa only [f, fold_sum] using ht

end

end LateGrowing
