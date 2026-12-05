import SliceLimit
import CollisionBound

namespace LateGrowing

open Finset Filter
open scoped Topology

noncomputable section

theorem centered_ordered_limit {m t : ℕ → ℕ} {s : ℕ} (hm : Tendsto m atTop atTop)
    (ht : ∀ n, CenteredTarget (m n) s (t n)) (hs : 2≤s) :
    Tendsto (fun n => ((orderedSlice (m n) s (t n)).card:ℝ)/(m n:ℝ)^(s-1)) atTop (𝓝 (density s)) := by
  have hfull := centered_slice_limit hm ht hs
  have hzero := (tendsto_const_div_atTop_nhds_zero_nat ((s:ℝ)^2)).comp hm
  have hlo := hfull.sub hzero
  rw [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hfull
  · filter_upwards [hm.eventually_gt_atTop 0] with n hn
    have hf : ((slice (m n) s (t n)).card:ℝ) ≤ (orderedSlice (m n) s (t n)).card +
        (s:ℝ)^2*(m n:ℝ)^(s-2) := by exact_mod_cast collision_bound (m n) s (t n)
    have hden : (0:ℝ) < m n := by exact_mod_cast hn
    have hpow : (m n:ℝ)^(s-1) = (m n:ℝ)^(s-2)*m n := by
      rw [show s-1=(s-2)+1 by omega, pow_succ]
    have hb := div_le_div_of_nonneg_right hf ((pow_pos hden (s-1)).le)
    have hc : (s:ℝ)^2*(m n:ℝ)^(s-2)/(m n:ℝ)^(s-1) = (s:ℝ)^2/m n := by
      rw [hpow]
      field_simp
    rw [add_div, hc] at hb
    dsimp only [Function.comp_apply]
    linarith
  · exact Filter.Eventually.of_forall (fun n => div_le_div_of_nonneg_right (by
      exact_mod_cast (Finset.card_le_card (show orderedSlice (m n) s (t n) ⊆ slice (m n) s (t n)
        from fun _ h => (mem_orderedSlice.mp h).1))) (by positivity))

theorem centered_probability_limit {m t : ℕ → ℕ} {s : ℕ} (hm : Tendsto m atTop atTop)
    (ht : ∀ n, CenteredTarget (m n) s (t n)) (hs : 2≤s) :
    Tendsto (fun n => (m n:ℝ)*zeroProbability (alphabet (m n)) s) atTop (𝓝 (density s)) := by
  have hone : Tendsto (fun n => (m n:ℝ)/m n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    simp [show (m n:ℝ) ≠ 0 by exact_mod_cast hn.ne']
  have hden := (scaled_choose_limit hm hone s).const_mul (s.factorial:ℝ)
  have hfac : (s.factorial:ℝ) ≠ 0 := by positivity
  simp [hfac] at hden
  have hquot := (centered_ordered_limit hm ht hs).div hden one_ne_zero
  rw [div_one] at hquot
  apply hquot.congr'
  filter_upwards [hm.eventually_ge_atTop s] with n hn
  have hm' : (m n:ℝ) ≠ 0 := by exact_mod_cast (show m n ≠ 0 by omega)
  have hch : ((m n).choose s:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  simp only [Pi.div_apply]
  rw [central_ordered_count (ht n), zeroProbability, card_alphabet, Nat.cast_mul,
    show (m n:ℝ)^s = (m n:ℝ)^(s-1)*m n by rw [← pow_succ]; congr 1; omega]
  field_simp

theorem odd_fixed_limit (s : ℕ) (hs : 0<s) :
    Tendsto (fun k : ℕ => ((2*k+1 : ℕ):ℝ)*zeroProbability (alphabet (2*k+1)) s)
      atTop (𝓝 (density s)) := by
  by_cases he : s=1
  · subst s
    simp only [odd_singleton_probability, density_one]
    exact tendsto_const_nhds
  · refine centered_probability_limit (t := fun k => s*k) odd_length_tendsto ?_ (by omega)
    intro k
    unfold CenteredTarget
    push_cast
    ring

theorem even_fixed_limit (s : ℕ) (hs : 0<s) (he : Even s) :
    Tendsto (fun k : ℕ => ((2*k+2 : ℕ):ℝ)*zeroProbability (alphabet (2*k+2)) s)
      atTop (𝓝 (density s)) := by
  obtain ⟨r, hr⟩ := he
  refine centered_probability_limit (t := fun k => r*(2*k+1)) even_length_tendsto ?_ (by omega)
  intro k
  rw [hr]
  unfold CenteredTarget
  push_cast
  ring

end

end LateGrowing
