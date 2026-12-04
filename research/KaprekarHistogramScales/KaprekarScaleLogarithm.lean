import KaprekarScaleWidths
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Logarithmic sampling and rational brackets that preserve every atom of the limit. -/
namespace KaprekarScaleLogarithm
open Finset KaprekarHistograms KaprekarFiberHistogram KaprekarScaleConditional KaprekarScaleDistribution

noncomputable def logarithmic {b : ℕ} (hb : 2 ≤ b) (pad : Bool) (w : ℕ) (x : ℝ) : ℚ := by
  classical
  exact share hb pad w ((population hb pad w).filter (fun h =>
    Real.log ((fiber b pad w h).ncard:ℝ) / Real.log ((w/2:ℕ):ℝ) ≤ x))

theorem log_power {f m p q : ℕ} (hm : 2 ≤ m) (hq : 0 < q) :
    Real.log (f:ℝ) / Real.log (m:ℝ) ≤ (p:ℝ)/q ↔ f^q ≤ m^p := by
  by_cases zero : f = 0
  · subst f
    rw [Nat.zero_pow hq,Nat.cast_zero,Real.log_zero,zero_div]
    exact iff_of_true (by positivity) (Nat.zero_le _)
  have pf : (0:ℝ) < f := by exact_mod_cast Nat.pos_of_ne_zero zero
  have pm : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have pq : (0:ℝ) < q := by exact_mod_cast hq
  have logged := Real.log_le_log_iff (x:=(f:ℝ)^q) (y:=(m:ℝ)^p) (by positivity) (by positivity)
  rw [Real.log_pow,Real.log_pow] at logged
  rw [div_le_div_iff₀ (Real.log_pos pm) pq,mul_comm (Real.log (f:ℝ)),logged]
  exact_mod_cast Iff.rfl

theorem at_rational {b w : ℕ} (hb : 2 ≤ b) (pad : Bool) (hw : 2 ≤ w/2) (p q : ℕ) (hq : 0 < q) :
    logarithmic hb pad w ((p:ℝ)/q) = probability hb pad w p q := by
  classical
  unfold logarithmic probability passed
  congr 1
  ext h
  simp only [mem_filter,event,log_power hw hq]

theorem monotone {b : ℕ} (hb : 2 ≤ b) (pad : Bool) (w : ℕ) :
    Monotone (logarithmic hb pad w) := by
  classical
  intro x y le
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro h mem
  obtain ⟨hp,px⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨hp,px.trans le⟩

theorem below_zero {b : ℕ} (hb : 2 ≤ b) (pad : Bool) (w : ℕ) {x : ℝ} (hx : x < 0) :
    logarithmic hb pad w x = 0 := by
  classical
  have none : ((population hb pad w).filter (fun h =>
      Real.log ((fiber b pad w h).ncard:ℝ) / Real.log ((w/2:ℕ):ℝ) ≤ x)) = ∅ := by
    apply filter_false_of_mem
    intro h _
    exact not_le.mpr (hx.trans_le (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))
  simp [logarithmic,share,none]

theorem bracket (x : ℝ) :
    ∃ p q : ℕ, 0 < q ∧ p/q = ⌊x⌋₊ ∧ x ≤ (p:ℝ)/q := by
  let k := ⌊x⌋₊
  have gap : 0 < (k:ℝ)+1-x := sub_pos.mpr (Nat.lt_floor_add_one x)
  obtain ⟨q,big⟩ := exists_nat_gt (1/((k:ℝ)+1-x))
  have pos : (0:ℝ) < q := (by positivity : (0:ℝ) < 1/((k:ℝ)+1-x)).trans big
  have hq : 0 < q := by exact_mod_cast pos
  let p := (q-1)+k*q
  have div : p/q = k := by dsimp [p]; rw [Nat.add_mul_div_right _ _ hq,Nat.div_eq_of_lt (by omega),zero_add]
  have castp : (p:ℝ) = (q:ℝ)-1+(k:ℝ)*q := by dsimp [p]; push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  have h := (div_lt_iff₀ gap).mp big
  exact ⟨p,q,hq,div,(le_div_iff₀ pos).mpr (by rw [castp]; nlinarith)⟩

end KaprekarScaleLogarithm
