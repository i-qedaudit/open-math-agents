import Mathlib

/-! The second-order inversion needed for the largest admissible prime support. -/
namespace PrimeSupportGrowth
open Filter Real
open scoped Topology

theorem inverse_sqrt_remainder {x : ℝ} (hx : 0 < 1 + x) :
    (√(1 + x))⁻¹ - 1 + x / 2 =
      x ^ 2 * (√(1 + x) + 2) / (2 * √(1 + x) * (√(1 + x) + 1) ^ 2) := by
  let w := √(1 + x)
  have hw : 0 < w := Real.sqrt_pos.mpr hx
  have heq : w ^ 2 = 1 + x := Real.sq_sqrt hx.le
  change w⁻¹ - 1 + x / 2 = x ^ 2 * (w + 2) / (2 * w * (w + 1) ^ 2)
  rw [show x = w ^ 2 - 1 by linarith]
  field_simp
  ring

/-- Invert t = M²(Y + log Y - 3 + o(1))/4 on the scale 2 sqrt(t/Y). -/
theorem inverse_cutoff_limit {ι : Type*} {l : Filter ι} {Y e : ι → ℝ}
    (hY : Tendsto Y l atTop) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun i => Y i * ((√(1 + (log (Y i) - 3 + e i) / Y i))⁻¹ - 1) +
      (log (Y i) - 3) / 2) l (𝓝 0) := by
  let a (i : ι) := log (Y i) - 3 + e i
  let x (i : ι) := a i / Y i
  let w (i : ι) := √(1 + x i)
  have hlog : Tendsto (fun i => log (Y i) / Y i) l (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hY
  have hx : Tendsto x l (𝓝 0) := by
    simpa [x, a, add_div, sub_div] using (hlog.sub (hY.const_div_atTop 3)).add (he.div_atTop hY)
  have hw : Tendsto w l (𝓝 1) := by
    simpa [w] using ((tendsto_const_nhds (x := (1 : ℝ))).add hx).sqrt
  have hr := Real.tendsto_sqrt_atTop.comp hY
  have hz : Tendsto (fun i => log (Y i) / √(Y i)) l (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow, Function.comp_def] using
      ((isLittleO_log_rpow_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).tendsto_div_nhds_zero.comp hY)
  have ha : Tendsto (fun i => a i / √(Y i)) l (𝓝 0) := by
    simpa [a, add_div, sub_div, Function.comp_def] using (hz.sub (hr.const_div_atTop 3)).add (he.div_atTop hr)
  have factor : Tendsto (fun i => (w i + 2) / (2 * w i * (w i + 1) ^ 2)) l (𝓝 (3/8)) := by
    convert (hw.add_const 2).div (((tendsto_const_nhds (x := (2 : ℝ))).mul hw).mul
      ((hw.add_const 1).pow 2)) (by norm_num) using 1 <;> norm_num
    rfl
  have result := ((ha.pow 2).mul factor).sub (he.div_const 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, sub_zero] at result
  apply result.congr'
  filter_upwards [hY.eventually (eventually_gt_atTop 0), hx.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))]
    with i hi hxi
  have good : 0 < 1 + x i := by linarith
  have hs : (√(Y i)) ^ 2 = Y i := Real.sq_sqrt hi.le
  have hre := inverse_sqrt_remainder good
  change (w i)⁻¹ - 1 + x i / 2 = (x i) ^ 2 * (w i + 2) / (2 * w i * (w i + 1) ^ 2) at hre
  have heq : (w i)⁻¹ - 1 = (x i) ^ 2 * ((w i + 2) / (2 * w i * (w i + 1) ^ 2)) - x i / 2 := by
    rw [← mul_div_assoc]
    linarith
  change (a i / √(Y i)) ^ 2 * ((w i + 2) / (2 * w i * (w i + 1) ^ 2)) - e i / 2 =
    Y i * ((w i)⁻¹ - 1) + (log (Y i) - 3) / 2
  rw [heq, div_pow, hs]
  dsimp only [x, a]
  field_simp [hi.ne']
  ring

end PrimeSupportGrowth
