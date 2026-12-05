import Mathlib

/-! The secondary expansion of the binomial entropy and its unique maximizing parameter. -/
namespace PrimeSupportGrowth
open Filter Real
open scoped Topology

noncomputable def shellValue (u : ℝ) : ℝ :=
  7 / 2 + 2 * log (2 * log 2 * u) - u

noncomputable def growthConstant : ℝ := 3 / 2 + 2 * log (4 * log 2)

noncomputable def rate (u : ℝ) : ℝ := u - 2 - 2 * log (u / 2)

theorem growth_gap {u : ℝ} (hu : 0 < u) : growthConstant - shellValue u = rate u := by
  have hc : 0 < log 2 := log_pos (by norm_num)
  have eq : 2 * log 2 * u = (4 * log 2) * (u / 2) := by ring
  unfold growthConstant shellValue rate
  rw [eq, log_mul (x := 4 * log 2) (y := u / 2) (by positivity) (by positivity)]
  ring

theorem rate_two : rate 2 = 0 := by norm_num [rate]

theorem rate_pos {u : ℝ} (hu : 0 < u) (hne : u ≠ 2) : 0 < rate u := by
  have h := log_lt_sub_one_of_pos (div_pos hu (by norm_num : (0:ℝ) < 2))
    (show u / 2 ≠ 1 by intro e; apply hne; linarith)
  unfold rate
  linarith

theorem shellValue_two : shellValue 2 = growthConstant := by
  have h := growth_gap (u := 2) (by norm_num)
  rw [rate_two] at h
  linarith

theorem shellValue_lt_max {u : ℝ} (hu : 0 < u) (hne : u ≠ 2) : shellValue u < growthConstant := by
  linarith [growth_gap hu, rate_pos hu hne]

noncomputable def shellProduct (Y Z u eM eE : ℝ) : ℝ :=
  2 * (1 - ((Z - 3) / 2 + u + eM) / Y) *
    (Y / 2 - 3 / 2 * Z + log (2 * log 2 * u) + 1 + eE)

theorem shellProduct_remainder {Y : ℝ} (hY : Y ≠ 0) (Z u eM eE : ℝ) :
    shellProduct Y Z u eM eE - (Y - 7 / 2 * Z) =
    shellValue u + 2 * eE - eM +
      ((Z - 3) + 2 * u + 2 * eM) * (3 / 2 * Z - log (2 * log 2 * u) - 1 - eE) / Y := by
  unfold shellProduct shellValue
  field_simp
  ring

/-- The finite-shell expansion after the prime-sum and entropy estimates are inserted. -/
theorem shellProduct_limit {ι : Type*} {l : Filter ι} {Y u eM eE : ι → ℝ} {u₀ : ℝ}
    (hY : Tendsto Y l atTop) (hu : Tendsto u l (𝓝 u₀)) (hpos : 0 < u₀)
    (hM : Tendsto eM l (𝓝 0)) (hE : Tendsto eE l (𝓝 0)) :
    Tendsto (fun i => shellProduct (Y i) (log (Y i)) (u i) (eM i) (eE i) -
      (Y i - 7 / 2 * log (Y i))) l (𝓝 (shellValue u₀)) := by
  have hc : 0 < log 2 := log_pos (by norm_num)
  have hlog : Tendsto (fun i => log (2 * log 2 * u i)) l (𝓝 (log (2 * log 2 * u₀))) :=
    (tendsto_const_nhds.mul hu).log (by positivity)
  have hval : Tendsto (fun i => shellValue (u i)) l (𝓝 (shellValue u₀)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hlog)).sub hu
  have hr := Real.tendsto_sqrt_atTop.comp hY
  have hz : Tendsto (fun i => log (Y i) / √(Y i)) l (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow, Function.comp_def] using
      ((isLittleO_log_rpow_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).tendsto_div_nhds_zero.comp hY)
  have htwo : Tendsto (fun _ : ι => (2 : ℝ)) l (𝓝 2) := tendsto_const_nhds
  have hthree : Tendsto (fun _ : ι => (3 / 2 : ℝ)) l (𝓝 (3 / 2)) := tendsto_const_nhds
  have hA : Tendsto (fun i => (log (Y i) - 3 + 2 * u i + 2 * eM i) / √(Y i)) l (𝓝 0) := by
    simpa [add_div, sub_div, Function.comp_def] using
      ((hz.sub (hr.const_div_atTop 3)).add ((htwo.mul hu).div_atTop hr)).add ((htwo.mul hM).div_atTop hr)
  have hB : Tendsto (fun i => (3 / 2 * log (Y i) - log (2 * log 2 * u i) - 1 - eE i) /
      √(Y i)) l (𝓝 0) := by
    simpa [sub_div, mul_div_assoc, Function.comp_def] using
      ((((hthree.mul hz).sub (hlog.div_atTop hr)).sub (hr.const_div_atTop 1)).sub (hE.div_atTop hr))
  have hmain := ((hval.add (htwo.mul hE)).sub hM).add (hA.mul hB)
  have hmain' : Tendsto (fun i => shellValue (u i) + 2 * eE i - eM i +
      ((log (Y i) - 3 + 2 * u i + 2 * eM i) / √(Y i)) *
      ((3 / 2 * log (Y i) - log (2 * log 2 * u i) - 1 - eE i) / √(Y i)))
      l (𝓝 (shellValue u₀)) := by simpa using hmain
  apply hmain'.congr'
  filter_upwards [hY.eventually (eventually_gt_atTop 0)] with i hi
  rw [shellProduct_remainder hi.ne', div_mul_div_comm, Real.mul_self_sqrt hi.le]

end PrimeSupportGrowth
