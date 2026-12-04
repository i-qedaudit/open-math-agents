import KaprekarScaleLogarithm
import KaprekarScaleSupport

/-! The limiting distribution function of log of the class size divided by log of the half-width. -/
namespace KaprekarScaleLaw
open Filter Finset KaprekarHistograms KaprekarImageCodes KaprekarImageWords KaprekarFiberIntegers
open KaprekarScaleDistribution KaprekarScaleLogarithm KaprekarScaleWidths
open scoped Topology

noncomputable def uniformCDF (b : ℕ) (x : ℝ) : ℚ :=
  if x < 0 then 0 else (min (half b) (⌊x⌋₊+1):ℕ)/(half b:ℚ)

theorem logarithmic_limit {b : ℕ} (hb : 2 ≤ b) (pad : Bool) (x : ℝ) :
    Tendsto (fun w => logarithmic hb pad w x) atTop (𝓝 (uniformCDF b x)) := by
  by_cases neg : x < 0
  · simpa only [uniformCDF,if_pos neg,below_zero hb pad _ neg] using
      (tendsto_const_nhds (x:=(0:ℚ)) (f:=atTop (α:=ℕ)))
  rw [uniformCDF,if_neg neg]
  let k := ⌊x⌋₊
  obtain ⟨p,q,hq,quot,upper⟩ := bracket x
  have lower := Nat.floor_le (le_of_not_gt neg)
  have lo := cutoff_widths hb pad k 1 (by decide)
  have hi := cutoff_widths hb pad p q hq
  rw [Nat.div_one] at lo
  rw [quot] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_ge_atTop 4] with w hw
    rw [← at_rational hb pad (by omega) k 1 (by decide),Nat.cast_one,div_one]
    exact monotone hb pad w lower
  · filter_upwards [eventually_ge_atTop 4] with w hw
    rw [← at_rational hb pad (by omega) p q hq]
    exact monotone hb pad w upper

noncomputable def integerLogarithmic (b w : ℕ) (x : ℝ) : ℚ :=
  ({h∈integerImage b w | Real.log ((integerFiber b w h).ncard:ℝ) /
    Real.log ((w/2:ℕ):ℝ) ≤ x}.ncard:ℚ) / (integerImage b w).ncard

theorem logarithmic_integers {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    Tendsto (fun w => integerLogarithmic b w x) atTop (𝓝 (uniformCDF b x)) := by
  classical
  apply (logarithmic_limit hb false x).congr
  intro w
  unfold logarithmic integerLogarithmic share
  rw [population_card,integer_image hb]
  congr 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [population,(positional_bijection hb w y).ncard_eq]

theorem decimal_quadratic (pad : Bool) :
    Tendsto (fun w => probability (b:=10) (by decide) pad w 2 1) atTop (𝓝 (3/5:ℚ)) := by
  convert cutoff_widths (b:=10) (by decide) pad 2 1 (by decide) using 1
  norm_num [half]

end KaprekarScaleLaw
