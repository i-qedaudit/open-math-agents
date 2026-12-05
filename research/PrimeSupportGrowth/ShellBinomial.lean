import Saddle
import BinomialEntropy

/-! Transfer of the dilute binomial estimate to the normalized support-size asymptotic. -/
namespace PrimeSupportGrowth
open Filter Real
open scoped Topology

/-- A direct asymptotic for the binomial coefficients in the stratum bounds.
The assumptions specify the support-size and exponent-budget scales. -/
theorem binomial_shell_limit {ι : Type*} {l : Filter ι}
    {Y s u : ι → ℝ} {k H : ι → ℕ} {u₀ : ℝ}
    (hY : Tendsto Y l atTop) (hs : ∀ᶠ i in l, 0 < s i)
    (hu : Tendsto u l (𝓝 u₀)) (hu₀ : 0 < u₀)
    (hk : Tendsto k l atTop) (hlt : ∀ᶠ i in l, k i < H i)
    (hdilute : Tendsto (fun i => (k i : ℝ) / H i) l (𝓝 0))
    (hsize : Tendsto (fun i => Y i * (1 - (k i : ℝ) / (2 * s i)) -
      (log (Y i) - 3) / 2 - u i) l (𝓝 0))
    (hbudget : Tendsto (fun i => ((H i : ℝ) / k i) /
      exp (Y i / 2 - 3 / 2 * log (Y i) + log (2 * log 2 * u i))) l (𝓝 1)) :
    Tendsto (fun i => log ((H i).choose (k i) : ℝ) / s i -
      (Y i - 7 / 2 * log (Y i))) l (𝓝 (shellValue u₀)) := by
  let mainLog (i : ι) := Y i / 2 - 3 / 2 * log (Y i) + log (2 * log 2 * u i)
  let eM (i : ι) := Y i * (1 - (k i : ℝ) / (2 * s i)) - (log (Y i) - 3) / 2 - u i
  let eE (i : ι) := log ((H i).choose (k i) : ℝ) / k i - mainLog i - 1
  have kp := hk.eventually (eventually_gt_atTop 0)
  have hr : Tendsto (fun i => log ((H i : ℝ) / k i) - mainLog i) l (𝓝 0) := by
    have hlog := hbudget.log (show (1 : ℝ) ≠ 0 by norm_num)
    rw [log_one] at hlog
    apply hlog.congr'
    filter_upwards [kp, hlt] with i hki hi
    have hk' : (0 : ℝ) < k i := by exact_mod_cast hki
    have hH' : (0 : ℝ) < H i := by exact_mod_cast (hki.trans hi)
    rw [log_div (div_pos hH' hk').ne' (exp_ne_zero _), log_exp]
  have hE : Tendsto eE l (𝓝 0) := by
    have h := ((log_choose_limit hk hlt hdilute).add hr).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [add_zero, sub_self] at h
    apply h.congr
    intro i
    dsimp [eE]
    ring
  have h := shellProduct_limit hY hu hu₀ (eM := eM) hsize hE
  apply h.congr'
  filter_upwards [hY.eventually (eventually_gt_atTop 0), hs, kp] with i hYi hsi hki
  have hkr : (k i : ℝ) ≠ 0 := by exact_mod_cast hki.ne'
  unfold shellProduct
  dsimp [eM, eE, mainLog]
  field_simp [hYi.ne', hsi.ne', hkr]
  ring

end PrimeSupportGrowth
