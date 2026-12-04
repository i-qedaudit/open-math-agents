import Mathlib

/-! Transfer a bound for a holomorphic remainder on the stated disk to the
ordinary coefficients after subtracting two simple poles. -/

namespace CoefficientBound

open Filter Metric
open scoped Topology

noncomputable def pole (c m : ℂ) (z : ℂ) := c/(1-z*m)

theorem geometric (c m : ℂ) : HasFPowerSeriesAt (pole c m)
    (FormalMultilinearSeries.ofScalars ℂ (fun n => c*m^n)) 0 := by
  have h := (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ m).hasFPowerSeriesAt
  have he : (fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (m^n)) =
      FormalMultilinearSeries.ofScalars ℂ (fun n => m^n) := by
    ext n
    simp [FormalMultilinearSeries.ofScalars, ContinuousMultilinearMap.mkPiRing_apply, mul_comm]
  rw [he] at h
  have hh := h.const_smul (c := c)
  rw [← FormalMultilinearSeries.ofScalars_smul] at hh
  have heq : pole c m = c • (fun z : ℂ => Ring.inverse (1-z • m)) := by
    funext z; simp [pole, Ring.inverse_eq_inv, div_eq_mul_inv]
  rw [heq]
  exact hh

theorem coefficient_estimate {g : ℂ → ℂ} {b : ℕ → ℂ}
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ b) 0)
    (hreg : DiffContOnCl ℂ g (ball 0 (450/949)))
    (hbound : ∀ z ∈ sphere (0:ℂ) (450/949), ‖g z‖ ≤ 201000) (n : ℕ) :
    ‖b n‖ ≤ 201000 * (949/450 : ℝ)^n := by
  have he := hg.eq_formalMultilinearSeries hg.analyticAt.hasFPowerSeriesAt
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hc
  rw [hc, norm_div, Complex.norm_natCast]
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 450/949) hreg hbound
  apply (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mpr
  calc
    _ ≤ _ := hb
    _ = _ := by rw [div_eq_mul_inv, ← inv_pow]; norm_num; ring

theorem two_pole_estimate {f g : ℂ → ℂ} {a : ℕ → ℂ} (c₁ m₁ c₂ m₂ : ℂ)
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0)
    (hg : (f - pole c₁ m₁ - pole c₂ m₂) =ᶠ[𝓝 0] g)
    (hreg : DiffContOnCl ℂ g (ball 0 (450/949)))
    (hbound : ∀ z ∈ sphere (0:ℂ) (450/949), ‖g z‖ ≤ 201000) (n : ℕ) :
    ‖a n-c₁*m₁^n-c₂*m₂^n‖ ≤ 201000*(949/450 : ℝ)^n := by
  have h := ((hf.sub (geometric c₁ m₁)).sub (geometric c₂ m₂)).congr hg
  rw [← FormalMultilinearSeries.ofScalars_sub, ← FormalMultilinearSeries.ofScalars_sub] at h
  exact coefficient_estimate h hreg hbound n

end CoefficientBound
