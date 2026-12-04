import PolePhaseIntegral
import PoleLogarithmicSymbol
import PoleParameterChange

/-! The logarithmic mean on the half-period and the size of the clipped part. -/
namespace PoleLogMean
open Real MeasureTheory PolePhaseIntegral PoleParameterChange

noncomputable def bottom (s : ℝ) := (1-s)^2/s
noncomputable def leftEnergy (s θ : ℝ) := s+s⁻¹-2*cos θ

theorem gap {s : ℝ} (hs : 0 < s) : s+s⁻¹-2 = bottom s := by
  unfold bottom
  field_simp
  ring

theorem shape {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    leftEnergy s θ = bottom s+4*(sin (θ/2))^2 := by
  unfold leftEnergy
  rw [← gap hs]
  have half : 2*(θ/2)=θ := by ring
  have angle := cos_two_mul_eq_one_sub (θ/2)
  rw [half] at angle
  linarith

theorem bottom_pos {s : ℝ} (hs : 0 < s) (lt : s < 1) : 0 < bottom s :=
  div_pos (sq_pos_of_pos (sub_pos.mpr lt)) hs

private theorem continuous_log {s : ℝ} (hs : 0 < s) (lt : s < 1) :
    Continuous (fun θ => log (leftEnergy s θ)) := by
  apply Continuous.log
  · unfold leftEnergy; fun_prop
  · intro θ
    rw [shape hs]
    positivity [bottom_pos hs lt]

private theorem reflect (B : ℝ) (f : ℝ → ℝ) :
    (∫ θ in (0:ℝ)..π, f (energy B θ)) = ∫ θ in (0:ℝ)..π, f (B-2*cos θ) := by
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) (fun θ => f (B-2*cos θ)) π
  simpa [energy,cos_pi_sub] using h

theorem integral_log {s : ℝ} (hs : 0 < s) (lt : s < 1) :
    (∫ θ in (0:ℝ)..π, log (leftEnergy s θ)) = -log s*π := by
  let f (θ : ℝ) := log (leftEnergy s θ)
  have cont := continuous_log hs lt
  have mirror := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) f (2*π)
  have equal : (∫ θ in π..2*π, f θ) = ∫ θ in (0:ℝ)..π, f θ := by
    simpa [f,leftEnergy,cos_two_pi_sub,show 2*π-π=π by ring] using mirror.symm
  have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cont.intervalIntegrable 0 π)
    (cont.intervalIntegrable π (2*π))
  change (∫ θ in (0:ℝ)..π, f θ) + (∫ θ in π..2*π, f θ) = (∫ θ in (0:ℝ)..2*π, f θ) at add
  rw [equal] at add
  have mean := PoleLogarithmicSymbol.log_average hs lt
  rw [Real.circleAverage_def] at mean
  simp only [PoleLogarithmicSymbol.symbol,circleMap_zero_re,one_mul,smul_eq_mul] at mean
  change (2*π)⁻¹*(∫ θ in (0:ℝ)..2*π, f θ) = -log s at mean
  field_simp at mean
  change (∫ θ in (0:ℝ)..π, f θ) = _
  linarith

noncomputable def raw (s κ θ : ℝ) := log (leftEnergy s θ/κ)

theorem raw_cont {s κ : ℝ} (hs : 0 < s) (lt : s < 1) (hk : 0 < κ) : Continuous (raw s κ) := by
  have pos (θ : ℝ) : 0 < leftEnergy s θ := by rw [shape hs]; positivity [bottom_pos hs lt]
  exact (show Continuous (fun θ => leftEnergy s θ/κ) by unfold leftEnergy; fun_prop).log
    (fun θ => (div_pos (pos θ) hk).ne')

theorem integral_raw {s κ : ℝ} (hs : 0 < s) (lt : s < 1) (hk : 0 < κ) :
    (∫ θ in (0:ℝ)..π, raw s κ θ) = (-log s-log κ)*π := by
  have split (θ : ℝ) : raw s κ θ = log (leftEnergy s θ)-log κ := by
    apply log_div _ hk.ne'
    rw [shape hs]
    positivity [bottom_pos hs lt]
  simp_rw [split]
  rw [intervalIntegral.integral_sub ((continuous_log hs lt).intervalIntegrable _ _) intervalIntegrable_const,
    integral_log hs lt,intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  ring

theorem mean_rewrite (s κ : ℝ) :
    mean κ (s+s⁻¹) = (∫ θ in (0:ℝ)..π, max 0 (raw s κ θ))/π := by
  unfold mean clipped
  rw [reflect (s+s⁻¹) (fun t => max 0 (log (t/κ)))]
  rfl

end PoleLogMean
