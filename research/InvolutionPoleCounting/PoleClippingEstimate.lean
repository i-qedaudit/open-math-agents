import PoleLogMean

/-! An explicit clipping error and the quantitative finite-section estimate at the involution parameters. -/
namespace PoleClippingEstimate
open Real MeasureTheory PolePhaseIntegral PoleLogMean PoleParameterChange PolePhaseMesh

theorem sqrt_kappa {s : ℝ} (hs : 0 < s) (lt : s < 1) :
    sqrt (kappa s) = (1-s^2)/s := by
  rw [kappa,← div_pow,Real.sqrt_sq]
  apply div_nonneg _ hs.le
  nlinarith [mul_pos hs (sub_pos.mpr lt)]

theorem width {s : ℝ} (half : 1/2 ≤ s) (lt : s < 1) :
    sqrt (kappa s) ≤ 2*stepSize s := by
  have hs : 0 < s := by linarith
  have pos : 0 ≤ 1-s^2 := by nlinarith [mul_pos hs (sub_pos.mpr lt)]
  rw [sqrt_kappa hs lt]
  have w : (1-s^2)/s ≤ 2*(1-s^2) := (div_le_iff₀ hs).mpr (by nlinarith [mul_nonneg pos (sub_nonneg.mpr half)])
  have logle := Real.log_le_sub_one_of_pos (sq_pos_of_pos hs)
  unfold stepSize
  linarith

private theorem ratio {s : ℝ} (half : 1/2 ≤ s) (lt : s < 1) : kappa s ≤ 8*bottom s := by
  have hs : 0 < s := by linarith
  have a : (1+s)^2 ≤ 8*s := by nlinarith [mul_nonneg (sub_nonneg.mpr lt.le) (show 0 ≤ 3+s by linarith)]
  have b := mul_le_mul_of_nonneg_left a (sq_nonneg (1-s))
  unfold bottom kappa
  apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left b hs.le]

private theorem bounds_at {s θ : ℝ} (half : 1/2 ≤ s) (lt : s < 1) (angle : θ ∈ Set.Icc (0:ℝ) π) :
    let R := π/2*sqrt (kappa s)
    let y := raw s (kappa s) θ
    max 0 y-y ≤ if θ ≤ R then log 8 else 0 := by
  have hs : 0 < s := by linarith
  have ht : 0 < 1-s^2 := by nlinarith [mul_pos hs (sub_pos.mpr lt)]
  have hk : 0 < kappa s := div_pos (sq_pos_of_pos ht) (sq_pos_of_pos hs)
  have bot := bottom_pos hs lt
  dsimp only
  by_cases hit : θ ≤ π/2*sqrt (kappa s)
  · rw [if_pos hit]
    have top : kappa s ≤ 8*leftEnergy s θ := by rw [shape hs]; linarith [ratio half lt,sq_nonneg (sin (θ/2))]
    have lb : (1:ℝ)/8 ≤ leftEnergy s θ/kappa s := (le_div_iff₀ hk).mpr (by linarith)
    have logr := log_le_log (by norm_num : (0:ℝ) < 1/8) lb
    simp only [one_div,log_inv] at logr
    change max 0 (log (leftEnergy s θ/kappa s))-log (leftEnergy s θ/kappa s) ≤ log 8
    rw [sub_le_iff_le_add,max_le_iff]
    constructor <;> linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 8)]
  · rw [if_neg hit]
    have a : θ/π ≤ sin (θ/2) := by
      convert Real.mul_le_sin (x:=θ/2) (by linarith [angle.1]) (by linarith [angle.2]) using 1
      ring
    have b : sqrt (kappa s)/2 < θ/π := (lt_div_iff₀ pi_pos).mpr (by linarith [lt_of_not_ge hit])
    have large := mul_self_le_mul_self (sqrt_nonneg (kappa s)) (show sqrt (kappa s) ≤ 2*sin (θ/2) by linarith)
    have enough : kappa s ≤ leftEnergy s θ := by
      rw [shape hs]; nlinarith [sq_sqrt hk.le]
    have y : 0 ≤ raw s (kappa s) θ := log_nonneg ((one_le_div hk).mpr enough)
    rw [max_eq_right y,sub_self]

theorem clipping {s : ℝ} (half : 1/2 ≤ s) (lt : s < 1) :
    |mean (kappa s) (s+s⁻¹)-(-log s-log (kappa s))| ≤ log 8*sqrt (kappa s)/2 := by
  have hs : 0 < s := by linarith
  have ht : 0 < 1-s^2 := by nlinarith [mul_pos hs (sub_pos.mpr lt)]
  have hk : 0 < kappa s := div_pos (sq_pos_of_pos ht) (sq_pos_of_pos hs)
  let R := π/2*sqrt (kappa s)
  let f := raw s (kappa s)
  let g (θ : ℝ) := max 0 (f θ)
  let upper (θ : ℝ) := if θ ≤ R then log 8 else 0
  have cu : Antitone upper := by
    intro a b hab
    have nn := log_nonneg (by norm_num : (1:ℝ) ≤ 8)
    unfold upper
    split_ifs <;> grind
  have fi := raw_cont hs lt hk
  have gi : Continuous g := continuous_const.max fi
  have width2 : sqrt (kappa s) ≤ 2 := by
    rw [sqrt_kappa hs lt,div_le_iff₀ hs]
    nlinarith [sq_nonneg s]
  have inRange : R ∈ Set.Icc (0:ℝ) π := ⟨by dsimp [R]; positivity,
    by dsimp [R]; nlinarith [mul_le_mul_of_nonneg_left width2 pi_pos.le]⟩
  have bound : (∫ θ in (0:ℝ)..π, g θ-f θ) ≤ ∫ θ in (0:ℝ)..π, upper θ :=
    intervalIntegral.integral_mono_on pi_pos.le ((gi.sub fi).intervalIntegrable _ _) cu.intervalIntegrable
      (fun θ hθ => bounds_at half lt hθ)
  have iu : (∫ θ in (0:ℝ)..π, upper θ) = R*log 8 := by
    change (∫ θ in (0:ℝ)..π, Set.indicator {x | x ≤ R} (fun _ => log 8) θ) = _
    rw [intervalIntegral.integral_indicator inRange,intervalIntegral.integral_const]
    simp
  have nonneg : (∫ θ in (0:ℝ)..π, f θ) ≤ ∫ θ in (0:ℝ)..π,g θ :=
    intervalIntegral.integral_mono_on pi_pos.le (fi.intervalIntegrable _ _) (gi.intervalIntegrable _ _)
      (fun θ _ => le_max_right _ _)
  rw [intervalIntegral.integral_sub (gi.intervalIntegrable _ _) (fi.intervalIntegrable _ _),iu] at bound
  change (∫ θ in (0:ℝ)..π, raw s (kappa s) θ) ≤ _ at nonneg
  rw [integral_raw hs lt hk] at nonneg
  change _ - (∫ θ in (0:ℝ)..π, raw s (kappa s) θ) ≤ R*log 8 at bound
  rw [integral_raw hs lt hk] at bound
  rw [mean_rewrite]
  change |(∫ θ in (0:ℝ)..π, g θ)/π - _| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ pi_pos).mpr nonneg)),sub_le_iff_le_add,div_le_iff₀ pi_pos]
  dsimp [R] at bound
  linarith

theorem finite_count {s : ℝ} (half : 1/2 ≤ s) (lt : s < 1) (k l : ℕ) [NeZero l]
    (cap : s+s⁻¹+2 ≤ height (stepSize s) (kappa s) (k*l)) :
    let h := stepSize s
    let d (j : ℕ) := height h (kappa s) j-(s+s⁻¹)
    |h*(sigNeg (PoleJacobiBracketing.chain k l d):ℝ) + 2*log (1-s^2)| ≤
      h*((l:ℝ)+2*k+1+log 8+1/2) := by
  have hs : 0 < s := by linarith
  have ht : 0 < 1-s^2 := by nlinarith [mul_pos hs (sub_pos.mpr lt)]
  have hk : 0 < kappa s := div_pos (sq_pos_of_pos ht) (sq_pos_of_pos hs)
  have hh := (logarithmic_step hs lt).1
  have hb : 2 < s+s⁻¹ := by linarith [gap hs,bottom_pos hs lt]
  have mesh := chain_volume k l hh hk hb cap
  have clip := clipping half lt
  have cs := width half lt
  have extra : log 8*sqrt (kappa s)/2 ≤ stepSize s*log 8 := by
    nlinarith [mul_le_mul_of_nonneg_left cs (log_nonneg (by norm_num : (1:ℝ) ≤ 8))]
  have logh : stepSize s = -2*log s := by rw [stepSize,log_pow]; ring
  have center := log_kappa hs lt
  rw [abs_le] at mesh clip ⊢
  constructor <;> linarith

end PoleClippingEstimate
