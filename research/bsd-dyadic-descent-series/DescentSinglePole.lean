import DescentSeriesPole

/-! An entire numerator and one prescribed pole characterize the exponent
of the ordinary generating function of a positive geometric tail. -/

open Filter Set
open scoped Topology

namespace DescentSeries

/-- The coefficients determine a germ at zero. The germ has a continuation
with entire numerator, linear denominator, and nonzero numerator at the pole. -/
def SinglePole (x : ℕ → ℕ) (p : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ g p ≠ 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (x n : ℂ) * z ^ n) (g z / (z - p))

lemma pole_ne_zero (b : ℕ) : pole b ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))

lemma near_origin_disc (b : ℕ) : ∀ᶠ z : ℂ in 𝓝 0, ‖(2 : ℂ)^b * z‖ < 1 := by
  have hc : Continuous (fun z : ℂ ↦ ‖(2 : ℂ)^b * z‖) := (continuous_const.mul continuous_id).norm
  exact hc.continuousAt.eventually_lt continuousAt_const (by simp)

theorem singlePole_of_tail {x : ℕ → ℕ} {b N : ℕ} (h : Tail x b N) : SinglePole x (pole b) := by
  have hN : (x N : ℂ) ≠ 0 := by exact_mod_cast (h N le_rfl).1
  refine ⟨numerator x b N, analytic_numerator x b N, ?_, ?_⟩
  · simp [numerator, hN, pole_ne_zero]
  · filter_upwards [near_origin_disc b] with z hz
    exact chain_hasSum_continuation h hz

lemma eventually_sub_ne_zero_at_origin {p : ℂ} (hp : p ≠ 0) : ∀ᶠ z : ℂ in 𝓝 0, z - p ≠ 0 := by
  have hf : Continuous (fun z : ℂ ↦ z - p) := continuous_id.sub continuous_const
  apply hf.continuousAt.eventually_ne
  simpa using hp

theorem singlePole_unique {x : ℕ → ℕ} {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (fp : SinglePole x p) (fq : SinglePole x q) : p = q := by
  obtain ⟨f, hf, hfp, sf⟩ := fp
  obtain ⟨g, hg, _, sg⟩ := fq
  have hcross : (fun z : ℂ ↦ f z * (z-q)) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ g z * (z-p)) := by
    filter_upwards [sf, sg, eventually_sub_ne_zero_at_origin hp, eventually_sub_ne_zero_at_origin hq] with z hfz hgz hz1 hz2
    exact (div_eq_div_iff hz1 hz2).mp (hfz.unique hgz)
  have hf' : AnalyticOnNhd ℂ (fun z : ℂ ↦ f z * (z-q)) univ :=
    fun z _ ↦ (hf z).mul (analyticAt_id.sub analyticAt_const)
  have hg' : AnalyticOnNhd ℂ (fun z : ℂ ↦ g z * (z-p)) univ :=
    fun z _ ↦ (hg z).mul (analyticAt_id.sub analyticAt_const)
  have he := congrFun (hf'.eq_of_eventuallyEq hg' hcross) p
  change f p * (p - q) = g p * (p - p) at he
  rw [sub_self, mul_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hfp)

lemma pole_injective : Function.Injective pole := by
  intro a b he
  have hp := congrArg (fun z : ℂ ↦ ‖z⁻¹‖) he
  simp only [pole, inv_inv, norm_pow, Complex.norm_ofNat] at hp
  exact (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)) hp

theorem exponent_iff_singlePole {x : ℕ → ℕ} {b N : ℕ} (h : Tail x b N) (a : ℕ) :
    b = a ↔ SinglePole x (pole a) := by
  refine ⟨fun he ↦ he ▸ singlePole_of_tail h, fun hsa ↦ ?_⟩
  exact pole_injective (singlePole_unique (pole_ne_zero b) (pole_ne_zero a)
    (singlePole_of_tail h) hsa)

lemma hasSum_single_coefficient {x : ℕ → ℕ} (h : ∀ n : ℕ, n ≠ 0 → x n = 0) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (x n : ℂ) * z^n) (x 0 : ℂ) := by
  have hs := hasSum_single (f := fun n : ℕ ↦ (x n : ℂ) * z^n) 0
    (fun n hn ↦ by simp [h n hn])
  simpa using hs

lemma positive_level_of_divergence {x : ℕ → ℕ} {z : ℂ}
    (h : ¬ Summable fun n : ℕ ↦ (x n : ℂ) * z ^ n) :
    ∃ n : ℕ, n ≠ 0 ∧ x n ≠ 0 := by
  by_contra! hz
  exact h (hasSum_single_coefficient hz z).summable

lemma positive_level_of_singlePole {x : ℕ → ℕ} {p : ℂ} (hp : p ≠ 0) (spec : SinglePole x p) :
    ∃ n : ℕ, n ≠ 0 ∧ x n ≠ 0 := by
  by_contra! hx
  obtain ⟨g, hg, hgp, hs⟩ := spec
  have germ : g =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ (x 0 : ℂ) * (z-p)) := by
    filter_upwards [hs, eventually_sub_ne_zero_at_origin hp] with z hz hd
    exact (div_eq_iff hd).mp (hz.unique (hasSum_single_coefficient hx z))
  have hG : AnalyticOnNhd ℂ g Set.univ := fun z _ ↦ hg z
  have hlin : AnalyticOnNhd ℂ (fun z : ℂ ↦ (x 0 : ℂ) * (z-p)) Set.univ :=
    fun _ _ ↦ analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have he := congrFun (hG.eq_of_eventuallyEq hlin germ) p
  exact hgp (by simpa using he)

end DescentSeries

#print axioms DescentSeries.singlePole_of_tail
#print axioms DescentSeries.singlePole_unique
#print axioms DescentSeries.exponent_iff_singlePole

#print axioms DescentSeries.positive_level_of_divergence
#print axioms DescentSeries.positive_level_of_singlePole
