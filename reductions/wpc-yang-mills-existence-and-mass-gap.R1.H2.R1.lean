import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2
-- Credit: @i-qedaudit

/-!
A sufficient criterion for the discrete finite mass gap.
The construction hypothesis asks for a continuum theory with a nonzero
centered trace field. The clustering hypothesis asks for a common positive
decay rate on a dense family of probes in each such theory. The prefactor
and the first Euclidean time at which the bound holds may depend on the probe.
The analytic argument is the elementary lower bound for positive spectral
Laplace transforms, as in Keller, Lenz, Vogt and Wojciechowski, Theorem 2.1.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Filter
open scoped Topology

def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧ T.centeredTrace ≠ 0

def H2 : Prop :=
  ∀ (g : GaugeGroup), 1 ≤ g.n → g.IsSimple →
    ∀ (C : WilsonFamily g), WilsonRegularity C →
    ∀ (order : ℕ → ℕ), StrictMono order →
    ∀ (T : Hierarchy C), T.Properties order → HasCurvatureFieldContent T →
      HasTranslationStressTensor T → T.centeredTrace ≠ 0 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ D : Set T.H.carrier, Dense D ∧
        ∀ ψ ∈ D, ∃ c : ℝ, ∀ᶠ n : ℕ in atTop,
          (∫ p in {p | 0 < time p}, Real.exp (-(n : ℝ) * time p) ∂(T.theory.energyMomentum.diagonal ψ))
            ≤ c * Real.exp (-(n : ℝ) * δ)

lemma positive_laplace_integrable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {E : α → ℝ} (hE : Measurable E) (n : ℕ) :
    IntegrableOn (fun p ↦ Real.exp (-(n : ℝ) * E p)) {p | 0 < E p} μ := by
  have hs : MeasurableSet {p | 0 < E p} := measurableSet_lt measurable_const hE
  refine (integrable_const (μ := μ.restrict {p | 0 < E p}) (1 : ℝ)).mono' ?_ ?_
  · exact (Real.continuous_exp.measurable.comp (measurable_const.mul hE)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hs] with p hp
    have hp' : 0 ≤ E p := le_of_lt hp
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hp')

lemma laplace_decay_forces_band_null {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {E : α → ℝ} (hE : Measurable E)
    {δ b C : ℝ} (hb : b < δ)
    (decay : ∀ᶠ n : ℕ in atTop,
      (∫ p in {p | 0 < E p}, Real.exp (-(n : ℝ) * E p) ∂μ) ≤ C * Real.exp (-(n : ℝ) * δ)) :
    μ {p | 0 < E p ∧ E p < b} = 0 := by
  let A := {p | 0 < E p ∧ E p < b}
  let S := {p | 0 < E p}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const hE).inter (measurableSet_lt hE measurable_const)
  have hAS : A ⊆ S := fun _ h ↦ h.1
  have lower (n : ℕ) :
      μ.real A * Real.exp (-(n : ℝ) * b) ≤ ∫ p in S, Real.exp (-(n : ℝ) * E p) ∂μ := by
    have hint := positive_laplace_integrable μ hE n
    calc
      μ.real A * Real.exp (-(n : ℝ) * b)
          = ∫ _ in A, Real.exp (-(n : ℝ) * b) ∂μ := by simp [smul_eq_mul]
      _ ≤ ∫ p in A, Real.exp (-(n : ℝ) * E p) ∂μ := by
        apply setIntegral_mono_on (integrable_const _) (hint.mono_set hAS) hA
        intro p hp
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp.2.le (neg_nonpos.mpr (Nat.cast_nonneg n)))
      _ ≤ _ := setIntegral_mono_set hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hAS.eventuallyLE
  have bounded : ∀ᶠ n : ℕ in atTop, μ.real A ≤ C * Real.exp ((b - δ) * (n : ℝ)) := by
    filter_upwards [decay] with n hn
    have h := mul_le_mul_of_nonneg_right ((lower n).trans hn) (Real.exp_pos ((n : ℝ) * b)).le
    simpa only [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one,
      show -((n : ℝ) * δ) + (n : ℝ) * b = (b - δ) * (n : ℝ) by ring] using h
  have hlim : Tendsto (fun n : ℕ ↦ C * Real.exp ((b - δ) * (n : ℝ))) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr hb)))
  have hzero : μ.real A ≤ 0 := by simpa using le_of_tendsto_of_tendsto tendsto_const_nhds hlim bounded
  exact (measureReal_eq_zero_iff).mp (le_antisymm hzero measureReal_nonneg)

lemma continuous_energy_time : Continuous time := PiLp.continuous_apply 2 _ timeAxis

lemma measurable_energy_band (b : ℝ) : MeasurableSet {p | 0 < time p ∧ time p < b} :=
  (measurableSet_lt measurable_const continuous_energy_time.measurable).inter
    (measurableSet_lt continuous_energy_time.measurable measurable_const)

lemma projection_zero_of_dense_diagonal {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {A : Set Spacetime} (hA : MeasurableSet A) {D : Set H.carrier} (hD : Dense D)
    (null : ∀ ψ ∈ D, E.diagonal ψ A = 0) : E.projection A = 0 := by
  have idempotent : (E.projection A).comp (E.projection A) = E.projection A := by
    simpa only [inter_self] using E.intersection hA hA
  have eq_on : EqOn (E.projection A) (fun _ ↦ 0) D := by
    intro ψ hψ
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      inner ℂ (E.projection A ψ) (E.projection A ψ)
          = inner ℂ ψ ((E.projection A).adjoint (E.projection A ψ)) :=
              ((E.projection A).adjoint_inner_right ψ (E.projection A ψ)).symm
      _ = inner ℂ ψ (E.projection A ψ) := by
        rw [E.selfAdjoint hA, ← ContinuousLinearMap.comp_apply, idempotent]
      _ = 0 := by rw [← E.diagonalIdentity hA]; simp [Measure.real, null ψ hψ]
  ext ψ
  exact eq_on.closure (E.projection A).continuous continuous_const (hD ψ)

lemma gap_of_dense_laplace {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {δ : ℝ} (hδ : 0 < δ) {D : Set H.carrier} (hD : Dense D)
    (decay : ∀ ψ ∈ D, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (∫ p in {p | 0 < time p}, Real.exp (-(n : ℝ) * time p) ∂(E.diagonal ψ))
        ≤ C * Real.exp (-(n : ℝ) * δ)) :
    ∃ k : ℕ, E.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk' : 1 < δ * ((k : ℝ) + 1) := by
    have h := (div_lt_iff₀ hδ).mp hk
    nlinarith
  have hb : 1 / ((k : ℝ) + 1) < δ := (div_lt_iff₀ (by positivity)).mpr hk'
  refine ⟨k, projection_zero_of_dense_diagonal E (measurable_energy_band _) hD ?_⟩
  intro ψ hψ
  obtain ⟨C, hC⟩ := decay ψ hψ
  exact laplace_decay_forces_band_null (E.diagonal ψ)
    continuous_energy_time.measurable hb hC

lemma measurable_forward_cone : MeasurableSet forwardCone := by
  have hc : Continuous spatial :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc)
  exact (isClosed_le hc.norm continuous_energy_time).measurableSet

lemma zero_of_cone_nonpositive {p : Spacetime} (hc : p ∈ forwardCone) (ht : time p ≤ 0) :
    p = 0 := by
  have hspace : ‖spatial p‖ ≤ time p := hc
  have hz : spatial p = 0 := norm_le_zero_iff.mp (hspace.trans ht)
  have ht0 : time p = 0 := le_antisymm ht ((norm_nonneg _).trans hspace)
  apply PiLp.ext
  intro i
  refine Fin.lastCases (motive := fun i : Fin 4 ↦ p i = (0 : Spacetime) i) ?_ ?_ i
  · exact ht0
  · intro j
    exact congrArg (fun v : Space ↦ v j) hz

lemma diagonal_null_of_projection_zero {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {A : Set Spacetime} (hA : MeasurableSet A) (hn : E.projection A = 0) (ψ : H.carrier) :
    E.diagonal ψ A = 0 := by
  apply (measureReal_eq_zero_iff).mp
  have hi := E.diagonalIdentity hA ψ
  rw [hn] at hi
  simpa using hi

lemma finite_cutoff_of_translation {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (hW : T.W0) {ψ : H.carrier} {x : Spacetime}
    (moves : T.translations.operator x ψ ≠ ψ) :
    ∃ m : ℕ, T.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0 := by
  by_contra! h
  have hpos : T.energyMomentum.diagonal ψ {p | 0 < time p} = 0 := by
    apply measure_mono_null (t := ⋃ m : ℕ, {p | 0 < time p ∧ time p < (m : ℝ) + 1})
    · intro p hp
      obtain ⟨m, hm⟩ := exists_nat_gt (time p)
      exact mem_iUnion.mpr ⟨m, hp, by linarith⟩
    · exact measure_iUnion_null fun m ↦
        diagonal_null_of_projection_zero _ (measurable_energy_band _) (h m) ψ
  have hcone := diagonal_null_of_projection_zero T.energyMomentum
    measurable_forward_cone.compl hW.positiveEnergy ψ
  have hs : ∀ᵐ p ∂(T.energyMomentum.diagonal ψ), p = 0 := by
    apply ae_iff.mpr
    apply measure_mono_null _ (measure_union_null hpos hcone)
    intro p hp
    by_cases ht : 0 < time p
    · exact Or.inl ht
    · exact Or.inr fun hc ↦ hp (zero_of_cone_nonpositive hc (le_of_not_gt ht))
  have hchar : charFun (T.energyMomentum.diagonal ψ) x = charFun (T.energyMomentum.diagonal ψ) 0 := by
    apply integral_congr_ae
    filter_upwards [hs] with p hp
    simp [hp]
  rw [hW.spectralRepresentation, hW.spectralRepresentation, T.translations.identity] at hchar
  change inner ℂ ψ (T.translations.operator x ψ) = inner ℂ ψ ψ at hchar
  have hnorm := norm_sub_sq (𝕜 := ℂ) ψ (T.translations.operator x ψ)
  rw [hchar, T.translations.unitary] at hnorm
  have hself : RCLike.re (inner ℂ ψ ψ) = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq _
  rw [hself] at hnorm
  exact moves (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (ψ - T.translations.operator x ψ)]))).symm

lemma translated_state_of_nonzero_centered_trace {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) {order : ℕ → ℕ} (hT : T.Properties order)
    (trace_ne : T.centeredTrace ≠ 0) :
    ∃ (ψ : T.H.carrier) (x : Spacetime), T.theory.translations.operator x ψ ≠ ψ := by
  by_contra! fixed
  have label_ne : T.toLabel 4 T.centeredTrace ≠ 0 := by
    intro hz
    apply trace_ne
    apply hT.reconstruction.injective 4
    simpa using hz
  obtain ⟨f, acts⟩ := hT.reconstruction.faithful _ label_ne
  have spans (v : T.theory.fields.domain) :
      ∃ c : ℂ, c • T.theory.fields.vacuum = v := by
    obtain ⟨c, hc⟩ := hT.reconstruction.wightman.w0.uniqueVacuum v.val (fixed v.val)
    exact ⟨c, Subtype.ext hc⟩
  obtain ⟨c, hc⟩ := spans (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum)
  have hv : T.theory.fields.vacuum.val ≠ 0 := by
    intro hz
    have hnorm := hT.reconstruction.wightman.w1.domain.normalizedVacuum
    simp [hz] at hnorm
  have hc0 : c = 0 := by
    have hz := hT.nonfree.centered f
    rw [← hc] at hz
    change inner ℂ T.theory.fields.vacuum.val (c • T.theory.fields.vacuum.val) = 0 at hz
    rw [inner_smul_right] at hz
    exact (mul_eq_zero.mp hz).resolve_right (fun h ↦ hv ((inner_self_eq_zero (𝕜 := ℂ)).mp h))
  have hact : T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum = 0 := by
    simpa [hc0] using hc.symm
  apply acts
  apply LinearMap.ext
  intro v
  obtain ⟨a, ha⟩ := spans v
  rw [← ha, map_smul, hact, smul_zero, LinearMap.zero_apply]

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H2 := by
  intro construct cluster g hn hg
  obtain ⟨C, hC, order, ho, T, hT, hfields, hstress, htrace⟩ := construct g hn hg
  obtain ⟨δ, hδ, D, hD, hdecay⟩ := cluster g hn hg C hC order ho T hT hfields hstress htrace
  obtain ⟨k, hk⟩ := gap_of_dense_laplace T.theory.energyMomentum hδ hD hdecay
  obtain ⟨ψ, x, hx⟩ := translated_state_of_nonzero_centered_trace T hT htrace
  obtain ⟨m, hm⟩ := finite_cutoff_of_translation T.theory hT.reconstruction.wightman.w0 hx
  exact ⟨C, hC, order, ho, T, hT, hfields, hstress, k, m, hk, hm⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1
