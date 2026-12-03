import OAI.Combinatorics.Progressions.Results.Basic

/-! # Colorings with any fixed power of logarithmically many colors -/

namespace ProgressionRecognition
open Filter
open scoped Topology

theorem polylogarithmic_color_budget (m : ℕ → ℕ) (r : ℕ) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ᶠ N : ℕ in atTop, (m N : ℝ) ≤ C * N / (Real.log N) ^ (r + 1)) :
    ∀ᶠ N : ℕ in atTop, (⌈Real.log (N : ℝ)⌉₊ + 1) ^ r * m N < N := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hbound, hlog.eventually_gt_atTop (max 2 (2 ^ r * C)),
    eventually_gt_atTop (0 : ℕ)] with N hN hbig hpos
  let L := Real.log (N : ℝ)
  have hL2 : 2 < L := lt_of_le_of_lt (le_max_left _ _) hbig
  have hL : 0 < L := by linarith
  have hconst : (2 : ℝ) ^ r * C < L := lt_of_le_of_lt (le_max_right _ _) hbig
  have hceil : (⌈L⌉₊ : ℝ) + 1 ≤ 2 * L := by
    have h := Nat.ceil_lt_add_one hL.le
    linarith
  have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ (⌈L⌉₊ : ℝ) + 1 by positivity) hceil r
  have hp : 0 < (N : ℝ) := by exact_mod_cast hpos
  have hboundN : (m N : ℝ) ≤ C * N / L ^ (r + 1) := hN
  have real_lt : ((⌈L⌉₊ : ℝ) + 1) ^ r * m N < N := calc
    _ ≤ (2 * L) ^ r * (C * N / L ^ (r + 1)) :=
      mul_le_mul hpow hboundN (Nat.cast_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ r * C * N / L := by
      rw [mul_pow, pow_succ]
      field_simp
    _ < N := (div_lt_iff₀ hL).mpr (by nlinarith [mul_lt_mul_of_pos_right hconst hp])
  exact_mod_cast real_lt


open OAI.Erdos3

-- The next two analytic lemmas follow the corresponding OpenAI density-estimate lemmas.
theorem eventually_exp_loglog_rpow_le {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (B : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (-c * (Real.log (Real.log x)) ^ (1 + η)) ≤
        ((Real.log x) ^ B)⁻¹ := by
  have hloglog : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hpow := (tendsto_rpow_atTop hη).comp hloglog
  filter_upwards [hpow.eventually (eventually_ge_atTop (B / c)),
    hloglog.eventually (eventually_gt_atTop 0), eventually_gt_atTop (1 : ℝ)] with
    x hlarge hz hx
  have hBc : B ≤ c * (Real.log (Real.log x)) ^ η := by
    exact (div_le_iff₀ hc).mp hlarge |>.trans_eq (mul_comm _ _)
  have hmul := mul_le_mul_of_nonneg_left hBc hz.le
  have hpower : (Real.log (Real.log x)) ^ (1 + η) =
      Real.log (Real.log x) * (Real.log (Real.log x)) ^ η := by
    rw [Real.rpow_add hz, Real.rpow_one]
  rw [Real.rpow_def_of_pos (Real.log_pos hx), ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  rw [hpower]
  nlinarith

theorem logarithmic_tail_of_density {k : ℕ}
    (h : QuantitativeDensityBound k) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (extremalNumber k N : ℝ) ≤ C * N / (Real.log N) ^ B := by
  obtain ⟨C, c, η, hC, hc, hη, hbound⟩ := h
  refine ⟨C, hC, ?_⟩
  have htail := tendsto_natCast_atTop_atTop.eventually
    (eventually_exp_loglog_rpow_le hc hη B)
  filter_upwards [htail, eventually_ge_atTop 3] with N hN hN3
  apply (hbound N hN3).trans
  simpa only [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hN (show 0 ≤ C * (N : ℝ) by positivity)


def Monochromatic (k N q : ℕ) : Prop :=
  ∀ color : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧
    ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ color (a + i * d) = color a

theorem monochromatic_of_extremal_lt {k N q : ℕ} (hk : 0 < k)
    (h : q * extremalNumber k N < N) : Monochromatic k N q := by
  intro color
  obtain ⟨t, a, d, hd, hprod⟩ := monochromatic_hasAP_of_extremalNumber h color
  have ha : color a = t := by simpa using (hprod 0 hk).2
  exact ⟨a, d, hd, fun i hi => ⟨(hprod i hi).1, (hprod i hi).2.trans ha.symm⟩⟩

/-- Every fixed power of the logarithm is allowed, including the desk's fourth power.
The required density estimate is the intermediate theorem in the external formalization. -/
theorem polylogarithmic_colors_of_density {k : ℕ} (hk : 0 < k)
    (hdens : QuantitativeDensityBound k) (r : ℕ) :
    ∀ᶠ N : ℕ in atTop, Monochromatic k N ((⌈Real.log (N : ℝ)⌉₊ + 1) ^ r) := by
  obtain ⟨C, hC, htail⟩ := logarithmic_tail_of_density hdens ((r+1 : ℕ) : ℝ)
  have rate : ∀ᶠ N : ℕ in atTop,
      (extremalNumber k N : ℝ) ≤ C * N / (Real.log N) ^ (r + 1) := by
    simpa only [Real.rpow_natCast] using htail
  filter_upwards [polylogarithmic_color_budget (extremalNumber k) r hC rate] with N hN
  exact monochromatic_of_extremal_lt hk hN

/-- A finite threshold retaining the constants of the original density theorem. -/
theorem finite_colors_of_density {k : ℕ} (hk : 0 < k) (hdens : QuantitativeDensityBound k) :
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
      ∀ N q : ℕ, 3 ≤ N →
        (q : ℝ) * C * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η)) < 1 →
        Monochromatic k N q := by
  obtain ⟨C, c, η, hC, hc, hη, hb⟩ := hdens
  refine ⟨C, c, η, hC, hc, hη, fun N q hN hsmall => ?_⟩
  apply monochromatic_of_extremal_lt hk
  have positive : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h := mul_le_mul_of_nonneg_left (hb N hN) (Nat.cast_nonneg q)
  have h' := mul_lt_mul_of_pos_right hsmall positive
  have sufficient : (q : ℝ) * extremalNumber k N < N := by
    exact h.trans_lt (by simpa only [one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using h')
  exact_mod_cast sufficient

end ProgressionRecognition

#print axioms ProgressionRecognition.polylogarithmic_colors_of_density
#print axioms ProgressionRecognition.finite_colors_of_density
