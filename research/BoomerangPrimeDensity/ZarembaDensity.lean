import ZarembaAffine

/-! Transfer an exceptional-set estimate for continued fractions to a relative density among primes. -/
namespace ZarembaDensity
open Filter Real ZarembaContinuants ZarembaAffine
open scoped Topology

noncomputable def missingDenominators (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter (fun j => ¬ Represented j)

noncomputable def exceptionalPrimes (n : ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesLE n).filter (fun p => ¬ Conclusion p)

theorem subset (n : ℕ) : exceptionalPrimes n ⊆ missingDenominators n := by
  classical
  intro p hp
  obtain ⟨within, fail⟩ := Finset.mem_filter.mp hp
  obtain ⟨bound, prime⟩ := Nat.mem_primesLE.mp within
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨prime.pos, bound⟩, fun rep => fail (five_digits prime rep)⟩

/-- The five-digit exceptional-set estimate of Magee, Oh and Winter, equation (1.2). -/
def FiveDigitEstimate : Prop :=
  ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ᶠ n : ℕ in atTop, ((missingDenominators n).card : ℝ) ≤ K * (n : ℝ) ^ (1 - δ)

theorem transfer_count {δ K : ℝ}
    (input : ∀ᶠ n : ℕ in atTop, ((missingDenominators n).card : ℝ) ≤ K * (n : ℝ) ^ (1 - δ)) :
    ∀ᶠ n : ℕ in atTop, ((exceptionalPrimes n).card : ℝ) ≤ K * (n : ℝ) ^ (1 - δ) := by
  filter_upwards [input] with n bound
  exact (show ((exceptionalPrimes n).card : ℝ) ≤ (missingDenominators n).card by
    exact_mod_cast Finset.card_le_card (subset n)).trans bound

theorem prime_lower : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) * (log 2 / 2) ≤ (Nat.primeCounting n : ℝ) * log n := by
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_id_atTop.bound (show (0 : ℝ) < log 2 / 4 by positivity))
  filter_upwards [eventually_ge_atTop (2 : ℕ), cast.eventually small] with n two h
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast two
  have pos : (0 : ℝ) < n := by linarith
  have lp : 0 < log (n : ℝ) := log_pos (by linarith)
  change ‖log (n : ℝ)‖ ≤ log 2 / 4 * ‖(n : ℝ)‖ at h
  rw [Real.norm_of_nonneg lp.le, Real.norm_of_nonneg pos.le] at h
  have next := log_le_log (by positivity : (0 : ℝ) < n + 1)
    (show (n : ℝ) + 1 ≤ n * n by nlinarith)
  rw [log_mul pos.ne' pos.ne'] at next
  have count := (div_le_iff₀ lp).mp (Chebyshev.pi_ge n)
  linarith

theorem relative_zero_of_bound {δ K : ℝ} (hd : 0 < δ) (hk : 0 < K)
    (count : ∀ᶠ n : ℕ in atTop, ((exceptionalPrimes n).card : ℝ) ≤ K * (n : ℝ) ^ (1 - δ)) :
    Tendsto (fun n : ℕ => ((exceptionalPrimes n).card : ℝ) / Nat.primeCounting n) atTop (𝓝 0) := by
  let c := log 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have vanish : Tendsto (fun n : ℕ => (K / c) * (log (n : ℝ) / (n : ℝ) ^ δ)) atTop (𝓝 0) := by
    have base := (isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero.comp cast
    simpa [Function.comp_def] using base.const_mul (K / c)
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ vanish
  filter_upwards [eventually_ge_atTop (2 : ℕ), prime_lower, count] with n hn lower upper
  have two : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have realpos : (0 : ℝ) < n := by linarith
  have powpos := Real.rpow_pos_of_pos realpos δ
  change (n : ℝ) * c ≤ (Nat.primeCounting n : ℝ) * log n at lower
  have pp : 0 < (Nat.primeCounting n : ℝ) := by
    by_contra! le
    have hp : (Nat.primeCounting n : ℝ) = 0 := le_antisymm le (Nat.cast_nonneg _)
    rw [hp, zero_mul] at lower
    exact (not_lt_of_ge lower) (mul_pos realpos hc)
  have split : (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ = n := by
    rw [← Real.rpow_add realpos, sub_add_cancel, Real.rpow_one]
  have value : ((exceptionalPrimes n).card : ℝ) * (n : ℝ) ^ δ ≤ K * n := by
    simpa only [mul_assoc, split] using mul_le_mul_of_nonneg_right upper powpos.le
  have product : (((exceptionalPrimes n).card : ℝ) * (n : ℝ) ^ δ) * c ≤
      K * ((Nat.primeCounting n : ℝ) * log n) := by
    calc
      _ ≤ (K * n) * c := mul_le_mul_of_nonneg_right value hc.le
      _ = K * ((n : ℝ) * c) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left lower hk.le
  apply (div_le_iff₀ pp).mpr
  have eq : K / c * (log (n : ℝ) / (n : ℝ) ^ δ) * Nat.primeCounting n =
      (K * ((Nat.primeCounting n : ℝ) * log n)) / ((n : ℝ) ^ δ * c) := by ring
  rw [eq]
  exact (le_div_iff₀ (mul_pos powpos hc)).mpr (by simpa only [mul_assoc] using product)

theorem from_five_digit_estimate (input : FiveDigitEstimate) :
    (∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ᶠ n : ℕ in atTop, ((exceptionalPrimes n).card : ℝ) ≤ K * (n : ℝ) ^ (1 - δ)) ∧
    Tendsto (fun n : ℕ => ((exceptionalPrimes n).card : ℝ) / Nat.primeCounting n) atTop (𝓝 0) := by
  obtain ⟨δ, K, hd, hk, estimate⟩ := input
  have count := transfer_count estimate
  exact ⟨⟨δ, K, hd, hk, count⟩, relative_zero_of_bound hd hk count⟩

end ZarembaDensity
