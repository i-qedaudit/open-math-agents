import Mathlib

/-! The logarithm of the exact binomial count in the dilute range. -/
namespace PrimeSupportGrowth
open Filter Real
open scoped Topology

theorem factorial_log_per_term :
    Tendsto (fun n : ℕ => log (n.factorial : ℝ) / n - log n) atTop (𝓝 (-1)) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := (Stirling.tendsto_stirlingSeq_sqrt_pi.log
    (show Real.sqrt Real.pi ≠ 0 by positivity)).div_atTop hN
  have hlog : Tendsto (fun n : ℕ => log n / (n : ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hN
  have half : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := tendsto_const_nhds
  have h := (hs.add (half.mul ((hN.const_div_atTop (log 2)).add hlog))).sub
    (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [zero_add, mul_zero, zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Stirling.log_stirlingSeq_formula, log_mul (by norm_num : (2 : ℝ) ≠ 0) hp,
    log_div hp (exp_ne_zero 1), log_exp]
  field_simp
  ring

theorem log_choose_bounds {H k : ℕ} (hk : 0 < k) (hlt : k < H) :
    log (1 - (k : ℝ) / H) ≤ (log (H.choose k : ℝ) + log (k.factorial : ℝ)) / k - log H ∧
    (log (H.choose k : ℝ) + log (k.factorial : ℝ)) / k - log H ≤ 0 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hHr : (0 : ℝ) < H := by exact_mod_cast (hk.trans hlt)
  have hsub : (0 : ℝ) < (H - k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
  have hchoose : (0 : ℝ) < H.choose k := by exact_mod_cast Nat.choose_pos hlt.le
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have lower : (H - k) ^ k ≤ H.descFactorial k :=
    (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_succ H) k) k).trans (Nat.pow_sub_le_descFactorial H k)
  have upper := H.descFactorial_le_pow k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at lower upper
  have hl := log_le_log (pow_pos hsub k)
    (show ((H - k : ℕ) : ℝ) ^ k ≤ (k.factorial : ℝ) * H.choose k by exact_mod_cast lower)
  have hh := log_le_log (mul_pos hfac hchoose)
    (show (k.factorial : ℝ) * H.choose k ≤ (H : ℝ) ^ k by exact_mod_cast upper)
  rw [log_pow, log_mul hfac.ne' hchoose.ne'] at hl
  rw [log_pow, log_mul hfac.ne' hchoose.ne'] at hh
  have low : log ((H - k : ℕ) : ℝ) ≤ (log (H.choose k : ℝ) + log (k.factorial : ℝ)) / k := by
    apply (le_div_iff₀ hkr).mpr
    linarith [mul_comm (k : ℝ) (log ((H - k : ℕ) : ℝ))]
  have high : (log (H.choose k : ℝ) + log (k.factorial : ℝ)) / k ≤ log H := by
    apply (div_le_iff₀ hkr).mpr
    linarith [mul_comm (k : ℝ) (log (H : ℝ))]
  have frac : 1 - (k : ℝ) / H = ((H - k : ℕ) : ℝ) / H := by
    rw [Nat.cast_sub hlt.le]
    field_simp
  rw [frac, log_div hsub.ne' hHr.ne']
  exact ⟨sub_le_sub_right low _, sub_nonpos.mpr high⟩

/-- If k tends to infinity and k/H tends to zero, log(choose H k)/k equals log(H/k)+1+o(1). -/
theorem log_choose_limit {ι : Type*} {l : Filter ι} {H k : ι → ℕ}
    (hk : Tendsto k l atTop) (hlt : ∀ᶠ i in l, k i < H i)
    (hr : Tendsto (fun i => (k i : ℝ) / H i) l (𝓝 0)) :
    Tendsto (fun i => log ((H i).choose (k i) : ℝ) / k i - log ((H i : ℝ) / k i)) l (𝓝 1) := by
  have hpos := hk.eventually (eventually_gt_atTop 0)
  have hleft : Tendsto (fun i => log (1 - (k i : ℝ) / H i)) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hr).log (by norm_num)
  have hmiddle : Tendsto (fun i => (log ((H i).choose (k i) : ℝ) + log ((k i).factorial : ℝ)) /
      k i - log (H i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft tendsto_const_nhds
      ((hpos.and hlt).mono fun _ h => (log_choose_bounds h.1 h.2).1)
      ((hpos.and hlt).mono fun _ h => (log_choose_bounds h.1 h.2).2)
  have result := hmiddle.sub (factorial_log_per_term.comp hk)
  simp only [sub_neg_eq_add, zero_add] at result
  apply result.congr'
  filter_upwards [hpos, hlt] with i hi hiH
  have hrk : (k i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  have hrH : (H i : ℝ) ≠ 0 := by exact_mod_cast (hi.trans hiH).ne'
  simp only [Function.comp_apply, log_div hrH hrk, add_div]
  ring

end PrimeSupportGrowth
