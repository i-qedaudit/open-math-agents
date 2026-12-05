import LcmPrimeSteps
import PrimeNumberTheoremAnd.Consequences

namespace LcmValues

open Filter Finset Real Asymptotics
open scoped Topology

private def inputs (M a N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun s => s.Prime ∧ s % M = a)

private noncomputable def weight (M a N : ℕ) : ℝ :=
  ∑ s ∈ inputs M a N, Real.log s

private theorem weight_limit {M a : ℕ} (hM : 0 < M) (ha : a < M) (co : a.Coprime M) :
    Tendsto (fun n : ℕ => weight M a n / n) atTop (𝓝 (1/(M.totient : ℝ))) := by
  have hp := (chebyshev_asymptotic_pnt hM co ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have tpos : 0 < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have ratio := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    change (n : ℝ)/(M.totient : ℝ) ≠ 0
    positivity)).mp hp
  apply (ratio.div_const (M.totient : ℝ)).congr'
  filter_upwards with n
  have Iic_range : Iic n = range (n+1) := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_range, Nat.lt_succ_iff]
  simp only [Pi.div_apply, Function.comp_apply, Nat.floor_natCast, weight, inputs,
    Iic_range, Finset.sum_filter, div_div_eq_mul_div]
  have rewriteSum : (∑ i ∈ range (n+1), if i.Prime then (if i % M = a then Real.log i else 0) else 0) =
      ∑ i ∈ range (n+1), if i.Prime ∧ i % M = a then Real.log i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases pi : i.Prime <;> simp [pi]
  rw [rewriteSum]
  field_simp

private theorem count_step (M a n : ℕ) :
    (inputs M a (n+1)).card = (inputs M a n).card + if (n+1).Prime ∧ (n+1)%M=a then 1 else 0 := by
  unfold inputs
  rw [Finset.range_add_one (n:=n+1), Finset.filter_insert]
  split_ifs with h
  · simp
  · simp

private theorem count_le {K u p M a B : ℕ} (hu : 0 < u) (hp : p.Prime) (hB : 2 ≤ B)
    (supply : ∀ s, B ≤ s → s.Prime → s % M = a → p ∣ K + quot K u s) (n : ℕ) :
    (inputs M a n).card ≤ B + (term K u n).factorization p := by
  induction n with
  | zero =>
    have h := Finset.card_filter_le (range 1) (fun s => s.Prime ∧ s % M = a)
    change (inputs M a 0).card ≤ _ at h
    simp only [Finset.card_range] at h
    omega
  | succ n ih =>
    by_cases hb : n+1 < B
    · have h := Finset.card_filter_le (range (n+1+1)) (fun s => s.Prime ∧ s % M = a)
      change (inputs M a (n+1)).card ≤ _ at h
      simp only [Finset.card_range] at h
      omega
    rw [count_step,valuation_step K hu (by omega)]
    by_cases h : (n+1).Prime ∧ (n+1)%M=a
    · rw [if_pos h]
      have pos := quot_pos K u (n:=n+1) (by omega)
      have v := (hp.dvd_iff_one_le_factorization (by omega : K+quot K u (n+1) ≠ 0)).mp
        (supply (n+1) (by omega) h.1 h.2)
      omega
    · rw [if_neg h]
      omega

private theorem weight_le (M a n : ℕ) :
    weight M a n ≤ (inputs M a n).card * Real.log n := by
  unfold weight
  calc
    _ ≤ ∑ _s ∈ inputs M a n, Real.log n := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hi,ps,_⟩ := Finset.mem_filter.mp hs
      have le : s ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact Real.log_le_log (by exact_mod_cast ps.pos) (by exact_mod_cast le)
    _ = _ := by simp

private theorem log_power_over (j : ℕ) :
    Tendsto (fun n : ℕ => Real.log n ^ j / n) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

/-- For p outside the coefficient, v_p(x_n) eventually exceeds a positive multiple of n/log n. -/
theorem valuation_growth {K u p : ℕ} (hu : 0 < u) (hp : p.Prime) (off : ¬p ∣ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      δ * n ≤ ((term K u n).factorization p : ℝ) * Real.log n := by
  obtain ⟨M,a,B,hM,ha,co,hB,supply⟩ := supplying_class hu hp off
  let δ : ℝ := 1 / (4 * M.totient)
  have pos : 0 < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have gap : 2*δ < 1/(M.totient:ℝ) := by dsimp [δ]; field_simp; linarith
  have main := (weight_limit hM ha co).eventually_const_lt gap
  have small : Tendsto (fun n : ℕ => (B:ℝ) * (Real.log n / n)) atTop (𝓝 0) := by
    simpa using (log_power_over 1).const_mul (B:ℝ)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [main,small.eventually_lt_const hδ,eventually_ge_atTop 2] with n h hsmall hn
  have hn' : (0:ℝ) < n := by positivity
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have H : 2*δ*n < weight M a n := (lt_div_iff₀ hn').mp h
  have HB : (B:ℝ)*Real.log n < δ*n := by
    apply (div_lt_iff₀ hn').mp
    simpa [mul_div_assoc] using hsmall
  have count : ((inputs M a n).card : ℝ) ≤ (B : ℝ) + ((term K u n).factorization p : ℝ) := by
    exact_mod_cast count_le hu hp hB supply n
  have hw := (weight_le M a n).trans (mul_le_mul_of_nonneg_right count hlog)
  linarith only [H,HB,hw]

/-- Every sufficiently late quotient is free of a given prime outside K. -/
theorem eventually_free {K u p : ℕ} (hu : 0 < u) (hp : p.Prime) (off : ¬p ∣ K) :
    ∀ᶠ n : ℕ in atTop, ¬p ∣ quot K u n := by
  obtain ⟨δ,hδ,grow⟩ := valuation_growth hu hp off
  have lp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have gap : 0 < δ * Real.log p := mul_pos hδ lp
  have small : Tendsto (fun n : ℕ => 2 * (Real.log n ^ 2 / n)) atTop (𝓝 0) := by
    simpa using (log_power_over 2).const_mul (2:ℝ)
  have later : ∀ᶠ n : ℕ in atTop, ¬p ∣ quot K u (n+1) := by
    filter_upwards [grow,small.eventually_lt_const gap,eventually_ge_atTop 2] with n h hsmall hn
    intro hd
    have pos : (0:ℝ) < n := by positivity
    have ln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hq := (hp.dvd_iff_one_le_factorization (quot_pos K u (n:=n+1) (by omega)).ne').mp hd
    rw [valuation_quot K hu (by omega),Nat.add_one_sub_one] at hq
    have comp : (term K u n).factorization p ≤ (n+1).factorization p := by omega
    have bound := Nat.le_of_dvd (Nat.zero_lt_succ n)
      ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mpr comp)
    have realBound : (p : ℝ)^((term K u n).factorization p) ≤ (n:ℝ)+1 := by exact_mod_cast bound
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos : (0:ℝ) < p) _) realBound
    rw [Real.log_pow] at hlog
    have inc : Real.log ((n:ℝ)+1) ≤ 2 * Real.log n := by
      calc
        _ ≤ Real.log ((n:ℝ)^2) := by
          apply Real.log_le_log (by positivity)
          have : (2:ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        _ = _ := by simp [Real.log_pow]
    have thin : 2*Real.log n^2 < δ*Real.log p*n := by
      apply (div_lt_iff₀ pos).mp
      simpa [mul_div_assoc] using hsmall
    have low := mul_le_mul_of_nonneg_right h lp.le
    have high := mul_le_mul_of_nonneg_right (hlog.trans inc) ln
    nlinarith only [low,high,thin]
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp later
  apply Filter.eventually_atTop.mpr
  refine ⟨B+1,?_⟩
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hB j (by omega)

end LcmValues
