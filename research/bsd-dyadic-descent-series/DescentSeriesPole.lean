import DescentSeries

/-! Rational continuation, pole order and residue of a descent series. -/

open Filter
open scoped Topology BigOperators

namespace DescentSeries

noncomputable def pole (b : ℕ) : ℂ := ((2 : ℂ) ^ b)⁻¹

noncomputable def numerator (x : ℕ → ℕ) (b N : ℕ) (z : ℂ) : ℂ :=
  (∑ i ∈ Finset.range N, (x i : ℂ) * z ^ i) * (z - pole b) -
    ((x N : ℂ) * pole b) * z ^ N

noncomputable def rationalContinuation (x : ℕ → ℕ) (b N : ℕ) (z : ℂ) : ℂ :=
  numerator x b N z / (z - pole b)

lemma analytic_numerator (x : ℕ → ℕ) (b N : ℕ) (z : ℂ) : AnalyticAt ℂ (numerator x b N) z := by
  have hid : AnalyticAt ℂ (fun t : ℂ ↦ t) z := analyticAt_id
  unfold numerator
  apply AnalyticAt.sub
  · apply AnalyticAt.mul
    · exact (Finset.range N).analyticAt_fun_sum (f := fun i (t : ℂ) ↦ (x i : ℂ) * t ^ i)
        fun i _ ↦ analyticAt_const.mul (hid.pow i)
    · exact hid.sub analyticAt_const
  · exact analyticAt_const.mul (hid.pow N)

lemma denominator_identity (b : ℕ) (z : ℂ) :
    1 - (2 : ℂ) ^ b * z = -((2 : ℂ) ^ b) * (z - pole b) := by
  unfold pole
  have hn : (2 : ℂ)^b ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring

theorem chain_hasSum_continuation {x : ℕ → ℕ} {b N : ℕ} (h : Tail x b N) {z : ℂ}
    (hz : ‖(2 : ℂ) ^ b * z‖ < 1) :
    HasSum (fun n : ℕ ↦ (x n : ℂ) * z ^ n) (rationalContinuation x b N z) := by
  have hq : (2 : ℂ)^b ≠ 0 := pow_ne_zero _ (by norm_num)
  have hd : 1 - (2 : ℂ)^b * z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at hz
    simp at hz
  have hp : z - pole b ≠ 0 := by
    intro he
    exact hd (by rw [denominator_identity, he, mul_zero])
  have heq : ((x N : ℂ) * z ^ N) / (1 - (2 : ℂ) ^ b * z) +
      ∑ n ∈ Finset.range N, (x n : ℂ) * z ^ n = rationalContinuation x b N z := by
    unfold rationalContinuation numerator
    apply (eq_div_iff hp).mpr
    rw [add_mul, denominator_identity, div_mul_eq_mul_div, mul_div_mul_right _ _ hp]
    unfold pole
    ring
  exact heq ▸ hasSum_on_disc h hz

theorem order_at_pole {x : ℕ → ℕ} {b N : ℕ} (h : Tail x b N) :
    meromorphicOrderAt (rationalContinuation x b N) (pole b) = -1 := by
  have hN : (x N : ℂ) ≠ 0 := by exact_mod_cast (h N le_rfl).1
  have hp : pole b ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
  have hn : numerator x b N (pole b) ≠ 0 := by simp [numerator, hN, hp]
  have ha := analytic_numerator x b N (pole b)
  have ho : meromorphicOrderAt (numerator x b N) (pole b) = 0 := by
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hn]
    rfl
  change meromorphicOrderAt ((numerator x b N) / (fun z : ℂ ↦ z - pole b)) (pole b) = -1
  have hden : AnalyticAt ℂ (fun z : ℂ ↦ z - pole b) (pole b) := analyticAt_id.sub analyticAt_const
  rw [meromorphicOrderAt_div ha.meromorphicAt hden.meromorphicAt,
    ho, meromorphicOrderAt_id_sub_const]
  norm_num

theorem normalized_limit (x : ℕ → ℕ) (b N : ℕ) :
    Tendsto (fun z : ℂ ↦ (z - pole b) * rationalContinuation x b N z)
      (𝓝[≠] pole b) (𝓝 (-((x N : ℂ) * (pole b) ^ (N+1)))) := by
  have hc : Tendsto (numerator x b N) (𝓝[≠] pole b) (𝓝 (numerator x b N (pole b))) :=
    (analytic_numerator x b N (pole b)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hvalue : numerator x b N (pole b) = -((x N : ℂ) * (pole b) ^ (N+1)) := by
    simp only [numerator, sub_self, mul_zero, zero_sub, pow_succ]
    ring
  rw [← hvalue]
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := ({pole b}ᶜ : Set ℂ))] with z hz
  have hs : z - pole b ≠ 0 := sub_ne_zero.mpr hz
  simp only [rationalContinuation]
  field_simp

end DescentSeries

#print axioms DescentSeries.chain_hasSum_continuation
#print axioms DescentSeries.order_at_pole
#print axioms DescentSeries.normalized_limit
