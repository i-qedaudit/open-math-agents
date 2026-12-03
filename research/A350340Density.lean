import PrimeNumberTheoremAnd.Consequences
import A350340

/-!
# Relative densities of permitted prime residues

The external import is PrimeNumberTheoremAnd at
55270df807213fc3584523d09e0311d7dc073ff5, built against Mathlib 4.33.1.
-/

namespace A350340

open Filter Finset Real Asymptotics
open scoped Topology

noncomputable def classWeight (q a n : ℕ) : ℝ :=
  ∑ p ∈ (Iic n).filter Nat.Prime, if p % q = a then Real.log p else 0

noncomputable def primeWeight (s : Finset ℕ) : ℝ := ∑ p ∈ s, Real.log p

theorem classWeight_limit {q a : ℕ} (hq : 0 < q) (cop : a.Coprime q) (ha : a < q) :
    Tendsto (fun n : ℕ => classWeight q a n / n) atTop (𝓝 (1/(q.totient : ℝ))) := by
  have hp := (chebyshev_asymptotic_pnt hq cop ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have tpos : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have ratio := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    change (n : ℝ)/(q.totient : ℝ) ≠ 0
    positivity)).mp hp
  have step := ratio.div_const (q.totient : ℝ)
  apply step.congr'
  filter_upwards with n
  simp only [Pi.div_apply,Function.comp_apply,Nat.floor_natCast,classWeight,div_div_eq_mul_div]
  field_simp

noncomputable def residuePrimes (R : Finset ℕ) (q n : ℕ) : Finset ℕ :=
  n.primesLE.filter (fun p => p % q ∈ R)

theorem primesLE_eq_Iic (n : ℕ) : n.primesLE = (Iic n).filter Nat.Prime := by
  ext p; simp [Nat.mem_primesLE]

theorem residueWeight (R : Finset ℕ) (q n : ℕ) :
    primeWeight (residuePrimes R q n) = ∑ a ∈ R, classWeight q a n := by
  simp only [primeWeight, residuePrimes, primesLE_eq_Iic, Finset.sum_filter, classWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases pp : p.Prime
  · simp only [pp, if_true, Finset.sum_ite_eq]
  · simp [pp]

theorem residueWeight_limit {q : ℕ} (hq : 0 < q) (R : Finset ℕ)
    (classes : ∀ a ∈ R, a.Coprime q ∧ a < q) :
    Tendsto (fun n : ℕ => primeWeight (residuePrimes R q n) / n)
      atTop (𝓝 ((R.card : ℝ)/q.totient)) := by
  have hs := tendsto_finsetSum R (fun a ha => classWeight_limit hq (classes a ha).1 (classes a ha).2)
  simpa only [residueWeight, Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one_div] using hs

theorem allWeight_limit :
    Tendsto (fun n : ℕ => primeWeight n.primesLE / n) atTop (𝓝 1) := by
  have b := classWeight_limit (q := 1) (a := 0) (by decide) (by decide) (by decide)
  simpa [classWeight, primeWeight, primesLE_eq_Iic, Nat.mod_one] using b

theorem allCount_limit :
    Tendsto (fun n : ℕ => (n.primesLE.card : ℝ)*Real.log n/n) atTop (𝓝 1) := by
  have equiv := pi_alt'.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have ratio := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    change (n : ℝ)/Real.log n ≠ 0
    have one : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have := Real.log_pos one
    positivity)).mp equiv
  apply ratio.congr'
  filter_upwards with n
  simp [Pi.div_apply, Function.comp_apply, Nat.primesLE_card_eq_primeCounting,
    div_div_eq_mul_div]

theorem weight_gap {s : Finset ℕ} {n : ℕ} (hs : s ⊆ n.primesLE) :
    0 ≤ (s.card : ℝ)*Real.log n-primeWeight s ∧
    (s.card : ℝ)*Real.log n-primeWeight s ≤
      (n.primesLE.card : ℝ)*Real.log n-primeWeight n.primesLE := by
  have gap (t : Finset ℕ) :
      (t.card : ℝ)*Real.log n-primeWeight t = ∑ p ∈ t, (Real.log n-Real.log p) := by
    simp [primeWeight, Finset.sum_sub_distrib]
  have nonneg (p : ℕ) (hp : p ∈ n.primesLE) : 0 ≤ Real.log n - Real.log p := by
    have b := Nat.mem_primesLE.mp hp
    exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast b.2.pos) (by exact_mod_cast b.1))
  rw [gap,gap]
  exact ⟨Finset.sum_nonneg (fun p hp => nonneg p (hs hp)),
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => nonneg p hp)⟩

theorem count_limit_of_weight {s : ℕ → Finset ℕ} (hs : ∀ n, s n ⊆ n.primesLE) {d : ℝ}
    (hw : Tendsto (fun n : ℕ => primeWeight (s n)/n) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => ((s n).card : ℝ)*Real.log n/n) atTop (𝓝 d) := by
  have bound := allCount_limit.sub allWeight_limit
  have van : Tendsto (fun n : ℕ => ((s n).card : ℝ)*Real.log n/n-primeWeight (s n)/n)
      atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards with n
      rw [←sub_div]; exact div_nonneg (weight_gap (hs n)).1 (by positivity)
    · filter_upwards with n
      apply (show _ ≤ ((n.primesLE.card : ℝ)*Real.log n/n-primeWeight n.primesLE/n) from ?_)
      rw [←sub_div,←sub_div]; exact div_le_div_of_nonneg_right (weight_gap (hs n)).2 (by positivity)
    · simpa only [sub_self] using bound
  simpa only [sub_add_cancel, zero_add] using van.add hw

theorem residueCount_limit {q : ℕ} (hq : 0 < q) (R : Finset ℕ)
    (classes : ∀ a ∈ R, a.Coprime q ∧ a < q) :
    Tendsto (fun n : ℕ => ((residuePrimes R q n).card : ℝ)*Real.log n/n)
      atTop (𝓝 ((R.card : ℝ)/q.totient)) :=
  count_limit_of_weight (fun _ => Finset.filter_subset _ _) (residueWeight_limit hq R classes)

/-! ## Primes compatible with a prescribed prime -/

open Filter Finset Real
open scoped Topology

theorem permitted_residue {p q : ℕ} (hp : p.Prime) (big : 5 ≤ p)
    (hq : q.Prime) (ne : p ≠ q) :
    ¬p ∣ q^2-1 ↔ q % p ∈ Icc 2 (p-2) := by
  have nonzero : q % p ≠ 0 := fun h =>
    ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h))
  have size := Nat.mod_lt q hp.pos
  have one : p ∣ q-1 ↔ q % p = 1 := by
    rw [←Nat.modEq_iff_dvd' hq.one_le]
    change 1 % p = q % p ↔ _
    rw [Nat.mod_eq_of_lt hp.one_lt,eq_comm]
  have last : p ∣ q+1 ↔ q % p = p-1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt]
    by_cases edge : q % p + 1 = p
    · rw [edge,Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (show q%p+1 < p by omega)]; omega
  rw [prime_dvd_sq_sub_one hp hq.pos,one,last,mem_Icc]
  omega

noncomputable def partners (p n : ℕ) : Finset ℕ :=
  n.primesLE.filter (fun q => q ≠ p ∧ ¬p ∣ q^2-1 ∧ ¬q ∣ p^2-1)

theorem partners_limits {p : ℕ} (hp : p.Prime) (big : 5 ≤ p) :
    Tendsto (fun n : ℕ => ((partners p n).card : ℝ)*Real.log n/n) atTop
      (𝓝 (((p-3 : ℕ) : ℝ)/(p-1 : ℕ))) := by
  let R := Icc 2 (p-2)
  have cr (a : ℕ) (ha : a ∈ R) : a.Coprime p ∧ a < p := by
    have bounds := mem_Icc.mp ha
    refine ⟨Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr ?_),by omega⟩
    intro divides
    have := Nat.le_of_dvd (by omega : 0 < a) divides
    omega
  have card : R.card = p-3 := by simp only [R,Nat.card_Icc]; omega
  have ap := residueCount_limit hp.pos R cr
  rw [card,Nat.totient_prime hp] at ap
  have sets (n : ℕ) : partners p n ⊆ residuePrimes R p n ∧
      residuePrimes R p n ⊆ partners p n ∪ Iic (p^2) := by
    constructor
    · intro q hq
      have info := Finset.mem_filter.mp hq
      have pq := (Nat.mem_primesLE.mp info.1).2
      exact Finset.mem_filter.mpr ⟨info.1,(permitted_residue hp big pq info.2.1.symm).mp info.2.2.1⟩
    · intro q hq
      have info := mem_filter.mp hq
      by_cases little : q ≤ p^2
      · exact mem_union_right _ (mem_Iic.mpr little)
      have lp : p < q := by nlinarith
      have pq := (Nat.mem_primesLE.mp info.1).2
      apply mem_union_left _
      refine mem_filter.mpr ⟨info.1,lp.ne', (permitted_residue hp big pq lp.ne).mpr info.2,?_⟩
      intro divides
      have square := Nat.pow_le_pow_left big 2
      have pos : 0 < p^2-1 := by norm_num at square; omega
      have := Nat.le_of_dvd pos divides
      omega
  have gap (n : ℕ) : 0 ≤ ((residuePrimes R p n).card : ℝ)-(partners p n).card ∧
      ((residuePrimes R p n).card : ℝ)-(partners p n).card ≤ (Iic (p^2)).card := by
    have h1 := card_le_card (sets n).1
    have h2 := (card_le_card (sets n).2).trans (card_union_le _ _)
    constructor <;> exact_mod_cast (by omega)
  have logRate : Tendsto (fun n : ℕ => Real.log n/(n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr'
    filter_upwards with n
    simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  have err : Tendsto (fun n : ℕ =>
      (((residuePrimes R p n).card : ℝ)-(partners p n).card)*(Real.log n/n)) atTop (𝓝 0) := by
    apply squeeze_zero'
    · exact Eventually.of_forall fun n => mul_nonneg (gap n).1
        (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _))
    · exact Eventually.of_forall fun n => mul_le_mul_of_nonneg_right (gap n).2
        (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _))
    · simpa only [mul_zero] using logRate.const_mul (((Iic (p^2)).card : ℕ) : ℝ)
  have result := ap.sub err
  rw [sub_zero] at result
  apply result.congr'
  filter_upwards with n
  ring

/-- The fraction of all primes that can accompany a fixed prime in a compatible product. -/
theorem partners_relative_density {p : ℕ} (hp : p.Prime) (big : 5 ≤ p) :
    Tendsto (fun n : ℕ => ((partners p n).card : ℝ) / n.primesLE.card) atTop
      (𝓝 (((p-3 : ℕ) : ℝ)/(p-1 : ℕ))) := by
  have h := (partners_limits hp big).div allCount_limit one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have one : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ln : Real.log n ≠ 0 := (Real.log_pos one).ne'
  have nn : (n : ℝ) ≠ 0 := by positivity
  change (((partners p n).card : ℝ)*Real.log n/n) / ((n.primesLE.card : ℝ)*Real.log n/n) = _
  rw [div_div_div_cancel_right₀ nn, mul_div_mul_right _ _ ln]

end A350340
