import CoprimeIntervals

open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.Moebius Topology

namespace CoprimeParts

theorem sieveError_le {n : ℕ} (hn : 0 < n) :
    sieveError n ≤ (2 : ℝ)^n.primeFactors.card := by
  classical
  have h₁ : sieveError n = ((n.divisors.filter Squarefree).card : ℝ) := by
    unfold sieveError
    simp only [← Int.cast_abs, abs_moebius, Int.cast_ite, Int.cast_one, Int.cast_zero]
    simp
  have h₂ : (n.divisors.filter Squarefree).card ≤ n.primeFactors.powerset.card := by
    apply Finset.card_le_card_of_injOn Nat.primeFactors
    · intro d hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hn.ne')
    · intro d hd e he h
      rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2,
        ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp he).2, h]
  rw [h₁]
  exact_mod_cast h₂.trans_eq (Finset.card_powerset _)

theorem totient_lower (n : ℕ) : n ≤ n.totient * 2^n.primeFactors.card := by
  have hprime {p : ℕ} (hp : p ∈ n.primeFactors) : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p-1) := Finset.prod_pos fun p hp => by
    have := hprime hp
    omega
  apply Nat.le_of_mul_le_mul_right (c := ∏ p ∈ n.primeFactors, (p-1)) _ hpos
  rw [← Nat.totient_mul_prod_primeFactors, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2 * (p-1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have := hprime hp
      omega
    _ = _ := by simp [Finset.prod_mul_distrib]

/-- The factor arising from the sieve and the normalization is subpolynomial. -/
theorem four_pow_omega_bound {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (4 : ℝ)^n.primeFactors.card ≤ C * (n : ℝ)^r := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4)
  refine ⟨4^K, by positivity, ?_⟩
  intro n hn
  have hsmall : (n.primeFactors.filter (· < K)).card ≤ K := by
    exact (Finset.card_le_card (show n.primeFactors.filter (· < K) ⊆ Finset.range K from
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans_eq (Finset.card_range K)
  calc
    (4 : ℝ)^n.primeFactors.card = ∏ _p ∈ n.primeFactors, (4 : ℝ) := by simp
    _ ≤ ∏ p ∈ n.primeFactors, ((if p < K then (4 : ℝ) else 1) * (p : ℝ)^r) := by
      apply Finset.prod_le_prod (fun _ _ => by norm_num)
      intro p hp
      by_cases hk : p < K
      · rw [if_pos hk]
        have hh := Real.one_le_rpow (by exact_mod_cast (Nat.one_le_of_lt
          (Nat.prime_of_mem_primeFactors hp).one_lt) : (1 : ℝ) ≤ p) hr.le
        linarith
      · simpa [hk] using hK p (Nat.le_of_not_gt hk)
    _ = (4 : ℝ)^(n.primeFactors.filter (· < K)).card * ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ)^r := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
        Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _, Nat.cast_prod]
    _ ≤ _ := by
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hsmall)
        (Real.rpow_le_rpow (by positivity) _ hr.le) (by positivity) (by positivity)
      exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

end CoprimeParts
