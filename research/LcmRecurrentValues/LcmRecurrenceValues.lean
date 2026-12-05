import LcmLogGrowth
import LcmPowerSteps

namespace LcmValues

theorem prime_repeats {K u p : ℕ} (hu : 0 < u) (hp : p.Prime) (onK : p ∣ K) :
    {n : ℕ | 2 ≤ n ∧ quot K u n = p}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro B
  let e := preExponent K u p (B+1)+1
  have pos : 0 < (K+p).factorization p := (hp.dvd_iff_one_le_factorization
    (by have := hp.pos; omega)).mp (dvd_add onK dvd_rfl)
  have le := Nat.le_mul_of_pos_right (B+1) pos
  have high : B+1 ≤ e := by dsimp [e,preExponent]; omega
  have next : e < p^e := Nat.lt_pow_self hp.one_lt
  exact ⟨p^e,⟨by omega,forced_input hu hp onK (B+1)⟩,by omega⟩

private theorem one_on_prime_powers {K u p : ℕ} (hu : 0 < u) (hp : p.Prime) (off : ¬p ∣ K) :
    ∃ T, ∀ j, T ≤ j → quot K u (p^j) = 1 := by
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (eventually_free hu hp off)
  refine ⟨T,?_⟩
  intro j hj
  have large : j < p^j := Nat.lt_pow_self hp.one_lt
  obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow hp).mp (quot_dvd K u (p^j))
  rcases k with _|k
  · simpa using eq
  · exfalso
    apply hT (p^j) (by omega)
    rw [eq,pow_succ]
    exact dvd_mul_left _ _

private theorem zero_coefficient_unit {u n : ℕ} (hu : 0 < u) (hn : 2 ≤ n)
    (h2 : 2 ∣ n) (h3 : 3 ∣ n) : quot 0 u n = 1 := by
  by_contra h
  let p := (quot 0 u n).minFac
  have pp : p.Prime := Nat.minFac_prime h
  have pd := Nat.minFac_dvd (quot 0 u n)
  obtain ⟨k,hk⟩ := (forced_iff hu pp (dvd_zero _) hn).mp pd
  rw [hk] at h2 h3
  have h2p := Nat.prime_two.dvd_of_dvd_pow h2
  have h3p := Nat.prime_three.dvd_of_dvd_pow h3
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp h2p
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h3p
  omega

theorem one_repeats (K : ℕ) {u : ℕ} (hu : 0 < u) :
    {n : ℕ | 2 ≤ n ∧ quot K u n = 1}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  by_cases hk : K = 0
  · subst K
    intro B
    let n := 6*(B+1)
    have hn : 2 ≤ n := by dsimp [n]; omega
    have d2 : 2 ∣ n := (by decide : 2 ∣ 6).trans (dvd_mul_right _ _)
    have d3 : 3 ∣ n := (by decide : 3 ∣ 6).trans (dvd_mul_right _ _)
    exact ⟨n,⟨hn,zero_coefficient_unit hu hn d2 d3⟩,by dsimp [n]; omega⟩
  obtain ⟨p,le,hp⟩ := Nat.exists_infinite_primes (K+1)
  have off : ¬p ∣ K := fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h; omega
  obtain ⟨T,hT⟩ := one_on_prime_powers hu hp off
  intro B
  let j := B+T+1
  have large : j < p^j := Nat.lt_pow_self hp.one_lt
  have base : B+1 ≤ j := by dsimp [j]; omega
  exact ⟨p^j,⟨by omega,hT j (by dsimp [j]; omega)⟩,by omega⟩

private theorem restrict_divisor {K u d : ℕ} (hu : 0 < u)
    (freq : {n : ℕ | 2 ≤ n ∧ d ∣ quot K u n}.Infinite) : d = 1 ∨ d.Prime ∧ d ∣ K := by
  by_cases one : d = 1
  · exact Or.inl one
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime one
  have divides : p ∣ d := Nat.minFac_dvd d
  have onK : p ∣ K := by
    by_contra off
    obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp (eventually_free hu hp off)
    obtain ⟨n,hn,hn'⟩ := Set.infinite_iff_exists_gt.mp freq B
    exact hB n hn'.le (divides.trans hn.2)
  obtain ⟨n,hn,_⟩ := Set.infinite_iff_exists_gt.mp freq 1
  obtain ⟨j,hj⟩ := (forced_iff hu hp onK hn.1).mp (divides.trans hn.2)
  have dp := hn.2
  rw [hj,forced_input hu hp onK] at dp
  rcases (Nat.dvd_prime hp).mp dp with h | h
  · exact (one h).elim
  · exact Or.inr ⟨h ▸ hp,h ▸ onK⟩

/-- Complete classification of quotient values at infinitely many inputs. -/
theorem recurrent_values (K : ℕ) {u : ℕ} (hu : 0 < u) (d : ℕ) :
    {n : ℕ | 2 ≤ n ∧ quot K u n = d}.Infinite ↔ d = 1 ∨ d.Prime ∧ d ∣ K := by
  constructor
  · intro h
    apply restrict_divisor hu
    apply h.mono
    intro n hn
    exact ⟨hn.1,hn.2 ▸ dvd_rfl⟩
  · rintro (rfl | ⟨hp,onK⟩)
    · exact one_repeats K hu
    · exact prime_repeats hu hp onK

/-- The same classification holds when a value is only required to divide the quotient. -/
theorem recurrent_divisors (K : ℕ) {u : ℕ} (hu : 0 < u) (d : ℕ) :
    {n : ℕ | 2 ≤ n ∧ d ∣ quot K u n}.Infinite ↔ d = 1 ∨ d.Prime ∧ d ∣ K := by
  refine ⟨restrict_divisor hu,?_⟩
  intro h
  apply ((recurrent_values K hu d).mpr h).mono
  intro n hn
  exact ⟨hn.1,hn.2 ▸ dvd_rfl⟩

end LcmValues
