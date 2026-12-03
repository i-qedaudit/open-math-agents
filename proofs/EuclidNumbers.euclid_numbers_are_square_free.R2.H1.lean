import OMAReductions.R_EuclidNumbers_euclid_numbers_are_square_free_R2
import Mathlib.NumberTheory.Primorial

/-! A finite primorial certifies excluded squared prime divisors at every Euclid index. -/

namespace EuclidPrefix

def before (k : ℕ) : List ℕ := (List.range k).filter fun i => decide i.Prime

theorem before_prod (k : ℕ) :
    (before k).prod = ∏ p ∈ (Finset.range k).filter Nat.Prime, p := by
  have h : (before k).Nodup := List.Nodup.filter _ List.nodup_range
  have ht : (before k).toFinset = (Finset.range k).filter Nat.Prime := by
    ext a
    simp [before]
  simpa [ht] using (List.prod_toFinset id h).symm

theorem euclid_prefix (n : ℕ) :
    EuclidNumbers.Euclid n = 1+(before (Nat.nth Nat.Prime n)).prod := by
  unfold EuclidNumbers.Euclid
  rw [before_prod]
  congr 1
  induction n with
  | zero => simp [Nat.nth_prime_zero_eq_two]; decide
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.filter_range_nth_eq_insert_of_infinite Nat.infinite_setOfPred_prime]
    rw [Finset.prod_insert (by simp)]
    rw [ih, mul_comm]

def checkPrefixes (m m2 acc : ℕ) : List ℕ → Bool
  | [] => decide (Nat.gcd (1+acc) m2 ∣ m)
  | a::as => decide (Nat.gcd (1+acc) m2 ∣ m) && checkPrefixes m m2 (acc*a) as

theorem check_prefix (m m2 : ℕ) (front rest : List ℕ) (acc : ℕ)
    (h : checkPrefixes m m2 acc (front++rest) = true) :
    Nat.gcd (1+acc*front.prod) m2 ∣ m := by
  induction front generalizing acc with
  | nil =>
    simp only [List.nil_append, List.prod_nil, Nat.mul_one] at *
    cases rest with
    | nil => exact of_decide_eq_true h
    | cons a t =>
      simp only [checkPrefixes, Bool.and_eq_true] at h
      exact of_decide_eq_true h.1
  | cons x xs ih =>
    simp only [List.cons_append, checkPrefixes, Bool.and_eq_true] at h
    simpa [Nat.mul_assoc] using ih (acc*x) h.2

theorem before_prefix {k N : ℕ} (hk : k ≤ N) : before k <+: before N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold before
  rw [List.range_add]
  exact List.IsPrefix.filter _ (List.prefix_append _ _)

theorem bound_sound (T : ℕ)
    (h : checkPrefixes (before (T+1)).prod ((before (T+1)).prod ^ 2) 1 (before (T+1)) = true)
    (n q : ℕ) (hq : q.Prime) (hT : q ≤ T) : ¬ q^2 ∣ EuclidNumbers.Euclid n := by
  have hm : (before (T+1)).prod = primorial T := before_prod _
  have hqM : q ∣ (before (T+1)).prod := hm ▸ hq.dvd_primorial_iff.mpr hT
  let k := Nat.nth Nat.Prime n
  rw [euclid_prefix]
  change ¬ q^2 ∣ 1+(before k).prod
  intro he
  have hqe : q ∣ 1+(before k).prod := (dvd_pow_self q (by decide : 2 ≠ 0)).trans he
  by_cases hk : k ≤ T+1
  · obtain ⟨tail,ht⟩ := before_prefix hk
    have checked := check_prefix _ _ (before k) tail 1 (ht ▸ h)
    rw [ht] at checked
    simp only [one_mul] at checked
    have bad : q^2 ∣ (before (T+1)).prod :=
      (Nat.dvd_gcd he (pow_dvd_pow_of_dvd hqM 2)).trans checked
    rw [hm, pow_two] at bad
    exact (Nat.squarefree_iff_prime_squarefree.mp (squarefree_primorial T)) q hq bad
  · have hmem : q ∈ (Finset.range k).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq⟩
    have hpref : q ∣ (before k).prod := by
      rw [before_prod]
      exact Finset.dvd_prod_of_mem (fun x : ℕ => x) hmem
    exact hq.not_dvd_one ((Nat.dvd_add_left hpref).mp hqe)



/-- Above c, a natural number at most c² is prime exactly when it is coprime to c!. -/
private theorem coprime_test {c x : ℕ} (hc : 1 ≤ c) (hx : c < x) (hsq : x ≤ c^2) :
    x.Prime ↔ x.gcd c.factorial = 1 := by
  constructor
  · exact fun hp => hp.coprime_factorial_of_lt hx
  · intro h
    by_contra hnp
    have hfac := (Nat.coprime_factorial_iff (by omega : x ≠ 1)).mp h
    have hsmall := Nat.minFac_sq_le_self (by omega : 0 < x) hnp
    nlinarith [Nat.pow_le_pow_left (show c+1 ≤ x.minFac by omega) 2]

private def candidates (c m k : ℕ) : List ℕ :=
  (List.range k).filter fun x => if x ≤ c then decide x.Prime else decide (x.gcd m = 1)

private theorem candidates_eq (c T : ℕ) (hc : 1 ≤ c) (hT : T ≤ c^2) :
    before (T+1) = candidates c c.factorial (T+1) := by
  apply List.filter_congr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hxc : x ≤ c
  · simp [hxc]
  · simp only [if_neg hxc]
    exact Bool.decide_congr (coprime_test hc (by omega : c < x) (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in

/-- Each gcd tests a prime prefix simultaneously against all squared primes in the bound. -/
theorem uniform_100000 (n q : ℕ) (hq : q.Prime) (h : q ≤ 100000) : ¬ q^2 ∣ EuclidNumbers.Euclid n := by
  apply bound_sound 100000 _ n q hq h
  rw [candidates_eq 317 100000 (by decide) (by decide)]
  decide +kernel
end EuclidPrefix

theorem OMA.solution : OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R2.H1 :=
  EuclidPrefix.uniform_100000
