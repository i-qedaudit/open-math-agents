import OMAStatements.S_oeis_a401609
import Mathlib

/-!
# A primorial threshold for the largest prime divisor

Alain Rocchelli's question asks when a divisor d below the last prime gives a
prime difference P/d-d. From the fifth row, every eligible difference exceeds
the preceding primorial. Conversely, every proper divisor of a difference is
at most the preceding primorial. Thus a prime candidate exists precisely when
the explicit product of P-d² over the eligible denominators has a prime factor
above this threshold. This removes the primality test on each individual
quotient. The two steps concern the exceptional smooth product and prime
factors beyond the threshold in all remaining rows.

Source https://oeis.org/A401609
The computations of @masmt555 establish the two zero counts independently.
The earlier positive certificates through 40 are due to @loredan1994.
A companion proof of cross-row gcd, quadratic residue and new-factor results:
https://github.com/i-qedaudit/open-math-agents/blob/2a4c1d0fd6a75f9e41ed66662d9c973dc962028d/research/PrimorialDifferenceRows.lean
Credit: @i-qedaudit
-/

namespace OMA.R_oeis_a401609_R1

open Finset OMA.S_oeis_a401609

theorem primorial_squarefree (n : ℕ) : Squarefree (P n) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_nth_prime i)
      (Nat.prime_nth_prime j)).mpr ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.ne hij))
  · intro i _
    exact (Nat.prime_nth_prime i).prime.squarefree

theorem complementary_coprime {n d : ℕ} (hd : d ∣ P n) : (P n/d).Coprime d := by
  apply Nat.coprime_of_squarefree_mul
  rw [Nat.div_mul_cancel hd]
  exact primorial_squarefree n

theorem prime_in_product {n r : ℕ} (hr : r.Prime) (hn : 0 < n) (hle : r ≤ prime n) :
    r ∣ P n := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hi : Nat.count Nat.Prime r ≤ n-1 := mono.le_iff_le.mp (by
    rw [Nat.nth_count hr]
    exact hle)
  have mem : Nat.count Nat.Prime r ∈ range n := mem_range.mpr (by omega)
  simpa only [P, Nat.nth_count hr] using dvd_prod_of_mem (Nat.nth Nat.Prime) mem

theorem past_row {n d r : ℕ} (hn : 0<n) (hd : d ∣ P n) (hr : r.Prime)
    (hz : (r : ℤ) ∣ (((P n/d : ℕ) : ℤ) - d)) : prime n < r := by
  by_contra! hle
  have hp := prime_in_product hr hn hle
  rw [←Nat.div_mul_cancel hd] at hp
  have factors : r ∣ P n/d ∧ r ∣ d := by
    rcases hr.dvd_mul.mp hp with he|hf
    · refine ⟨he,Int.natCast_dvd_natCast.mp ?_⟩
      simpa using dvd_sub (Int.natCast_dvd_natCast.mpr he) hz
    · refine ⟨Int.natCast_dvd_natCast.mp ?_,hf⟩
      simpa using dvd_add hz (Int.natCast_dvd_natCast.mpr hf)
  apply hr.not_dvd_one
  simpa only [(complementary_coprime hd).gcd_eq_one] using (Nat.dvd_gcd factors.1 factors.2)

theorem next_bound {n : ℕ} (hn : 0 < n) : prime (n+1) ≤ 2*prime n := by
  obtain ⟨s,hs,above,hle⟩ := Nat.exists_prime_lt_and_le_two_mul (prime n)
    (Nat.prime_nth_prime (n-1)).ne_zero
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hi : n-1 < Nat.count Nat.Prime s := mono.lt_iff_lt.mp (by
    rw [Nat.nth_count hs]
    exact above)
  calc prime (n+1) = Nat.nth Nat.Prime n := by simp [prime]
       _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime s) := mono.monotone (by omega)
       _ = s := Nat.nth_count hs
       _ ≤ 2*prime n := hle

theorem factor_step (n : ℕ) : P (n+1) = prime (n+1)*P n := by
  simp [P,prime,prod_range_succ,mul_comm]

/-- From the fourth row on, the preceding primorial bounds the square of the next prime. -/
theorem primorial_growth {n : ℕ} (hn : 4 ≤ n) : (2 * prime n)^2 ≤ P n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [P,prime,prod_range_succ,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five,Nat.nth_prime_three_eq_seven]
  | succ n hn ih =>
    have next := next_bound (show 0<n by omega)
    have last : 2 ≤ prime n := (Nat.prime_nth_prime (n-1)).two_le
    have h : 4*prime (n+1) ≤ P n := by nlinarith [Nat.mul_le_mul_left (prime n) last]
    rw [factor_step,show (2*prime (n+1))^2 = prime (n+1) * (4*prime (n+1)) by ring]
    exact Nat.mul_le_mul_left _ h

theorem square_next {n : ℕ} (hn : 4 ≤ n) : (prime (n+1))^2 ≤ P n := by
  exact (Nat.pow_le_pow_left (next_bound (n:=n) (by omega)) 2).trans (primorial_growth hn)

theorem above_previous {n d : ℕ} (hn : 4≤n) (hd : d ∣ P (n+1)) (small : d < prime (n+1)) :
    P n < P (n+1)/d-d := by
  let p := prime (n+1)
  have sq : d^2 < P n := (Nat.pow_lt_pow_left small (by decide : 2≠0)).trans_le (square_next hn)
  have sign : (P n + d)*d < (P (n+1)/d)*d := calc
    (P n+d)*d = d*P n + d^2 := by ring
    _ < d*P n + P n := Nat.add_lt_add_left sq _
    _ = (d+1)*P n := by ring
    _ ≤ p*P n := Nat.mul_le_mul_right _ small
    _ = (P (n+1)/d)*d := by rw [Nat.div_mul_cancel hd,factor_step]
  have h := Nat.lt_of_mul_lt_mul_right sign
  omega

theorem winner_iff (n : ℕ) : 0 < a n ↔
    ∃ d < prime n, d ∣ P n ∧ ∃ q : ℕ, q.Prime ∧ (q : ℤ) = ((P n/d : ℕ) : ℤ)-d := by
  have finite : {q : ℕ | q.Prime ∧ ∃ d, d ∣ P n ∧ d < prime n ∧
      (q : ℤ) = ((P n/d : ℕ):ℤ)-d}.Finite := by
    apply (Set.finite_le_nat (P n)).subset
    rintro q ⟨_,d,_,_,eq⟩
    have := Nat.div_le_self (P n) d
    change q ≤ P n
    omega
  rw [a, Set.ncard_pos finite]
  constructor
  · rintro ⟨q,hq,d,hd,small,eq⟩
    exact ⟨d,small,hd,q,hq,eq⟩
  · rintro ⟨d,small,hd,q,hq,eq⟩
    exact ⟨q,hq,d,hd,small,eq⟩

/-- A prime divisor larger than the previous primorial exhausts the candidate. -/
theorem large_divisor_is_value {n d r : ℕ} (hn : 4≤n) (hd : d ∣ P (n+1))
    (small : d<prime (n+1)) (large : P n < r)
    (divides : r ∣ P (n+1)/d-d) : P (n+1)/d-d = r := by
  let X := P (n+1)/d-d
  have pos : 0 < X := lt_of_le_of_lt (Nat.zero_le _) (above_previous hn hd small)
  have cand := above_previous hn hd small
  have ed : d ≤ P (n+1)/d := by omega
  have dpos : 0<d := Nat.pos_of_dvd_of_pos hd (Finset.prod_pos fun i _ ↦ (Nat.prime_nth_prime i).pos)
  have limit : X < prime (n+1)*P n := by
    rw [←factor_step]
    have h := Nat.div_le_self (P (n+1)) d
    dsimp [X]
    omega
  obtain ⟨j,eq⟩ := divides
  change X = r*j at eq
  by_cases hj : j = 1
  · simpa [hj] using eq
  have jpos : 0<j := by
    by_contra! h
    have z : j=0 := by omega
    rw [z,Nat.mul_zero] at eq
    exact pos.ne' eq
  let s := j.minFac
  have hs : s.Prime := Nat.minFac_prime hj
  have sj : s ∣ j := Nat.minFac_dvd _
  have sx : s ∣ X := eq ▸ dvd_mul_of_dvd_right sj _
  have sx' : (s : ℤ) ∣ (((P (n+1)/d : ℕ) : ℤ)-d) := by
    simpa only [X,Nat.cast_sub ed] using Int.natCast_dvd_natCast.mpr sx
  have greater : prime (n+1) < s := past_row (n:=n+1) (by omega) hd hs sx'
  have sle := Nat.le_of_dvd jpos sj
  have hbound := Nat.mul_le_mul (show prime (n+1) ≤ j by omega) large.le
  rw [mul_comm j r,←eq] at hbound
  omega

/-- An eligible denominator gives the factor P-d² in the row product. -/
theorem mirror {x d : ℕ} (hd : d ∣ x) : x-d^2 = (x/d-d)*d := by
  rw [Nat.sub_mul,Nat.div_mul_cancel hd,pow_two]

/-- Above row four the exact count is positive precisely when this explicit
polynomial product has a prime factor exceeding the previous primorial. -/
theorem row_factor_iff {n : ℕ} (hn : 4 ≤ n) : 0 < a (n+1) ↔
    ∃ r : ℕ, r.Prime ∧ P n < r ∧
      r ∣ ∏ d ∈ (range (prime (n+1))).filter (fun d ↦ d ∣ P (n+1)), (P (n+1)-d^2) := by
  rw [winner_iff]
  constructor
  · rintro ⟨d,small,hd,r,hr,eq⟩
    have gt := above_previous hn hd small
    have hle : d ≤ P (n+1)/d := by omega
    have rid : r = P (n+1)/d-d := Int.ofNat_inj.mp (by simpa only [Nat.cast_sub hle] using eq)
    refine ⟨r,hr,by omega,hr.prime.dvd_finsetProd_iff _ |>.mpr ?_⟩
    refine ⟨d,mem_filter.mpr ⟨mem_range.mpr small,hd⟩,?_⟩
    rw [mirror hd,←rid]
    exact dvd_mul_right _ _
  · rintro ⟨r,hr,large,hdvd⟩
    obtain ⟨d,mem,divides⟩ := (hr.prime.dvd_finsetProd_iff _).mp hdvd
    obtain ⟨bound,hd⟩ := mem_filter.mp mem
    have small := mem_range.mp bound
    have gt := above_previous hn hd small
    have hle : d ≤ P (n+1)/d := by omega
    rw [mirror hd] at divides
    have rx : r ∣ P (n+1)/d-d := by
      rcases hr.dvd_mul.mp divides with h|h
      · exact h
      · have dpos := Nat.pos_of_dvd_of_pos hd (Finset.prod_pos fun i _ ↦ (Nat.prime_nth_prime i).pos)
        have rle := Nat.le_of_dvd dpos h
        have pq : 2 ≤ prime (n+1) := (Nat.prime_nth_prime _).two_le
        have sq := square_next hn
        nlinarith
    have eq := large_divisor_is_value hn hd small large rx
    refine ⟨d,small,hd,r,hr,?_⟩
    rw [←eq,Nat.cast_sub hle]

theorem one_empty : ¬0<a 1 := by
  rw [winner_iff]
  rintro ⟨d,small,divides,r,hr,eq⟩
  norm_num [P,prime,prod_range_succ,Nat.nth_prime_zero_eq_two] at small divides eq
  have hr2 := hr.two_le
  interval_cases d <;> norm_num at *
  omega

theorem initial_positive (n : ℕ) (lo : 2≤n) (hi : n≤4) : 0<a n := by
  apply (winner_iff n).mpr
  interval_cases n
  · refine ⟨1,?_,?_,5,by norm_num,?_⟩ <;>
      norm_num [P,prime,prod_range_succ,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three]
  · refine ⟨1,?_,?_,29,by norm_num,?_⟩ <;>
      norm_num [P,prime,prod_range_succ,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five]
  · refine ⟨2,?_,?_,103,by norm_num,?_⟩ <;>
      norm_num [P,prime,prod_range_succ,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five,Nat.nth_prime_three_eq_seven]

/-- The exceptional product is smooth up to the preceding primorial. -/
def H1 : Prop := ∀ r : ℕ, r.Prime →
  r ∣ ∏ d ∈ (range (prime 32)).filter (fun d ↦ d ∣ P 32), (P 32-d^2) → r ≤ P 31

/-- Every other product from the fifth row has a prime factor above the threshold. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n ≠ 31 → ∃ r : ℕ, r.Prime ∧ P n < r ∧
  r ∣ ∏ d ∈ (range (prime (n+1))).filter (fun d ↦ d ∣ P (n+1)), (P (n+1)-d^2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401609.main := by
  intro exceptional rest k hk
  by_cases small : k ≤ 4
  · by_cases one : k=1
    · subst k
      simp [one_empty]
    · exact ⟨fun _ ↦ ⟨one,by omega⟩,fun _ ↦ initial_positive k (by omega) small⟩
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have lower : 4 ≤ n := by omega
    rw [row_factor_iff lower]
    by_cases last : n=31
    · subst n
      constructor
      · rintro ⟨r,hr,large,hd⟩
        exact False.elim (large.not_ge (exceptional r hr hd))
      · omega
    · exact ⟨fun _ ↦ by omega,fun _ ↦ rest n lower last⟩

end OMA.R_oeis_a401609_R1
