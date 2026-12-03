import OMAStatements.S_oeis_a401609
import Mathlib

/-!
# Prime divisors across consecutive rows of OEIS A401609

For the product P of the first n primes, the signed candidate at d is P/d-d.
The greatest common divisor for a fixed denominator in rows with primorials P
and cP is the gcd of the first candidate and c-1. Consecutive candidates are
coprime. At possibly different denominators, a common prime must see c as a
quadratic residue. Every newly appended odd prime produces an eligible
denominator, either 1 or a prime, with a factor missing from every candidate
in the entire preceding row. If the appended prime is 3 modulo 4, d=1 works.

For a new prime p equal to 1 modulo 4, choose a prime quadratic nonresidue
d<p. The new difference is congruent to -d modulo p and is odd. Quadratic
reciprocity makes its Jacobi symbol with numerator p negative, so one of its
prime factors sees p as a nonresidue. This is the desired factor.

Alain Rocchelli, OEIS A401609: https://oeis.org/A401609
Prior same-row results and exception certificates by @masmt555, and finite
positive certificates by @loredan1994, are recorded in the project notes.
These cross-row results are about prime divisors. The prime-candidate
conjecture remains open. Credit: @i-qedaudit.
-/

namespace PrimorialRows
open Finset OMA.S_oeis_a401609

/-- The signed difference lets both complementary divisors be treated at once. -/
noncomputable def delta (n d : ℕ) : ℤ := ((P n / d : ℕ) : ℤ) - (d : ℤ)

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

/-- Integer divisibility transfers exactly between rows. -/
theorem transfer {d e c t : ℤ} (hcop : IsCoprime d e) (ht : t ∣ e-d) :
    t ∣ c*e-d ↔ t ∣ c-1 := by
  have hdiff : IsCoprime (e-d) e := by
    simpa using (IsCoprime.mul_sub_left_left_iff (x := d) (y := e) (z := 1)).mpr hcop
  have hc : IsCoprime t e := by
    obtain ⟨u,hu⟩ := ht
    rw [hu] at hdiff
    exact hdiff.of_mul_left_left
  rw [show c*e-d = (c-1)*e+(e-d) by ring, dvd_add_left ht]
  exact ⟨hc.dvd_of_dvd_mul_right, fun h ↦ dvd_mul_of_dvd_left h e⟩

/-- If d is an old divisor and the intervening product is c, the common modulus
divides the new value exactly when it divides c-1. -/
theorem interrow_iff {n m c d : ℕ} {t : ℤ} (hd : d ∣ P n)
    (hm : P m = c*P n) (ht : t ∣ delta n d) :
    t ∣ delta m d ↔ t ∣ (c : ℤ)-1 := by
  have h := transfer ((complementary_coprime hd).symm.isCoprime) (c := (c : ℤ)) ht
  simpa only [delta, hm, Nat.mul_div_assoc _ hd, Nat.cast_mul] using h

/-- A prime dividing a signed candidate exceeds the last prime in its row. -/
theorem past_row {n d r : ℕ} (hn : 0<n) (hd : d ∣ P n) (hr : r.Prime)
    (hz : (r : ℤ) ∣ delta n d) : prime n < r := by
  by_contra! hle
  have hp := prime_in_product hr hn hle
  rw [←Nat.div_mul_cancel hd] at hp
  have factors : r ∣ P n/d ∧ r ∣ d := by
    rcases hr.dvd_mul.mp hp with he|hf
    · refine ⟨he,Int.natCast_dvd_natCast.mp ?_⟩
      simpa [delta] using dvd_sub (Int.natCast_dvd_natCast.mpr he) hz
    · refine ⟨Int.natCast_dvd_natCast.mp ?_,hf⟩
      simpa [delta] using dvd_add hz (Int.natCast_dvd_natCast.mpr hf)
  apply hr.not_dvd_one
  simpa only [(complementary_coprime hd).gcd_eq_one] using (Nat.dvd_gcd factors.1 factors.2)

theorem interrow_gcd {n m c d : ℕ} (hd : d ∣ P n) (hm : P m = c*P n) :
    (delta n d).gcd (delta m d) = (delta n d).gcd ((c : ℤ)-1) := by
  apply Nat.dvd_antisymm <;> apply Int.natCast_dvd_natCast.mp
  · apply Int.dvd_coe_gcd (Int.gcd_dvd_left _ _)
    exact (interrow_iff hd hm (Int.gcd_dvd_left _ _)).mp (Int.gcd_dvd_right _ _)
  · apply Int.dvd_coe_gcd (Int.gcd_dvd_left _ _)
    exact (interrow_iff hd hm (Int.gcd_dvd_left _ _)).mpr (Int.gcd_dvd_right _ _)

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

/-- Even divisors and complementary divisors are allowed in this assertion. -/
theorem adjacent_coprime {n d : ℕ} (hn : 0<n) (hd : d ∣ P n) :
    IsCoprime (delta n d) (delta (n+1) d) := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro r hr old new
  have above := past_row hn hd hr (Int.natCast_dvd.mpr old)
  have step : P (n+1) = prime (n+1)*P n := by simp [P, prime, prod_range_succ, mul_comm]
  have h := (interrow_iff hd step (Int.natCast_dvd.mpr old)).mp (Int.natCast_dvd.mpr new)
  have p : (prime (n+1)).Prime := Nat.prime_nth_prime _
  have last := (Nat.prime_nth_prime (n-1)).two_le
  change 2 ≤ prime n at last
  have lt : prime n < prime (n+1) := (Nat.nth_strictMono Nat.infinite_setOfPred_prime)
    (show n-1 < (n+1)-1 by omega)
  have divides : r ∣ prime (n+1)-1 := Int.natCast_dvd_natCast.mp (by
    simpa only [Nat.cast_sub p.one_le, Nat.cast_one] using h)
  obtain ⟨w,hw⟩ := p.even_sub_one (by omega)
  have htwo : r ∣ 2*w := by rwa [two_mul,←hw]
  have bound := next_bound hn
  rcases hr.dvd_mul.mp htwo with h|h
  · have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  · have := Nat.le_of_dvd (by omega : 0<w) h
    omega

/-- Clearing the smaller divisor identifies a candidate with a square congruence. -/
theorem divisor_congruence {n d : ℕ} {t : ℤ} (hd : d ∣ P n) (ht : t ∣ delta n d) :
    t ∣ (P n : ℤ)-(d : ℤ)^2 := by
  have he : ((P n/d : ℕ) : ℤ) * (d : ℤ) = P n := by exact_mod_cast Nat.div_mul_cancel hd
  rw [show (P n : ℤ)-(d : ℤ)^2 = delta n d * (d : ℤ) by
    unfold delta
    linear_combination -he]
  exact dvd_mul_of_dvd_left ht _

/-- A common divisor at two denominators divides a binary quadratic form. -/
theorem cross_obstruction {n m c d e : ℕ} {t : ℤ} (hd : d ∣ P n) (he : e ∣ P m)
    (hm : P m = c*P n) (hold : t ∣ delta n d) (hnew : t ∣ delta m e) :
    t ∣ (e : ℤ)^2 - (c : ℤ)*(d : ℤ)^2 := by
  have mult : (P m : ℤ) = (c : ℤ)*P n := by exact_mod_cast hm
  have h := dvd_sub (dvd_mul_of_dvd_right (divisor_congruence hd hold) (c : ℤ))
    (divisor_congruence he hnew)
  rwa [show (e : ℤ)^2 - (c : ℤ)*(d : ℤ)^2 =
    (c : ℤ)*((P n : ℤ)-(d : ℤ)^2)-((P m : ℤ)-(e : ℤ)^2) by rw [mult]; ring]

/-- A prime common to two rows must see their intervening multiplier as a square. -/
theorem cross_square {n m c d e r : ℕ} (hd : d ∣ P n) (he : e ∣ P m)
    (hm : P m = c*P n) (hr : r.Prime) (hold : (r : ℤ) ∣ delta n d)
    (hnew : (r : ℤ) ∣ delta m e) : IsSquare (c : ZMod r) := by
  let : Fact r.Prime := ⟨hr⟩
  by_contra nonsq
  have nonint : ¬IsSquare ((c : ℤ) : ZMod r) := by simpa using nonsq
  have neg := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr nonint
  have both := jacobiSym.prime_dvd_of_eq_neg_one neg (cross_obstruction hd he hm hold hnew)
  have rd := Int.natCast_dvd_natCast.mp both.2
  have re : r ∣ P n/d := Int.natCast_dvd_natCast.mp (by
    simpa [delta] using dvd_add hold both.2)
  apply hr.not_dvd_one
  simpa only [(complementary_coprime hd).gcd_eq_one] using (Nat.dvd_gcd re rd)

theorem primorial_mod_four {n : ℕ} (hn : 0<n) : P n % 4 = 2 := by
  have even := prime_in_product Nat.prime_two hn (Nat.prime_nth_prime (n-1)).two_le
  have hfour : ¬ 4 ∣ P n := by
    intro hf
    have hu : IsUnit (2 : ℕ) := primorial_squarefree n 2 hf
    norm_num at hu
  omega

/-- For every row ending with p=3 mod 4, P-1 has a prime divisor absent
from *all* signed divisor differences in the preceding row. -/
theorem new_factor {n : ℕ} (hmod : prime (n+1) % 4 = 3) :
    ∃ r : ℕ, r.Prime ∧ prime (n+1) < r ∧ r ∣ P (n+1)-1 ∧ jacobiSym (prime (n+1) : ℤ) r = -1 ∧
      ∀ d : ℕ, d ∣ P n → ¬ (r : ℤ) ∣ delta n d := by
  let p := prime (n+1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have oddp : Odd p := hp.odd_of_ne_two (by change prime (n+1) ≠ 2; omega)
  have pos : 0 < P (n+1) := Finset.prod_pos fun i _ ↦ (Nat.prime_nth_prime i).pos
  have four : P (n+1) % 4 = 2 := primorial_mod_four (Nat.zero_lt_succ n)
  have one : (P (n+1)-1) % 4 = 1 := by omega
  have step : P (n+1) = p*P n := by simp [p, P, prime, prod_range_succ, mul_comm]
  have modp : (p : ℤ) ∣ (P (n+1) : ℤ) := Int.natCast_dvd_natCast.mpr (by
    rw [step]; exact dvd_mul_right _ _)
  have sign : jacobiSym (p : ℤ) (P (n+1)-1) = -1 := by
    rw [←jacobiSym.quadratic_reciprocity_one_mod_four one oddp]
    calc jacobiSym ((P (n+1)-1 : ℕ) : ℤ) p = jacobiSym (-1) p := by
           apply jacobiSym.mod_left'
           apply Int.modEq_iff_dvd.mpr
           rw [Nat.cast_sub pos,Nat.cast_one,show (-1:ℤ)-((P (n+1):ℤ)-1) = -(P (n+1):ℤ) by ring]
           exact dvd_neg.mpr modp
         _ = -1 := by rw [jacobiSym.at_neg_one oddp, ZMod.χ₄_nat_three_mod_four hmod]
  obtain ⟨r,hr,hd,hn⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one sign
  have hnew : (r : ℤ) ∣ delta (n+1) 1 := by
    simpa [delta,Nat.cast_sub pos] using Int.natCast_dvd_natCast.mpr hd
  refine ⟨r,hr,past_row (Nat.zero_lt_succ n) (one_dvd _) hr hnew,hd,hn,?_⟩
  intro d hdiv hprev
  have obs := cross_obstruction hdiv (one_dvd (P (n+1))) step hprev hnew
  let : Fact r.Prime := ⟨hr⟩
  have impossible := (jacobiSym.prime_dvd_of_eq_neg_one hn obs).1
  exact hr.not_dvd_one (Int.natCast_dvd_natCast.mp impossible)

/-- A nonsquare with least nonnegative representative below p has a prime
nonresidue factor below p. -/
theorem small_nonresidue {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ∃ d < p, d.Prime ∧ ¬IsSquare (d : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using hodd)
  have pos : a.val ≠ 0 := by
    intro hv
    apply ha
    rw [←ZMod.natCast_zmod_val a,hv]
    simp
  have aux (l : List ℕ) (hl : ∀ q ∈ l, IsSquare (q : ZMod p)) :
      IsSquare ((l.prod : ℕ) : ZMod p) := by
    induction l with
    | nil => simp
    | cons q l ih =>
      simpa using (hl q (by simp)).mul (ih (fun x hx ↦ hl x (by simp [hx])))
  by_contra! allsq
  apply ha
  rw [← ZMod.natCast_zmod_val a, ←Nat.prod_primeFactorsList pos]
  apply aux
  intro q hq
  exact allsq q ((Nat.le_of_dvd (Nat.pos_of_ne_zero pos)
    (Nat.dvd_of_mem_primeFactorsList hq)).trans_lt a.val_lt) (Nat.prime_of_mem_primeFactorsList hq)

theorem below_next_dvd {n q : ℕ} (hq : q.Prime) (hlt : q < prime (n+1)) : q ∣ P n := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have i : Nat.count Nat.Prime q < n := mono.lt_iff_lt.mp (by
    simpa only [Nat.nth_count hq,prime,Nat.add_sub_cancel] using hlt)
  simpa only [P,Nat.nth_count hq] using dvd_prod_of_mem (Nat.nth Nat.Prime) (mem_range.mpr i)

theorem odd_complementary_difference {e d : ℕ} (cop : e.Coprime d)
    (ev : Even (e*d)) (hle : d ≤ e) : Odd (e-d) := by
  have one := Nat.even_mul.mp ev
  have both : ¬(Even e ∧ Even d) := by
    rintro ⟨he,hd⟩
    have := Nat.dvd_gcd (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp hd)
    simp [cop.gcd_eq_one] at this
  simp only [Nat.even_iff,Nat.odd_iff] at *
  omega

/-- Appending any odd prime produces an eligible candidate with a prime
factor larger than that prime which is absent from the entire preceding row. -/
theorem every_row_new_factor {n : ℕ} (hn : 0<n) :
    ∃ d r : ℕ, d ∣ P n ∧ d < prime (n+1) ∧ (d=1 ∨ d.Prime) ∧
      r.Prime ∧ prime (n+1) < r ∧ (r : ℤ) ∣ delta (n+1) d ∧
      ∀ e, e ∣ P n → ¬ (r : ℤ) ∣ delta n e := by
  let p := prime (n+1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have pgt : 2 < p := by
    exact lt_of_le_of_lt (Nat.prime_nth_prime 0).two_le
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by simpa [p,prime] using hn : 0 < (n+1)-1))
  have oddp := hp.odd_of_ne_two (by omega)
  have pos (j : ℕ) : 0<P j := Finset.prod_pos fun i _ ↦ (Nat.prime_nth_prime i).pos
  by_cases three : p%4=3
  · obtain ⟨r,hr,large,hd,_,unique⟩ := new_factor (n:=n) three
    refine ⟨1,r,one_dvd _,by omega,Or.inl rfl,hr,large,?_,unique⟩
    simpa [delta,Nat.cast_sub (pos (n+1))] using Int.natCast_dvd_natCast.mpr hd
  have one : p%4=1 := by have := Nat.odd_iff.mp oddp; omega
  obtain ⟨d,small,primeD,ns⟩ := small_nonresidue hp (by omega)
  have old := below_next_dvd (n:=n) primeD small
  have step : P (n+1) = p*P n := by simp [p,P,prime,prod_range_succ,mul_comm]
  have new : d ∣ P (n+1) := step ▸ dvd_mul_of_dvd_right old p
  let e := P (n+1)/d
  have divstep : e = p*(P n/d) := by simp only [e,step,Nat.mul_div_assoc _ old]
  have positive := Nat.div_pos (Nat.le_of_dvd (pos n) old) primeD.pos
  have co : p ≤ e := by
    rw [divstep]
    simpa using Nat.mul_le_mul_left p positive
  have ed : d ≤ e := by omega
  have parity : Odd (e-d) := by
    apply odd_complementary_difference (complementary_coprime new) _ ed
    rw [Nat.div_mul_cancel new,Nat.even_iff]
    have h : P (n+1)%4=2 := primorial_mod_four (Nat.zero_lt_succ n)
    omega
  have pd : (p : ℤ) ∣ (e : ℤ) := Int.natCast_dvd_natCast.mpr (divstep ▸ dvd_mul_right _ _)
  let : Fact p.Prime := ⟨hp⟩
  have nonsymbol : jacobiSym (d : ℤ) p = -1 := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    (by simpa using ns)
  have sign : jacobiSym (p : ℤ) (e-d) = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four one parity]
    calc jacobiSym ((e-d : ℕ) : ℤ) p = jacobiSym (-(d : ℤ)) p := by
           apply jacobiSym.mod_left'
           apply Int.modEq_iff_dvd.mpr
           rw [Nat.cast_sub ed,show -(d:ℤ)-((e:ℤ)-d) = -(e:ℤ) by ring]
           exact dvd_neg.mpr pd
         _ = -1 := by rw [jacobiSym.neg _ oddp,ZMod.χ₄_nat_one_mod_four one,one_mul,nonsymbol]
  obtain ⟨r,hr,divides,negative⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one sign
  have hnew : (r : ℤ) ∣ delta (n+1) d := by
    change (r : ℤ) ∣ (e : ℤ) - (d : ℤ)
    simpa only [Nat.cast_sub ed] using Int.natCast_dvd_natCast.mpr divides
  refine ⟨d,r,old,small,Or.inr primeD,hr,past_row (Nat.zero_lt_succ n) new hr hnew,hnew,?_⟩
  intro x hx prev
  let : Fact r.Prime := ⟨hr⟩
  have square := cross_square hx new step hr prev hnew
  exact (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp negative) (by simpa using square)

end PrimorialRows
