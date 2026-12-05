import BandCounts

namespace TotientGap

private theorem four_le_odd_totient {s : ℕ} (hs : 5 ≤ s) (ho : Odd s) :
    4 ≤ s.totient := by
  have hmin : 3 ≤ s.minFac := by
    have h := (Nat.minFac_prime (by omega : s ≠ 1)).two_le
    have h' : s.minFac ≠ 2 := fun he => ho.not_two_dvd_nat ((Nat.minFac_eq_two_iff s).mp he)
    omega
  have := totient_lower_of_minFac (r := 3) (by decide) (by omega) hmin
  obtain ⟨k,hk⟩ := Nat.totient_even (by omega : 2 < s)
  omega

private theorem four_le_totient {s : ℕ} (hs : 7 ≤ s) : 4 ≤ s.totient := by
  rcases Nat.even_or_odd s with hsEven | hsOdd
  · obtain ⟨k,rfl⟩ := hsEven.two_dvd
    rcases Nat.even_or_odd k with he | ho
    · rw [Nat.totient_two_mul_of_even he]
      have hp := Nat.totient_pos.mpr (by omega : 0 < k)
      have hn : k.totient ≠ 1 := fun h => by
        rcases Nat.totient_eq_one_iff.mp h with he | he <;> omega
      omega
    · rw [Nat.totient_two_mul_of_odd ho]
      exact four_le_odd_totient (by obtain ⟨j,hj⟩ := ho; omega) ho
  · exact four_le_odd_totient (by omega) hsOdd

/-- A composite cofactor with least prime factor at least r has at least 2r units
when r is at least three. -/
private theorem composite_totient {r s : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s)
    (hcs : ¬s.Prime) (hrs : r ≤ s.minFac) : 2*r ≤ s.totient := by
  let t := s.minFac
  let b := s/t
  have ht : t.Prime := Nat.minFac_prime (by omega)
  have htb : t ≤ b := Nat.minFac_le_div (by omega) hcs
  have hsplit : t*b = s := Nat.mul_div_cancel' (Nat.minFac_dvd s)
  have ht₂ := ht.two_le
  let u := b.minFac
  have hu : u.Prime := Nat.minFac_prime (by omega : b ≠ 1)
  have hbdiv : b ∣ s := hsplit ▸ dvd_mul_left b t
  have htu : t ≤ u := Nat.minFac_le_of_dvd hu.two_le ((Nat.minFac_dvd b).trans hbdiv)
  have hdiv : t*u ∣ s := hsplit ▸ Nat.mul_dvd_mul_left t (Nat.minFac_dvd b)
  have hh : (t*u).totient ≤ s.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
    (Nat.totient_dvd_of_dvd hdiv)
  apply le_trans _ hh
  change r ≤ t at hrs
  rcases lt_or_eq_of_le htu with h | h
  · have hp := Nat.totient_super_multiplicative t u
    rw [Nat.totient_prime ht, Nat.totient_prime hu] at hp
    exact (Nat.mul_le_mul (by omega : 2 ≤ t-1) (by omega : r ≤ u-1)).trans hp
  · rw [← h, Nat.totient_mul_of_prime_of_dvd ht dvd_rfl, Nat.totient_prime ht]
    rw [Nat.mul_comm t]
    exact Nat.mul_le_mul (by omega) hrs

/-- Above half the refined cutoff every exceptional cofactor is the product of two
primes, both at most q. -/
theorem upper_exception_factors {q n : ℕ} (hq : q.Prime) (hq₇ : 7 ≤ q)
    (he : n ∈ exceptions q) (hhi : q*(q*(q-1)) < 2*n) :
    ∃ r s, r.Prime ∧ s.Prime ∧ r ≤ s ∧ s ≤ q ∧ n=q*(r*s) := by
  obtain ⟨m,hm,hcomp,hlo,_⟩ := refined_exception hq he
  subst n
  have hm₂ : 2 ≤ m := by omega
  have hhigh : q*(q-1) < 2*m := Nat.lt_of_mul_lt_mul_left
    (by simpa only [mul_left_comm 2 q m] using hhi)
  let r := m.minFac
  let s := m/r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrs : r ≤ s := Nat.minFac_le_div (by omega) hcomp
  have hprod : r*s=m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hr₂ := hr.two_le
  have hs₂ : 2 ≤ s := by omega
  have hsdiv : s ∣ m := hprod ▸ dvd_mul_left s r
  have hsw : weight s ≤ q*(q-1) :=
    cofactor_weight_bound hq hr.one_lt hs₂ (by simpa only [hprod] using he.1)
  have hprime : s.Prime := by
    by_contra hcs
    have hmin : r ≤ s.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
      ((Nat.minFac_dvd s).trans hsdiv)
    have hφ : 2*r ≤ s.totient := by
      by_cases hh : 3 ≤ r
      · exact composite_totient hh hs₂ hcs hmin
      · have h₂ : r=2 := by omega
        have hQ := Nat.mul_le_mul hq₇ (by omega : 6 ≤ q-1)
        have hs₇ : 7 ≤ s := by rw [h₂] at hprod; nlinarith
        simpa [h₂] using four_le_totient hs₇
    have hbound := Nat.mul_le_mul_left s hφ
    unfold weight at hsw
    nlinarith [congrArg (2*·) hprod]
  have hsq : s ≤ q := by
    by_contra! h
    rw [weight_prime hprime] at hsw
    have hh := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < q-1)
    have h' := Nat.mul_le_mul_left s (by omega : q-1 ≤ s-1)
    omega
  exact ⟨r,s,hr,hprime,hrs,hsq,by rw [hprod]⟩

private theorem triple_divisors {q r s d : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hd : d ∣ q*(r*s)) :
    d=1 ∨ d=q ∨ d=r ∨ d=s ∨ d=q*r ∨ d=q*s ∨ d=r*s ∨ d=q*(r*s) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨c,e,hc,he,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  rcases (Nat.dvd_prime hq).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hr).mp hc with rfl | rfl <;>
    rcases (Nat.dvd_prime hs).mp he with rfl | rfl <;> simp

private theorem large_pair_totient {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq₇ : 7 ≤ q) (hh : q ≤ 2*r) : 2*q ≤ (r-1)^2 := by
  by_cases h : 6 ≤ r
  · calc
      _ ≤ 5*(r-1) := by omega
      _ ≤ _ := by simpa only [sq] using Nat.mul_le_mul_right (r-1) (by omega : 5 ≤ r-1)
  · have hq₁₀ : q ≤ 10 := by omega
    have hr₄ : 4 ≤ r := by omega
    interval_cases q <;> interval_cases r <;> norm_num at *

/-- In the upper half every such product really gives an exception, including repeated primes. -/
theorem upper_product {q r s : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hq₇ : 7 ≤ q) (hrs : r ≤ s) (hsq : s ≤ q) (hhi : q*(q-1) < 2*(r*s)) :
    q*(r*s) ∈ exceptions q := by
  have hrq := hrs.trans hsq
  have hh : q ≤ 2*r := by
    by_contra! h
    have hu := Nat.mul_le_mul (by omega : 2*r ≤ q-1) hsq
    nlinarith
  have hpair := large_pair_totient hq hr hq₇ hh
  have hqpos := hq.pos
  have hrspos := hr.pos
  have hspos := hs.pos
  have hn : 2 ≤ q*(r*s) := by nlinarith [Nat.mul_pos hrspos hspos]
  have hnear : q*(q-1) ≤ q*(r*s) := by
    apply Nat.mul_le_mul_left
    nlinarith [Nat.mul_le_mul_right (q-1) (by omega : 2 ≤ q)]
  have hwprime (p : ℕ) (hp : p.Prime) (hpq : p ≤ q) : weight p ≤ q*(q-1) := by
    rw [weight_prime hp]; exact Nat.mul_le_mul hpq (by omega)
  have far (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hra : r ≤ a) (hrb : r ≤ b)
      (hcq : c ≤ q) : 2*(c*(a*b)) ≤ weight (a*b) := by
    have hp := Nat.totient_super_multiplicative a b
    rw [Nat.totient_prime ha, Nat.totient_prime hb] at hp
    have hb' : (r-1)^2 ≤ (a-1)*(b-1) := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hφ := (Nat.mul_le_mul_left 2 hcq).trans (hpair.trans (hb'.trans hp))
    calc
      _ = (a*b)*(2*c) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hφ
  have hqr : 2*(q*(r*s)) ≤ weight (q*r) := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using far q r s hq hr hrq le_rfl hsq
  have hqs : 2*(q*(r*s)) ≤ weight (q*s) := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using far q s r hq hs hrq hrs hrq
  have hRs := far r s q hr hs le_rfl hrs le_rfl
  have hall : 2*(q*(r*s)) ≤ weight (q*(r*s)) :=
    hRs.trans (weight_mono_dvd (dvd_mul_left ..) (by omega))
  have hg := gap_le hq.one_lt (dvd_mul_right q (r*s)) (by omega)
  rw [weight_prime hq, Nat.dist_eq_sub_of_le_right hnear] at hg
  have hge : q*(r*s)-q*(q-1) ≤ gap (q*(r*s)) := le_gap hn (by
    intro d hd hdvd
    have hcases := triple_divisors hq hr hs hdvd
    have hwq := weight_prime hq
    have hwr := hwprime r hr hrq
    have hws := hwprime s hs hsq
    unfold Nat.dist
    rcases hcases with h | h | h | h | h | h | h | h <;> subst d <;> omega)
  refine ⟨⟨hn,by omega⟩,?_⟩
  rintro ⟨p,hp,he⟩
  have hprod := Nat.eq_of_mul_eq_mul_left hqpos he
  have hdiv : r ∣ p := hprod ▸ dvd_mul_right r s
  have hsame := ((Nat.dvd_prime hp).mp hdiv).resolve_left hr.ne_one
  have := hs.two_le
  nlinarith [Nat.mul_le_mul_left r this]

theorem upper_exception_iff {q n : ℕ} (hq : q.Prime) (hq₇ : 7 ≤ q)
    (hhi : q*(q*(q-1)) < 2*n) :
    n ∈ exceptions q ↔ ∃ r s, r.Prime ∧ s.Prime ∧ r ≤ s ∧ s ≤ q ∧ n=q*(r*s) := by
  constructor
  · exact fun he => upper_exception_factors hq hq₇ he hhi
  · rintro ⟨r,s,hr,hs,hrs,hsq,rfl⟩
    apply upper_product hq hr hs hq₇ hrs hsq
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    simpa only [mul_left_comm 2 q (r*s)] using hhi

end TotientGap
