import SquareProgressions

/-! An infinite family of counterexamples and an unbounded multiplicative error. -/
namespace SquareProgressions

def familyIndex (p : ℕ) : ℕ := (p ^ 4 + 1) / 2

private theorem family_arithmetic {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    2 * (p / 2) + 1 = p ∧ 2 * familyIndex p - 1 = p ^ 4 ∧
      6 * familyIndex p - 3 = 3 * p ^ 4 := by
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨v, hv⟩ := (show Odd (p ^ 4) from ho.pow)
  obtain ⟨u, hu⟩ := ho
  unfold familyIndex
  omega

private theorem tauSq_thirty (e : ℕ) : tauSq (30 ^ e) = (2 * e + 1) ^ 3 := by
  rw [show (30 : ℕ) = (2 * 3) * 5 by decide, mul_pow,
    tauSq_mul ((by decide : Nat.Coprime (2 * 3) 5).pow e e), mul_pow,
    tauSq_mul ((by decide : Nat.Coprime 2 3).pow e e),
    tauSq_prime_pow (by decide : Nat.Prime 2), tauSq_prime_pow (by decide : Nat.Prime 3),
    tauSq_prime_pow (by decide : Nat.Prime 5)]
  ring

private theorem tauSq_four {q : ℕ} (hq : q.Prime) (hc : Nat.Coprime 30 q) (e : ℕ) :
    tauSq ((30 * q) ^ e) = (2 * e + 1) ^ 4 := by
  rw [mul_pow, tauSq_mul (hc.pow e e), tauSq_thirty, tauSq_prime_pow hq]
  ring

private theorem four_primes {s : Finset ℕ} (hs : s.card = 4)
    (hp : ∀ q ∈ s, q.Prime ∧ q ≠ 7) : 330 ≤ ∏ q ∈ s, q := by
  let f := s.orderEmbOfFin hs
  have H (i : Fin 4) : (f i).Prime ∧ f i ≠ 7 := hp _ (s.orderEmbOfFin_mem hs i)
  have h01 : f 0 < f 1 := f.strictMono (by decide)
  have h12 : f 1 < f 2 := f.strictMono (by decide)
  have h23 : f 2 < f 3 := f.strictMono (by decide)
  have h0 : 2 ≤ f 0 := (H 0).1.two_le
  have h1 : 3 ≤ f 1 := by omega
  have small : ∀ t : Fin 11, (t : ℕ).Prime → (t : ℕ) ≠ 7 →
      (t : ℕ) = 2 ∨ (t : ℕ) = 3 ∨ (t : ℕ) = 5 := by decide +kernel
  have h2 : 5 ≤ f 2 := by
    by_contra! h
    have := small ⟨f 2, by omega⟩ (H 2).1 (H 2).2
    change f 2 = 2 ∨ f 2 = 3 ∨ f 2 = 5 at this
    omega
  have h3 : 11 ≤ f 3 := by
    by_contra! h
    have := small ⟨f 3, h⟩ (H 3).1 (H 3).2
    change f 3 = 2 ∨ f 3 = 3 ∨ f 3 = 5 at this
    omega
  have hprod : (∏ i : Fin 4, f i) = ∏ q ∈ s, q :=
    ((s.orderIsoOfFin hs).toEquiv.prod_comp (fun q : s => (q : ℕ))).trans
      (s.prod_coe_sort id)
  rw [← hprod, Fin.prod_univ_four]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3

private theorem scale_lower {p e m : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (he : 2 * e + 1 = p)
    (hm : 0 < m) (hc : m.Coprime 1547) (hτ : tauSq m = p ^ 4) : 330 ^ e ≤ m := by
  rw [tauSq_product hm.ne'] at hτ
  by_cases big : ∃ q ∈ m.primeFactors, p ^ 2 ≤ 2 * m.factorization q + 1
  · obtain ⟨q, hq, hv⟩ := big
    have hqe := (Nat.prime_of_mem_primeFactors hq).two_le
    have hve : (p + 1) * e ≤ m.factorization q := by
      rw [← he] at hv ⊢
      nlinarith
    have hbase : 330 ≤ 2 ^ (p + 1) :=
      le_trans (by decide : 330 ≤ 2 ^ 9)
        (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      330 ^ e ≤ (2 ^ (p + 1)) ^ e := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((p + 1) * e) := (pow_mul ..).symm
      _ ≤ q ^ ((p + 1) * e) := Nat.pow_le_pow_left hqe _
      _ ≤ q ^ m.factorization q := Nat.pow_le_pow_right (by omega) hve
      _ ≤ m := Nat.ordProj_le q hm.ne'
  · have hsingle (q : ℕ) (hq : q ∈ m.primeFactors) : 2 * m.factorization q + 1 = p := by
      have hd : 2 * m.factorization q + 1 ∣ p ^ 4 := hτ ▸
        Finset.dvd_prod_of_mem (fun r => 2 * m.factorization r + 1) hq
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hd
      have hj0 : j ≠ 0 := by
        rintro rfl
        have hv := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm.ne'
          (Nat.dvd_of_mem_primeFactors hq)
        simp at hj
        omega
      have hj2 : j < 2 := by
        by_contra! h
        exact big ⟨q, hq, hj ▸ Nat.pow_le_pow_right hp.pos h⟩
      simpa [show j = 1 by omega] using hj
    have hcard : m.primeFactors.card = 4 := by
      apply Nat.pow_right_injective hp.two_le
      calc
        p ^ m.primeFactors.card = ∏ _q ∈ m.primeFactors, p := (Finset.prod_const _).symm
        _ = ∏ q ∈ m.primeFactors, (2 * m.factorization q + 1) :=
          Finset.prod_congr rfl fun q hq => (hsingle q hq).symm
        _ = p ^ 4 := hτ
    have h330 : 330 ≤ ∏ q ∈ m.primeFactors, q := by
      apply four_primes hcard
      intro q hq
      refine ⟨Nat.prime_of_mem_primeFactors hq, ?_⟩
      rintro rfl
      have h := Nat.eq_one_of_dvd_coprimes hc (Nat.dvd_of_mem_primeFactors hq)
        (by decide : 7 ∣ 1547)
      omega
    calc
      330 ^ e ≤ (∏ q ∈ m.primeFactors, q) ^ e := Nat.pow_le_pow_left h330 _
      _ = ∏ q ∈ m.primeFactors, q ^ e := (Finset.prod_pow ..).symm
      _ = ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
        apply Finset.prod_congr rfl
        intro q hq
        have := hsingle q hq
        rw [show m.factorization q = e by omega]
      _ = m := (Nat.prod_primeFactors_pow_factorization hm.ne').symm

theorem leastScale_family {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    leastScale (familyIndex p) = 330 ^ (p / 2) := by
  obtain ⟨he, hd, _⟩ := family_arithmetic hp hp11
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by positivity, (by decide : Nat.Coprime 330 1547).pow_left _, ?_⟩
    rw [hd, show (330 : ℕ) = 30 * 11 by decide,
      tauSq_four (by decide : Nat.Prime 11) (by decide), he]
  · rintro m ⟨hm, hc, hτ⟩
    exact scale_lower hp hp11 he hm hc (hτ.trans hd)

private theorem alternative_tau {q e : ℕ} (hq : q.Prime) (hc : q.Coprime 210) :
    tauSq (q * 210 ^ e) = 3 * (2 * e + 1) ^ 4 := by
  rw [tauSq_mul (hc.pow_right e), tauSq_prime hq,
    show (210 : ℕ) = 30 * 7 by decide, tauSq_four (by decide : Nat.Prime 7) (by decide)]

theorem progression_family {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    Progression (familyIndex p) (23 * 210 ^ (p / 2)) (37 * 210 ^ (p / 2))
      (47 * 210 ^ (p / 2)) := by
  obtain ⟨he, _, hd⟩ := family_arithmetic hp hp11
  refine ⟨by positivity, ?_, ?_, by ring, ?_, ?_, ?_⟩
  · exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  · exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  all_goals rw [alternative_tau (by decide) (by decide), he, hd]

theorem term_family_bound {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    term (familyIndex p) ≤ (37 * 210 ^ (p / 2)) ^ 2 :=
  term_le (progression_family hp hp11)

private theorem power_growth (e : ℕ) : (7 + 4 * e) * 7 ^ e ≤ 7 * 11 ^ e := by
  induction e with
  | zero => decide
  | succ e ih =>
    calc
      (7 + 4 * (e + 1)) * 7 ^ (e + 1) = ((7 + 4 * e) * 7 + 28) * 7 ^ e := by ring
      _ ≤ ((7 + 4 * e) * 11) * 7 ^ e := Nat.mul_le_mul_right _ (by omega)
      _ = 11 * ((7 + 4 * e) * 7 ^ e) := by ring
      _ ≤ 11 * (7 * 11 ^ e) := Nat.mul_le_mul_left _ ih
      _ = 7 * 11 ^ (e + 1) := by ring

private theorem relative_bound (K e : ℕ) (he : 37 * K * 7 < 13 * (7 + 4 * e)) :
    K * (37 * 210 ^ e) < 13 * 330 ^ e := by
  have h : 37 * K * 7 ^ e < 13 * 11 ^ e := Nat.lt_of_mul_lt_mul_left (a := 7) <| calc
    7 * (37 * K * 7 ^ e) = (37 * K * 7) * 7 ^ e := by ring
    _ < (13 * (7 + 4 * e)) * 7 ^ e := Nat.mul_lt_mul_of_pos_right he (by positivity)
    _ = 13 * ((7 + 4 * e) * 7 ^ e) := by ring
    _ ≤ 13 * (7 * 11 ^ e) := Nat.mul_le_mul_left _ (power_growth e)
    _ = 7 * (13 * 11 ^ e) := by ring
  calc
    K * (37 * 210 ^ e) = (37 * K * 7 ^ e) * 30 ^ e := by
      rw [show (210 : ℕ) = 7 * 30 by decide, mul_pow]; ring
    _ < (13 * 11 ^ e) * 30 ^ e := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = 13 * 330 ^ e := by rw [show (330 : ℕ) = 11 * 30 by decide, mul_pow]; ring

theorem strict_family {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    term (familyIndex p) < 169 * leastScale (familyIndex p) ^ 2 := by
  have h := relative_bound 1 (p / 2) (by omega)
  rw [one_mul] at h
  calc
    _ ≤ (37 * 210 ^ (p / 2)) ^ 2 := term_family_bound hp hp11
    _ < (13 * 330 ^ (p / 2)) ^ 2 := Nat.pow_left_strictMono (by decide : 2 ≠ 0) h
    _ = _ := by rw [leastScale_family hp hp11]; ring

theorem unbounded_relative_error (K B : ℕ) :
    ∃ n > B, K * term n < 169 * leastScale n ^ 2 := by
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (100 * (K + B + 1))
  have hp11 : 11 ≤ p := by omega
  obtain ⟨_, hd, _⟩ := family_arithmetic hp hp11
  have hp4 : p ≤ p ^ 4 := calc
    p = p ^ 1 := (pow_one _).symm
    _ ≤ p ^ 4 := Nat.pow_le_pow_right hp.pos (by decide)
  refine ⟨familyIndex p, by omega, ?_⟩
  have h := relative_bound (K + 1) (p / 2) (by omega)
  calc
    K * term (familyIndex p) ≤ K * (37 * 210 ^ (p / 2)) ^ 2 :=
      Nat.mul_le_mul_left _ (term_family_bound hp hp11)
    _ ≤ (K + 1) ^ 2 * (37 * 210 ^ (p / 2)) ^ 2 :=
      Nat.mul_le_mul_right _ (by nlinarith)
    _ = ((K + 1) * (37 * 210 ^ (p / 2))) ^ 2 := (mul_pow ..).symm
    _ < (13 * 330 ^ (p / 2)) ^ 2 := Nat.pow_left_strictMono (by decide : 2 ≠ 0) h
    _ = _ := by rw [leastScale_family hp hp11]; ring

end SquareProgressions
