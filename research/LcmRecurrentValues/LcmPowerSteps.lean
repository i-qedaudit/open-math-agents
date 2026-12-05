import LcmSteps

namespace LcmValues

private theorem below {K u p n e : ℕ} (hu : 0 < u) (hp : p.Prime) (hn : 0 < n)
    (hv : (term K u (n-1)).factorization p = e) (hlt : n < p^(e+1)) : ¬p ∣ quot K u n := by
  intro hd
  have hq := (hp.dvd_iff_one_le_factorization (quot_pos K u hn).ne').mp hd
  rw [valuation_quot K hu hn, hv] at hq
  have low := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega : e+1 ≤ n.factorization p)
  exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hn low)

private theorem until_power {K u p j e : ℕ} (hu : 0 < u) (hp : p.Prime) (onK : p ∣ K)
    (hj : 1 ≤ j) (hv : (term K u j).factorization p = e) {n : ℕ} (hj' : j ≤ n)
    (hlt : n < p^(e+1)) : (term K u n).factorization p = e := by
  induction n, hj' using Nat.le_induction with
  | base => exact hv
  | succ n hn ih =>
    have v := ih (by omega)
    have nd := below hu hp (n:=n+1) (by omega) (by simpa only [Nat.add_one_sub_one] using v) hlt
    have nd' : ¬p ∣ K + quot K u (n+1) := fun h => nd ((Nat.dvd_add_iff_right onK).mpr h)
    rw [valuation_step K hu (by omega), Nat.factorization_eq_zero_of_not_dvd nd', add_zero, v]

private theorem at_power {K u p e : ℕ} (hu : 0 < u) (hp : p.Prime)
    (hv : (term K u (p^(e+1)-1)).factorization p = e) :
    quot K u (p^(e+1)) = p ∧
      (term K u (p^(e+1))).factorization p = e + (K+p).factorization p := by
  let b := p^(e+1)
  have hb : 1 < b := one_lt_pow₀ hp.one_lt (by omega)
  have e1 : (quot K u b).factorization p = 1 := by
    rw [valuation_quot K hu (by omega),hv,hp.factorization_pow]
    simp
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (quot_dvd K u b)
  have hj1 : j = 1 := by rw [hj,hp.factorization_pow] at e1; simpa using e1
  have eq : quot K u b = p := by rw [hj,hj1,pow_one]
  refine ⟨eq,?_⟩
  have next := valuation_step K hu (n:=b-1) (by omega) p
  rw [Nat.sub_add_cancel (by omega),eq,hv] at next
  exact next

/-- Exponent of p immediately before its j-th forced input (the first has j = 0). -/
def preExponent (K u p j : ℕ) := u.factorization p + j*(K+p).factorization p

private theorem before_forced {K u p : ℕ} (hu : 0 < u) (hp : p.Prime) (onK : p ∣ K) (j : ℕ) :
    (term K u (p^(preExponent K u p j+1)-1)).factorization p = preExponent K u p j := by
  have h : 0 < (K+p).factorization p :=
    (hp.dvd_iff_one_le_factorization (by have := hp.pos; omega)).mp (dvd_add onK dvd_rfl)
  induction j with
  | zero =>
    simp only [preExponent,zero_mul,add_zero]
    have hb : 1 < p^(u.factorization p+1) := one_lt_pow₀ hp.one_lt (by omega)
    exact until_power hu hp onK (j:=1) (e:=u.factorization p) (by decide) rfl (by omega) (by omega)
  | succ j ih =>
    let e := preExponent K u p j
    have vs := (at_power hu hp ih).2
    have next : preExponent K u p (j+1) = e+(K+p).factorization p := by
      simp only [e,preExponent,Nat.add_mul,one_mul,Nat.add_assoc]
    have less : p^(e+1) < p^(preExponent K u p (j+1)+1) :=
      (pow_lt_pow_right₀ hp.one_lt) (by rw [next]; omega)
    rw [←next] at vs
    exact until_power hu hp onK (j:=p^(e+1)) (e:=preExponent K u p (j+1))
      (Nat.one_le_pow _ _ hp.pos) vs (by omega) (by omega)

theorem forced_input {K u p : ℕ} (hu : 0 < u) (hp : p.Prime) (onK : p ∣ K) (j : ℕ) :
    quot K u (p^(preExponent K u p j+1)) = p :=
  (at_power hu hp (before_forced hu hp onK j)).1

/-- The indices divisible by p in the quotient are an explicit subsequence of the powers of p. -/
theorem forced_iff {K u p n : ℕ} (hu : 0 < u) (hp : p.Prime) (onK : p ∣ K) (hn : 2 ≤ n) :
    p ∣ quot K u n ↔ ∃ j, n = p^(preExponent K u p j+1) := by
  constructor
  · intro hd
    let start := u.factorization p
    let h := (K+p).factorization p
    let m := Nat.log p n
    have pos : 0 < h := (hp.dvd_iff_one_le_factorization (by have := hp.pos; omega)).mp
      (dvd_add onK dvd_rfl)
    have lo : p^m ≤ n := Nat.pow_log_le_self _ (by omega)
    have hi : n < p^(m+1) := Nat.lt_pow_succ_log_self hp.one_lt _
    by_cases small : m < start+1
    · have short : n < p^(start+1) := hi.trans_le (pow_le_pow_right₀ hp.one_le (by omega))
      have prev := until_power hu hp onK (j:=1) (e:=start) (by decide) rfl (n:=n-1) (by omega) (by omega)
      exact (below hu hp (by omega) prev short hd).elim
    let j := (m-(start+1))/h
    have dj : h*j + (m-(start+1))%h = m-(start+1) := Nat.div_add_mod _ _
    have dr := Nat.mod_lt (m-(start+1)) pos
    let e := preExponent K u p j
    have ej : e = start+h*j := by dsimp [e,preExponent,start,h]; rw [Nat.mul_comm j]
    have left : e+1 ≤ m := by omega
    have right : m < e+h+1 := by omega
    have le : p^(e+1) ≤ n := (pow_le_pow_right₀ hp.one_le left).trans lo
    refine ⟨j,?_⟩
    by_contra ne
    have prevPow : p^(e+1) ≤ n-1 := by change n ≠ p^(e+1) at ne; omega
    have short : n < p^(e+h+1) := hi.trans_le (pow_le_pow_right₀ hp.one_le (by omega))
    have next := (at_power hu hp (before_forced hu hp onK j)).2
    have prev := until_power hu hp onK (Nat.one_le_pow _ _ hp.pos) next prevPow (by omega : n-1 < p^(e+h+1))
    exact below hu hp (by omega) prev short hd
  · rintro ⟨j,rfl⟩
    rw [forced_input hu hp onK]

end LcmValues
