import OMAReductions.R_oeis_a247791_R1

/-!
An odd square with prime double divisor sum would produce either a nontrivial repunit
power in an odd prime base or two equal prime repunits in distinct odd prime bases.
The exceptional repunit 1+3+9+27+81=121 gives 133 at the next iteration.

H1 restricts the Nagell–Ljunggren equation to odd prime bases, odd lengths, and
prime-power values. H2 restricts the Goormaghtigh equation to prime values and
two odd prime bases. The prime-power extraction and the base-two sum below
are from the merged reduction for A247790, by Value-DD.
-/
namespace OMA.R_oeis_a247791_R1_H2_R1

/-- The restricted prime-power repunit equation, including its known exception. -/
def H1 : Prop := ∀ b v a j : ℕ, b.Prime → Odd b → 0 < v → a.Prime → Odd a →
    2 ≤ j → ArithmeticFunction.sigma 1 (b ^ (2*v)) = a ^ j → b = 3 ∧ v = 2 ∧ a = 11

/-- A prime repunit of odd length at least three has at most one odd prime base. -/
def H2 : Prop := ∀ b c v w : ℕ, b.Prime → c.Prime → Odd b → Odd c → 0 < v → 0 < w →
    (ArithmeticFunction.sigma 1 (b ^ (2*v))).Prime →
    ArithmeticFunction.sigma 1 (b ^ (2*v)) = ArithmeticFunction.sigma 1 (c ^ (2*w)) → b = c

lemma block_ge {b v : ℕ} (hb : 3 ≤ b) (hv : 0 < v) (hp : b.Prime) :
    13 ≤ ArithmeticFunction.sigma 1 (b ^ (2*v)) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have inc : Finset.range 3 ⊆ Finset.range (2*v+1) := Finset.range_mono (by omega)
  have small : 13 ≤ ∑ i ∈ Finset.range 3, b ^ i := by
    simp [Finset.sum_range_succ]
    have hprod := Nat.mul_le_mul hb hb
    nlinarith
  exact small.trans (Finset.sum_le_sum_of_subset_of_nonneg inc (by intros; exact Nat.zero_le _))

lemma odd_prime_ge {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have h := hp.two_le
  obtain ⟨u, hu⟩ := ho
  omega

lemma classify (hpower : H1) (hunique : H2) {a : ℕ} (ha : a.Prime) (hao : Odd a)
    (x : ℕ) : Odd x → 1 < x → ∀ e, ArithmeticFunction.sigma 1 (x^2) ∣ a^e →
    ∃ b v : ℕ, b.Prime ∧ Odd b ∧ 0 < v ∧ x = b^v ∧
      (ArithmeticFunction.sigma 1 (b^(2*v)) = a ∨ (b = 3 ∧ v = 2 ∧ a = 11)) := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => intro _ h; omega
  | prime_pow b v hb =>
    intro ho hx e hd
    have hv : 0 < v := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx
    have hbo := ho.of_dvd_nat (dvd_pow_self b hv.ne')
    have heq : (b^v)^2 = b^(2*v) := by rw [← pow_mul, Nat.mul_comm v 2]
    rw [heq] at hd
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow ha).mp hd
    refine ⟨b, v, hb, hbo, hv, rfl, ?_⟩
    have hmin := block_ge (odd_prime_ge hb hbo) hv hb
    rcases j with _ | j
    · rw [pow_zero] at hj; omega
    · cases j with
      | zero => exact Or.inl (by simpa using hj)
      | succ k => exact Or.inr (hpower b v a (k+2) hb hbo hv ha hao (by omega) hj)
  | coprime u v hu hv hcop ihu ihv =>
    intro ho _ e hd
    rw [mul_pow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((hcop.pow_left 2).pow_right 2)] at hd
    obtain ⟨hou, hov⟩ := Nat.odd_mul.mp ho
    obtain ⟨b, i, hb, hbo, hi, hui, hbval⟩ := ihu hou hu e ((dvd_mul_right _ _).trans hd)
    obtain ⟨c, j, hc, hco, hj, hvj, hcval⟩ := ihv hov hv e ((dvd_mul_left _ _).trans hd)
    have hne : b ≠ c := by
      rintro rfl
      exact hb.not_dvd_one (hcop ▸ Nat.dvd_gcd (hui ▸ dvd_pow_self b hi.ne') (hvj ▸ dvd_pow_self b hj.ne'))
    have hbl := block_ge (odd_prime_ge hb hbo) hi hb
    have hcl := block_ge (odd_prime_ge hc hco) hj hc
    exfalso
    rcases hbval with hbval | ⟨hb3, _, ha11⟩ <;> rcases hcval with hcval | ⟨hc3, _, ha11'⟩
    · exact hne (hunique b c i j hb hc hbo hco hi hj (hbval ▸ ha) (hbval.trans hcval.symm))
    · omega
    · omega
    · exact hne (hb3.trans hc3.symm)

/-- If `σ(s)` is prime then `s` is a prime power `p ^ v` with `v ≥ 1`. -/
lemma sigma_prime_pow (s : ℕ) (h : (ArithmeticFunction.sigma 1 s).Prime) :
    ∃ p v : ℕ, p.Prime ∧ 0 < v ∧ s = p ^ v := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at h
    exact Nat.not_prime_zero h
  have hs1 : s ≠ 1 := by
    rintro rfl
    rw [ArithmeticFunction.sigma_one] at h
    exact Nat.not_prime_one h
  have hp : s.minFac.Prime := Nat.minFac_prime hs1
  obtain ⟨v, t, hpt, hst⟩ := Nat.exists_eq_pow_mul_and_not_dvd hs0 s.minFac hp.one_lt.ne'
  have hcop : Nat.Coprime (s.minFac ^ v) t :=
    Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt)
  have h' := h
  rw [hst, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    Nat.prime_mul_iff] at h'
  rcases h' with ⟨_, ht⟩ | ⟨_, hv⟩
  · rw [ArithmeticFunction.sigma_eq_one_iff] at ht
    rw [ht, mul_one] at hst
    refine ⟨s.minFac, v, hp, ?_, hst⟩
    rcases Nat.eq_zero_or_pos v with hv | hv
    · exfalso
      rw [hv, pow_zero] at hst
      exact hs1 hst
    · exact hv
  · rw [ArithmeticFunction.sigma_eq_one_iff] at hv
    exfalso
    apply hpt
    rw [hv, one_mul] at hst
    rw [← hst]
    exact Nat.minFac_dvd s

/-- `1 + 2 + ... + 2 ^ (n - 1) + 1 = 2 ^ n`. -/
lemma geom2 (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega


theorem main : H1 → H2 → OMA.R_oeis_a247791_R1.H2 := by
  intro hpowers hunique q hq hsquare hprime
  simp only [← ArithmeticFunction.sigma_one_apply] at hprime ⊢
  obtain ⟨x, hx⟩ := hsquare
  have hx' : 2*q-1 = x^2 := by simpa [pow_two] using hx
  rw [hx'] at hprime ⊢
  have hq2 := hq.two_le
  have hxo : Odd x := by
    have ht : Odd (2*q-1) := ⟨q-1, by omega⟩
    rw [hx', pow_two] at ht
    exact (Nat.odd_mul.mp ht).1
  have hx1 : 1 < x := by
    by_contra! h
    have h2 := Nat.pow_le_pow_left h 2
    omega
  obtain ⟨a, e, ha, _, heq⟩ := sigma_prime_pow _ hprime
  rcases ha.eq_two_or_odd' with rfl | hao
  · refine ⟨e+1, ?_⟩
    rw [heq, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    have h := geom2 (e+1)
    omega
  obtain ⟨b,v,hb,_,_,hxb,hcase⟩ := classify hpowers hunique ha hao x hxo hx1 e (dvd_of_eq heq)
  rw [hxb, ← pow_mul, Nat.mul_comm v 2] at hprime
  exfalso
  rcases hcase with h | ⟨rfl,rfl,rfl⟩
  · rw [h] at hprime
    have hv : ArithmeticFunction.sigma 1 a = a+1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) ha)
    rw [hv] at hprime
    obtain ⟨k,hk⟩ := hao
    have hd : 2 ∣ a+1 := ⟨k+1, by omega⟩
    have he := (Nat.dvd_prime hprime).mp hd
    have h3 := ha.two_le
    omega
  · have hin : ArithmeticFunction.sigma 1 (3^(2*2)) = 11^2 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
      decide
    rw [hin, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 11)] at hprime
    exact (by decide : ¬ (∑ k ∈ Finset.range (2+1), 11^k).Prime) hprime

end OMA.R_oeis_a247791_R1_H2_R1
