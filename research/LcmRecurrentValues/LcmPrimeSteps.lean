import LcmSteps

namespace LcmValues

private theorem factor_before {K u p : ℕ} (hp : p.Prime) (hu : ¬p ∣ u) {n : ℕ}
    (hn : 1 ≤ n) (hd : p ∣ term K u n) : ∃ j, 2 ≤ j ∧ j ≤ n ∧ p ∣ K + quot K u j := by
  induction n, hn using Nat.le_induction with
  | base => exact (hu hd).elim
  | succ n hn ih =>
    rw [step K u hn] at hd
    rcases hp.dvd_mul.mp hd with old | new
    · obtain ⟨j,lo,hi,hj⟩ := ih old
      exact ⟨j,lo,by omega,hj⟩
    · exact ⟨n+1,by omega,le_rfl,new⟩

/-- A divisor already present before s-K forces the prime input s to have quotient s. -/
theorem fresh_of_divisor {K u s l N : ℕ} (hu : 0 < u) (hs : s.Prime) (hl : 1 < l)
    (hN : 1 ≤ N) (hX : l ∣ term K u N) (hlarge : u + 2*K + N + 2 ≤ s)
    (hres : l ∣ s-K) : quot K u s = s := by
  apply prime_fresh hs
  intro hd
  have hseed : ¬s ∣ u := fun h => by have := Nat.le_of_dvd hu h; omega
  obtain ⟨j,hj,hjs,hq⟩ := factor_before hs hseed (by omega : 1 ≤ s-1) hd
  have small := quot_le K u j
  have pos := quot_pos K u (n:=j) (by omega)
  have eqs : K + quot K u j = s := Nat.eq_of_dvd_of_lt_two_mul (by omega) hq (by omega)
  have dd := quot_dvd K u j
  have ej : j = quot K u j := Nat.eq_of_dvd_of_lt_two_mul (by omega) dd (by omega)
  have ej' : j = s-K := by omega
  have hsx := hX.trans (term_chain K u hN (b:=j-1) (by omega))
  have hg := Nat.dvd_gcd hsx (ej' ▸ hres : l ∣ j)
  have mult := Nat.div_mul_cancel (Nat.gcd_dvd_right (term K u (j-1)) j)
  change quot K u j * Nat.gcd (term K u (j-1)) j = j at mult
  rw [←ej] at mult
  have one : Nat.gcd (term K u (j-1)) j = 1 :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < j) (by simpa only [Nat.mul_one] using mult)
  rw [one] at hg
  exact hl.ne' (Nat.dvd_one.mp hg)

/-- A natural representative of minus K modulo p, without a subtraction in a residue class. -/
private def negRes (p K : ℕ) := p*(K+1)-K

private theorem negRes_dvd {p K : ℕ} (hp : 0 < p) : p ∣ negRes p K + K := by
  have h : K+1 ≤ p*(K+1) := Nat.le_mul_of_pos_left _ hp
  exact ⟨K+1, Nat.sub_add_cancel (by omega)⟩

private theorem negRes_coprime {p K : ℕ} (hp : p.Prime) (hn : ¬p ∣ K) :
    (negRes p K).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact hn ((Nat.dvd_add_right h).mp (negRes_dvd hp.pos))

/-- For a given target prime p, the trajectory acquires a different prime coprime to K. -/
theorem auxiliary_prime {K u p : ℕ} (hK : 0 < K) :
    ∃ l N, l.Prime ∧ l ≠ p ∧ ¬l ∣ K ∧ 1 ≤ N ∧ l ∣ term K u N := by
  obtain ⟨t,ht,pt⟩ := Nat.exists_infinite_primes (K+p+2)
  have nt : ¬t ∣ K := fun h => by have := Nat.le_of_dvd hK h; omega
  obtain ⟨r,hr,pr,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (t+K+p+2) pt.ne_zero
    (negRes_coprime pt nt)
  by_cases found : r ∣ term K u (r-1)
  · exact ⟨r,r-1,pr,by omega,fun h => by have := Nat.le_of_dvd hK h; omega,by omega,found⟩
  have hit : t ∣ r+K := ((cong.add_right K).dvd_iff dvd_rfl).mpr (negRes_dvd pt.pos)
  have eqr := step K u (n:=r-1) (by omega)
  rw [Nat.sub_add_cancel (by omega), prime_fresh pr found] at eqr
  exact ⟨t,r,pt,by omega,nt,by omega,eqr ▸ dvd_mul_of_dvd_right (by simpa [add_comm] using hit) _⟩

/-- All large primes in a fixed reduced class introduce p in their multiplier. -/
theorem supplying_class {K u p : ℕ} (hu : 0 < u) (hp : p.Prime) (off : ¬p ∣ K) :
    ∃ M a B : ℕ, 0 < M ∧ a < M ∧ a.Coprime M ∧ 2 ≤ B ∧
      ∀ s, B ≤ s → s.Prime → s % M = a → p ∣ K + quot K u s := by
  have hK : 0 < K := by by_contra! h; exact off (by simp [show K = 0 by omega])
  obtain ⟨l,N,pl,ne,nl,hN,hX⟩ := auxiliary_prime (u:=u) (p:=p) hK
  have co := (Nat.coprime_primes pl hp).mpr ne
  let a := Nat.chineseRemainder co K (negRes p K)
  have cap : (a : ℕ).Coprime (l*p) := by
    apply Nat.Coprime.mul_right
    · exact (pl.coprime_iff_not_dvd.mpr (fun h => nl ((a.property.1.dvd_iff dvd_rfl).mp h))).symm
    · apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      exact (hp.coprime_iff_not_dvd.mp (negRes_coprime hp off).symm)
        ((a.property.2.dvd_iff dvd_rfl).mp h)
  have ha : (a : ℕ) < l*p := Nat.chineseRemainder_lt_mul co _ _ pl.ne_zero hp.ne_zero
  refine ⟨l*p,a,u+2*K+N+2,Nat.mul_pos pl.pos hp.pos,ha,cap,by omega,?_⟩
  intro s hs ps hm
  have modM : s ≡ (a : ℕ) [MOD l*p] := by change s % (l*p) = _; rwa [Nat.mod_eq_of_lt ha]
  have left := (modM.of_dvd (dvd_mul_right l p)).trans a.property.1
  have right := (modM.of_dvd (dvd_mul_left p l)).trans a.property.2
  have hdl := (Nat.modEq_iff_dvd' (by omega : K ≤ s)).mp left.symm
  rw [fresh_of_divisor hu ps pl.one_lt hN hX hs hdl, add_comm]
  exact ((right.add_right K).dvd_iff dvd_rfl).mpr (negRes_dvd hp.pos)

end LcmValues
