import OMAReductions.R_oeis_a067730_R1_H2_R2

namespace OMA.SigmaPrimeDeletion
open ArithmeticFunction Finset OMA.R_oeis_a067730_R1_H2_R2

theorem prime_power_lt {p : ℕ} (hp : p.Prime) (k : ℕ) : sigma 1 (p^k) < 2*p^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [power_step hp,pow_succ]
    have H := Nat.mul_le_mul_left p (show sigma 1 (p^k)+1 ≤ 2*p^k by omega)
    nlinarith only [H,hp.two_le]

private theorem parts {m p : ℕ} (hm : m ≠ 0) (hp : p ∈ m.primeFactors) :
    sigma 1 m=sigma 1 (ordProj[p] m)*sigma 1 (ordCompl[p] m) ∧
    sigma 1 m=p*sigma 1 (m/p)+sigma 1 (ordCompl[p] m) := by
  let d := ordCompl[p] m
  have pp := Nat.prime_of_mem_primeFactors hp
  have cp : p.Coprime d := Nat.coprime_ordCompl pp hm
  have ep := pp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  have dm : m=p^(k+1)*d := by simpa only [hk,d] using (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  have div : m/p=p^k*d := by
    rw [dm,show p^(k+1)*d=(p^k*d)*p by ring,Nat.mul_div_cancel _ pp.pos]
  have sm : sigma 1 m=sigma 1 (p^(k+1))*sigma 1 d := by
    conv_lhs => rw [dm,isMultiplicative_sigma.map_mul_of_coprime (cp.pow_left _)]
  refine ⟨sm.trans (congrArg (fun e : ℕ => sigma 1 (p^e)*sigma 1 d) hk.symm),?_⟩
  rw [div,isMultiplicative_sigma.map_mul_of_coprime (cp.pow_left _),sm,power_step pp]
  change _ = _ + sigma 1 d
  ring

/-- Deleting one prime factor cannot give the same integral abundancy for every prime divisor of a non-prime-power. -/
theorem nonconstant (m K : ℕ) (hc : 2 ≤ m.primeFactors.card) :
    ∃ r ∈ m.primeFactors, sigma 1 (m/r) ≠ K*(m/r) := by
  by_contra! h
  have hm : m ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < m.primeFactors.card by omega)
  let T := sigma 1 (ordCompl[a] m)
  let C := sigma 1 (ordProj[a] m)
  have Tpos : 0 < T := sigma_pos _ _ (Nat.ordCompl_pos a hm).ne'
  have eqbase (p : ℕ) (hp : p ∈ m.primeFactors) :
      sigma 1 m=K*m+sigma 1 (ordCompl[p] m) := by
    rw [(parts hm hp).2,h p hp,show p*(K*(m/p))=K*m by
      rw [mul_left_comm,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]]
  have fixT (p : ℕ) (hp : p ∈ m.primeFactors) : sigma 1 (ordCompl[p] m)=T := by
    have h1 := eqbase p hp
    have h2 := eqbase a ha
    dsimp only [T]
    omega
  have sm : sigma 1 m=C*T := (parts hm ha).1
  have fixC (p : ℕ) (hp : p ∈ m.primeFactors) : sigma 1 (ordProj[p] m)=C := by
    have H := (parts hm hp).1
    rw [fixT p hp,sm] at H
    exact (Nat.eq_of_mul_eq_mul_right Tpos H).symm
  have FC : sigma 1 m=C^m.primeFactors.card := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm,Nat.prod_factorization_eq_prod_primeFactors]
    exact (Finset.prod_congr rfl fixC).trans (Finset.prod_const _)
  have co : m.Coprime C := by
    apply Nat.coprime_of_dvd
    intro p pp pm divides
    have hp : p ∈ m.primeFactors := (Nat.mem_primeFactors.mpr ⟨pp,pm,hm⟩)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (pp.factorization_pos_of_dvd hm pm).ne'
    rw [←fixC p hp,hk,power_step pp] at divides
    exact pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right p _)).mpr divides)
  have ct : m.Coprime T := (co.pow_right m.primeFactors.card).coprime_dvd_right (show T ∣ C^m.primeFactors.card by
    rw [←FC,sm]; exact dvd_mul_left _ _)
  have ca := Nat.prime_of_mem_primeFactors ha
  have ca1 : 1 < C := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (ca.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors ha)).ne'
    dsimp only [C]
    rw [hk,power_step ca]
    have hpos := sigma_pos 1 (a^k) (pow_ne_zero _ ca.ne_zero)
    nlinarith [ca.two_le, Nat.mul_pos ca.pos hpos]
  have D : m ∣ (C-1)*T := by
    have z : (C-1)*T=K*m := by
      rw [Nat.sub_mul,one_mul,←sm,eqbase a ha]
      exact Nat.add_sub_cancel _ _
    rw [z]; exact dvd_mul_left _ _
  have small := Nat.le_of_dvd (by omega : 0 < C-1) (ct.dvd_of_dvd_mul_right D)
  have dlarge : 2 ≤ ordCompl[a] m := by
    by_contra! lt
    have d1 : ordCompl[a] m=1 := by have := Nat.ordCompl_pos a hm; omega
    have dec := Nat.ordProj_mul_ordCompl_eq_self m a
    rw [d1,mul_one] at dec
    have ep := ca.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors ha)
    have pf := Nat.primeFactors_prime_pow ep.ne' ca
    rw [dec] at pf
    rw [pf] at hc
    simp at hc
  have bound : C < m := calc
    _ < 2*(ordProj[a] m) := prime_power_lt ca _
    _ ≤ (ordProj[a] m)*(ordCompl[a] m) := by rw [mul_comm]; gcongr
    _ = _ := Nat.ordProj_mul_ordCompl_eq_self m a
  omega
end OMA.SigmaPrimeDeletion

theorem OMA.solution : OMA.R_oeis_a067730_R1_H2_R2.H1 := OMA.SigmaPrimeDeletion.nonconstant
