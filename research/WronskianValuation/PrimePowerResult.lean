import IntegralNormalization
import FactorialUnits

/-! The requested valuation and the first nonzero digit at all prime-power indices. -/

namespace Wronskian
open Finset
variable (p a : ℕ) [hp : Fact p.Prime]

def exponent (p a : ℕ) := a*p^a-(p^a-1)/(p-1)

theorem constant_prime_power_ne_zero (ha : a ≠ 0) : constant (p^a) ≠ 0 := by
  have hq : 0 < p^a := pow_pos hp.out.pos _
  have hc := constant_spec _ hq
  have hu := naturalCoefficient_unit p a ha
  intro h
  rw [h, mul_zero] at hc
  have hn : naturalCoefficient (p^a) ≠ 0 := fun e => hu (by rw [e]; exact dvd_zero _)
  exact (mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero _)) hn) hc.symm

theorem prime_power_valuation (ha : a ≠ 0) :
    padicValNat p (constant (p^a)) = exponent p a := by
  let q := p^a
  have hq : 0 < q := pow_pos hp.out.pos _
  have hn : naturalCoefficient q ≠ 0 := fun e => naturalCoefficient_unit p a ha (e ▸ dvd_zero _)
  have hv := congrArg (padicValNat p) (constant_spec q hq)
  rw [padicValNat.mul (superfactorial_ne_zero _) (constant_prime_power_ne_zero p a ha),
    padicValNat.mul (pow_ne_zero _ (Nat.factorial_ne_zero _)) hn,
    padicValNat.pow, padicValNat.eq_zero_of_not_dvd (naturalCoefficient_unit p a ha),
    add_zero, factorial_val_power, superfactorial_val] at hv
  have hd := superfactorial_power_val p a
  change factorialValSum p (2*q) + a*q = 2*q*geometric p a at hd
  have hm : 2*q-1+1 = 2*q := by omega
  have hc : padicValNat p (constant q)+geometric p a = a*q := by
    nlinarith only [hv, hd, congrArg (fun t : ℕ => t*geometric p a) hm]
  rw [exponent, ← geometric_eq p a]
  change padicValNat p (constant q) = a*q-geometric p a
  omega

theorem conjecture_8_6 : padicValNat p (constant p) = p-1 := by
  simpa [exponent, Nat.div_self (show 0<p-1 by have := hp.out.two_le; omega)] using
    prime_power_valuation p 1 one_ne_zero

theorem signResidue_square : (signResidue p)^2=1 := by
  rw [signResidue, pow_right_comm]
  simp

theorem prime_power_unit (ha : a ≠ 0) :
    unitResidue p (constant (p^a)) = (signResidue p)^a := by
  let q := p^a
  have hq : 0 < q := pow_pos hp.out.pos _
  have hc := congrArg (residueHom p) (constant_spec q hq)
  have hprod (m : ℕ) : residueHom p (superfactorial m) = factorialUnitProduct p m := by
    rw [superfactorial, map_prod]
    rfl
  simp only [map_mul, hprod, map_pow] at hc
  change factorialUnitProduct p (2*q)*unitResidue p (constant q) =
    (factorialUnit p q)^(2*q-1)*unitResidue p (naturalCoefficient q) at hc
  rw [unitResidue_nondvd p _ (naturalCoefficient_unit p a ha), naturalCoefficient_mod p a ha,
    mul_one, factorialUnit_power, factorialUnitProduct_power, pow_right_comm] at hc
  have hm : Odd (2*q-1) := ⟨q-1, by omega⟩
  rw [hm.neg_one_pow] at hc
  have hs : signResidue p ≠ 0 := by unfold signResidue; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  apply mul_left_cancel₀ (pow_ne_zero a (neg_ne_zero.mpr hs))
  rw [hc, ← mul_pow, neg_mul, ← sq, signResidue_square]

theorem prime_power_congruence (ha : a ≠ 0) :
    (constant (p^a) : ℤ) ≡ (p : ℤ)^(exponent p a) * ((-1 : ℤ)^(p*(p+1)/2))^a
      [ZMOD (p : ℤ)^(exponent p a+1)] := by
  let c := constant (p^a)
  let E := exponent p a
  have hu := prime_power_unit p a ha
  have hs : (↑(ordCompl[p] c) : ℤ) ≡ ((-1 : ℤ)^(p*(p+1)/2))^a [ZMOD (p : ℤ)] := by
    apply (CharP.intCast_eq_intCast (ZMod p) p).mp
    simp only [Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact hu
  have he : p^E * (ordCompl[p] c) = c := by
    have h := Nat.ordProj_mul_ordCompl_eq_self c p
    simpa only [Nat.factorization_def c hp.out, prime_power_valuation p a ha, E, c] using h
  have he' : (p : ℤ)^E * (↑(ordCompl[p] c) : ℤ) = c := by exact_mod_cast he
  change (c : ℤ) ≡ _ [ZMOD (p : ℤ)^(E+1)]
  rw [← he', pow_succ]
  exact hs.mul_left'

end Wronskian
