import FactorialValuation

/-! The leading unit of a factorial modulo a fixed prime. -/

namespace Wronskian
open Finset
variable (p : ℕ) [hp : Fact p.Prime]

def unitResidue (p n : ℕ) : ZMod p := ((ordCompl[p] n : ℕ) : ZMod p)

def residueHom (p : ℕ) : ℕ →* ZMod p where
  toFun := unitResidue p
  map_one' := by simp [unitResidue]
  map_mul' a b := by simp [unitResidue, Nat.ordCompl_mul]

theorem unitResidue_nondvd (n : ℕ) (h : ¬p ∣ n) : unitResidue p n = (n : ZMod p) := by
  rw [unitResidue, (Nat.ordCompl_eq_self_iff_zero_or_not_dvd n hp.out).mpr (Or.inr h)]

theorem unitResidue_mul_prime (n : ℕ) : unitResidue p (p*n) = unitResidue p n := by
  simp only [unitResidue, ← Nat.ordCompl_self_pow_mul n 1 hp.out, pow_one]

def factorialUnit (p n : ℕ) := unitResidue p n.factorial

theorem factorialUnit_succ (n : ℕ) :
    factorialUnit p (n+1) = unitResidue p (n+1) * factorialUnit p n := by
  unfold factorialUnit
  rw [Nat.factorial_succ]
  exact (residueHom p).map_mul _ _

theorem factorialUnit_remainder (k r : ℕ) (hr : r < p) :
    factorialUnit p (p*k+r) = factorialUnit p (p*k) * (r.factorial : ZMod p) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hn : ¬ p ∣ p*k+(r+1) := by
      rw [Nat.dvd_add_right (Nat.dvd_mul_right p k)]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hr
    rw [← Nat.add_assoc, factorialUnit_succ, ih (by omega), Nat.add_assoc, unitResidue_nondvd _ _ hn,
      Nat.factorial_succ]
    push_cast
    simp
    ring

theorem factorialUnit_multiple (k : ℕ) :
    factorialUnit p (p*k) = (-1 : ZMod p)^k * factorialUnit p k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : p*k+(p-1)+1 = p*(k+1) := by rw [Nat.mul_succ]; have := hp.out.pos; omega
    have hw := factorialUnit_remainder p k (p-1) (by have := hp.out.pos; omega)
    calc
      _ = unitResidue p (p*(k+1)) * factorialUnit p (p*k+(p-1)) := by
        conv_lhs => rw [← hb, factorialUnit_succ]
        rw [hb]
      _ = _ := by
        rw [unitResidue_mul_prime, hw, ZMod.wilsons_lemma, ih, factorialUnit_succ, pow_succ]
        ring

theorem factorialUnit_block (k r : ℕ) (hr : r < p) :
    factorialUnit p (p*k+r) = ((-1 : ZMod p)^k*factorialUnit p k)*(r.factorial : ZMod p) := by
  rw [factorialUnit_remainder p k r hr, factorialUnit_multiple]

theorem factorialUnit_power (a : ℕ) : factorialUnit p (p^a) = (-1 : ZMod p)^a := by
  induction a with
  | zero => simp [factorialUnit, unitResidue]
  | succ a ih => rw [pow_succ', factorialUnit_multiple, ih, ZMod.pow_card_pow, pow_succ]; ring

def signResidue (p : ℕ) : ZMod p := (-1)^(p*(p+1)/2)

def smallFactorials (p : ℕ) : ZMod p := ∏ j ∈ range p, (j.factorial : ZMod p)

theorem factorial_reflection (r : ℕ) (hr : r<p) :
    (r.factorial : ZMod p)*((p-1-r).factorial : ZMod p) = (-1)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r < p := by omega
    have hstep : p-1-r = (p-1-(r+1))+1 := by omega
    have hcast : ((p-1-r : ℕ) : ZMod p) = -((r+1 : ℕ) : ZMod p) := by
      have hnat : p-1-r + (r+1) = p := by omega
      have h := congrArg (fun k : ℕ => (k : ZMod p)) hnat
      simpa only [Nat.cast_add, ZMod.natCast_self, ← eq_neg_iff_add_eq_zero] using h
    have hf : ((p-1-r).factorial : ZMod p) =
        -((r+1 : ℕ) : ZMod p)*((p-1-(r+1)).factorial : ZMod p) := by
      conv_lhs => rw [hstep, Nat.factorial_succ, Nat.cast_mul, ← hstep, hcast]
    rw [pow_succ, ← ih hr', hf, Nat.factorial_succ r, Nat.cast_mul]
    ring

theorem smallFactorials_square : smallFactorials p ^ 2 = signResidue p := by
  have hsum : ∑ j ∈ range p, (j+1) = p*(p+1)/2 := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
    have ht := sum_range_id_mul_two p
    have hs : p-1+1=p := by have := hp.out.pos; omega
    apply Nat.eq_div_of_mul_eq_right (by decide : 2≠0)
    nlinarith only [ht, congrArg (fun x : ℕ => p*x) hs]
  calc
    _ = (∏ r ∈ range p, (r.factorial : ZMod p))*∏ r ∈ range p, ((p-1-r).factorial : ZMod p) := by
      rw [prod_range_reflect (fun r => (r.factorial : ZMod p)) p, pow_two, smallFactorials]
    _ = ∏ r ∈ range p, (-1 : ZMod p)^(r+1) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun r hr => factorial_reflection p r (mem_range.mp hr)
    _ = _ := by rw [prod_pow_eq_pow_sum, hsum]; rfl

theorem prod_blocks {M : Type*} [CommMonoid M] (f : ℕ → M) (b L : ℕ) :
    (∏ j ∈ range (b*L), f j) = ∏ k ∈ range L, ∏ r ∈ range b, f (b*k+r) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.mul_succ, prod_range_add, ih, prod_range_succ]

def factorialUnitProduct (p m : ℕ) := ∏ j ∈ range m, factorialUnit p j

theorem factorialUnitProduct_block (L : ℕ) : factorialUnitProduct p (p*L) =
    (-1 : ZMod p)^(∑ k ∈ range L, k) * factorialUnitProduct p L * (smallFactorials p)^L := by
  rw [factorialUnitProduct, prod_blocks]
  have hb (k : ℕ) : (∏ r ∈ range p, factorialUnit p (p*k+r)) =
      (((-1 : ZMod p)^k)*factorialUnit p k)*smallFactorials p := by
    rw [prod_congr rfl (fun r hr => factorialUnit_block p k r (mem_range.mp hr)), prod_mul_distrib,
      prod_const, card_range, ZMod.pow_card]
    rfl
  simp_rw [hb]
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, card_range]
  rfl

theorem factorialUnitProduct_power (a : ℕ) :
    factorialUnitProduct p (2*p^a) = (-signResidue p)^a := by
  induction a with
  | zero => simp [factorialUnitProduct, factorialUnit, unitResidue, prod_range_succ]
  | succ a ih =>
    let q := p^a
    have hq : 0<q := pow_pos hp.out.pos _
    have ht : ∑ k ∈ range (2*q), k = q*(2*q-1) := by
      have h := sum_range_id_mul_two (2*q)
      nlinarith only [h]
    have ho : Odd (2*q-1) := ⟨q-1, by omega⟩
    have hs : (-1 : ZMod p)^(∑ k ∈ range (2*q), k) = -1 := by
      rw [ht, pow_mul]
      change ((-1 : ZMod p)^p^a)^(2*q-1) = _
      rw [ZMod.pow_card_pow, ho.neg_one_pow]
    rw [pow_succ', show 2*(p*p^a)=p*(2*q) by dsimp [q]; ring,
      factorialUnitProduct_block, hs, ih, pow_mul, smallFactorials_square]
    change _ * (signResidue p)^p^a = _
    rw [ZMod.pow_card_pow, pow_succ]
    ring

end Wronskian
