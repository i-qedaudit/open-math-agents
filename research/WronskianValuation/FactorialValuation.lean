import Mathlib

/-! Legendre's formula on complete blocks up to twice a prime power. -/

namespace Wronskian
open Finset

def superfactorial (m : ℕ) := ∏ j ∈ range m, j.factorial

theorem superfactorial_ne_zero (m : ℕ) : superfactorial m ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero j

def factorialValSum (p m : ℕ) := ∑ j ∈ range m, padicValNat p j.factorial

def geometric (p a : ℕ) := ∑ i ∈ range a, p^i

theorem geometric_eq (p a : ℕ) [hp : Fact p.Prime] : geometric p a = (p^a-1)/(p-1) :=
  Nat.geomSum_eq hp.out.two_le a

theorem superfactorial_val (p m : ℕ) [Fact p.Prime] :
    padicValNat p (superfactorial m) = factorialValSum p m := by
  induction m with
  | zero => simp [superfactorial, factorialValSum]
  | succ m ih =>
    rw [superfactorial, prod_range_succ, ← superfactorial, padicValNat.mul (superfactorial_ne_zero m)
      (Nat.factorial_ne_zero m), ih]
    simp [factorialValSum, sum_range_succ]

theorem factorial_val_power (p a : ℕ) [Fact p.Prime] :
    padicValNat p (p^a).factorial = geometric p a := by
  induction a with
  | zero => simp [geometric]
  | succ a ih => rw [pow_succ', padicValNat_factorial_mul, ih]; simp [geometric, sum_range_succ]

theorem factorial_val_blocks (p L : ℕ) [Fact p.Prime] :
    factorialValSum p (p*L) = p*factorialValSum p L + p*∑ j ∈ range L, j := by
  induction L with
  | zero => simp [factorialValSum]
  | succ L ih =>
    have block : (∑ r ∈ range p, padicValNat p (p*L+r).factorial) =
        p*(padicValNat p L.factorial+L) := by
      calc
        _ = ∑ _r ∈ range p, (padicValNat p L.factorial+L) := by
          apply sum_congr rfl
          intro r hr
          rw [padicValNat_factorial_mul_add (p := p) L (mem_range.mp hr), padicValNat_factorial_mul]
        _ = _ := by simp
    rw [Nat.mul_succ, factorialValSum, sum_range_add, ← factorialValSum, block, ih, sum_range_succ]
    simp only [factorialValSum, sum_range_succ]
    ring

theorem even_triangle (q : ℕ) (hq : 0 < q) :
    (∑ j ∈ range (2*q), j) + q = 2*q*q := by
  have h := sum_range_id_mul_two (2*q)
  have hsub : 2*q-1+1=2*q := by omega
  nlinarith only [h, congrArg (fun t : ℕ => q*t) hsub]

theorem superfactorial_power_val (p a : ℕ) [hp : Fact p.Prime] :
    factorialValSum p (2*p^a) + a*p^a = 2*p^a*geometric p a := by
  induction a with
  | zero => simp [geometric, factorialValSum, sum_range_succ]
  | succ a ih =>
    let q := p^a
    have hq : 0 < q := pow_pos hp.out.pos _
    have he := even_triangle q hq
    have hi : factorialValSum p (2*q) + a*q = 2*q*geometric p a := ih
    have hb := factorial_val_blocks p (2*q)
    rw [pow_succ', show 2*(p*p^a) = p*(2*q) by dsimp [q]; ring, hb]
    change _ + _*(p*q) = _*geometric p (a+1)
    rw [show geometric p (a+1) = geometric p a + q from sum_range_succ _ a]
    nlinarith only [congrArg (fun t : ℕ => p*t) he, congrArg (fun t : ℕ => p*t) hi]

end Wronskian
