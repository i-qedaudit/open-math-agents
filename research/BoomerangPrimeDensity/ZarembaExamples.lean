import ZarembaFibonacci

/-! Fully numerical large prime bases, with Lucas certificates checked by binary modular powering. -/
namespace ZarembaExamples
open BoomerangWalk

theorem binary_power {M : Type*} [Monoid M] (a : M) (k : ℕ) : npowBinRec k a = a ^ k := by
  induction k with
  | zero => simp only [npowBinRec_zero, pow_zero]
  | succ k ih => rw [npowBinRec_succ, pow_succ, ih]

def orderTests (p base : ℕ) (factors : List ℕ) : Bool :=
  decide (npowBinRec (p - 1) (base : ZMod p) = 1) &&
    factors.all (fun q => decide (npowBinRec ((p - 1) / q) (base : ZMod p) ≠ 1))

theorem factor_mem {factors : List ℕ} (primes : ∀ q ∈ factors, q.Prime)
    {q : ℕ} (prime : q.Prime) (divides : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => simp at divides; exact (prime.ne_one divides).elim
  | cons r rest ih =>
    have head := primes r (by simp)
    rw [List.prod_cons] at divides
    rcases prime.dvd_mul.mp divides with d | d
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime head).mp d))
    · exact List.mem_cons_of_mem _ (ih (fun i hi => primes i (List.mem_cons_of_mem _ hi)) d)

theorem certify {p base : ℕ} (factors : List ℕ) (primes : ∀ q ∈ factors, q.Prime)
    (product : factors.prod = p - 1) (checks : orderTests p base factors = true) : p.Prime := by
  obtain ⟨h, hq⟩ := Bool.and_eq_true_iff.mp checks
  apply lucas_primality p (base : ZMod p)
  · rw [← binary_power]
    exact of_decide_eq_true h
  · intro q prime divides
    rw [← product] at divides
    have good := List.all_eq_true.mp hq q (factor_mem primes prime divides)
    rw [← binary_power]
    exact of_decide_eq_true good

theorem cofactor_prime : Nat.Prime 370248451 :=
  certify (base := 3) [2, 3, 5, 5, 11, 13, 41, 421]
    (by norm_num [List.forall_mem_cons]) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
theorem fib83_prime : Nat.Prime 99194853094755497 :=
  certify (base := 3) [2, 2, 2, 13, 29, 211, 421, 370248451]
    (by norm_num [List.forall_mem_cons, cofactor_prime])
    (by decide +kernel) (by decide +kernel)

theorem powers_fib83 (k : ℕ) :
    a (99194853094755497 ^ (k + 1)) = 8072672163048339163 * 99194853094755497 ^ k + 81 := by
  have prime : (Nat.fib (81 + 2)).Prime := by
    rw [show Nat.fib (81 + 2) = 99194853094755497 by norm_num]
    exact fib83_prime
  have formula := ZarembaFibonacci.formula 81 k prime
  norm_num at formula
  exact formula

end ZarembaExamples
