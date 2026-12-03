import HomePrimeOrbit118
import HomePrimeTerminal

/-! No prime occurs among the first 119 listed terms of the orbit starting at 49. -/
namespace HomePrime49
open OeisA37274

private theorem fixed_prime_iterate {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (primeFactorSplice^[k]) p = p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, primeFactorSplice_prime hp]

theorem no_prime_through_118 (k : ℕ) (hk : k ≤ 118) :
    ¬Nat.Prime ((primeFactorSplice^[k]) 49) := by
  intro hp
  have he : (primeFactorSplice^[118]) 49 = (primeFactorSplice^[k]) 49 := by
    calc
      _ = (primeFactorSplice^[(118-k)+k]) 49 := by rw [Nat.sub_add_cancel hk]
      _ = _ := by rw [Function.iterate_add_apply, fixed_prime_iterate hp]
  rw [term118] at he
  exact last_term_composite (by simpa only [he] using hp)

end HomePrime49
#print axioms HomePrime49.term118
#print axioms HomePrime49.no_prime_through_118
