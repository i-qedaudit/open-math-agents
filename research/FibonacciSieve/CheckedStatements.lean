import FibCertificate
import FibMultiples

open FibSieve Nat Filter Finset
open scoped Topology

example {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    (∀ x : ℕ, x ≡ fib (b-1) [MOD fib b] → x ≡ fib (a-1) [MOD fib a]) ↔
    ∃ q : ℕ, b=a*q ∧ q ≡ 1 [MOD (if a=3 then 1 else if 2 ∣ a then 2 else 4)] :=
  inclusion ha hb

example {t : ℕ} (ht : 3 ≤ t) :
    (∀ a, 3 ≤ a → included a t → a=t) ↔
    t.Prime ∨ (∃ e, 2 ≤ e ∧ t=2^e) ∨ (∃ p, p.Prime ∧ 5 ≤ p ∧ t=2*p) ∨
    ∃ p q, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ p%4=3 ∧ q%4=3 ∧ t=p*q := by
  simpa only [maximal,ht,true_and,basis] using maximal_iff ht

example (x : ℕ) :
    InA292794 x ↔ ∀ t, 3 ≤ t → basis t → ¬(x ≡ fib (t-1) [MOD fib t]) :=
  (survives_original x).symm.trans (survives_basis x)

example : ∃ d : ℝ, HasDensity (fun x => ∀ k : ℕ, 2 ≤ k → ¬(x ≡ fib k [MOD fib (k+1)])) d ∧
    2187158435254497946899712 / 10^25 < d ∧ d < 2187158435254497946899713 / 10^25 :=
  ⟨sieveDensity,oeis_density,by have bounds := decimal_bounds; norm_num [lowerDigits] at bounds ⊢; exact bounds⟩

example {n : ℕ} (hn : 4 ≤ n) : ∃ r : ℝ,
    Tendsto (fun N => (tally (fun x => fibLcm n ∣ x ∧ ¬InA292794 x) N : ℝ) /
      tally (fun x => fibLcm n ∣ x) N) atTop (𝓝 r) ∧
    1/(fib (nextPrime n):ℝ) ≤ r ∧ r ≤ 3/(fib (nextPrime n):ℝ) :=
  ⟨relativeMiss n,relative_counts n,relative_bounds hn⟩

example : Tendsto relativeMiss atTop (𝓝 0) := relative_vanishes
