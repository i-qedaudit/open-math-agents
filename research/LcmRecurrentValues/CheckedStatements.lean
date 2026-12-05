import LcmRatios
import LcmExamples

open Filter LcmValues

example {K u : ℕ} {x : ℕ → ℕ} (hu : 0 < u) (init : x 1 = u)
    (step : ∀ n, 1 ≤ n → x (n+1) = K*x n + Nat.lcm (x n) (n+1)) (d : ℕ) :
    {n : ℕ | 2 ≤ n ∧ x n / x (n-1) - K = d}.Infinite ↔ d=1 ∨ d.Prime ∧ d ∣ K :=
  ratio_values hu init step d

example {K u J v : ℕ} {x y : ℕ → ℕ} (hu : 0 < u) (hv : 0 < v) (x1 : x 1 = u) (y1 : y 1 = v)
    (xx : ∀ n, 1 ≤ n → x (n+1) = K*x n + Nat.lcm (x n) (n+1))
    (yy : ∀ n, 1 ≤ n → y (n+1) = J*y n + Nat.lcm (y n) (n+1)) (a b : ℕ) :
    {n : ℕ | 2 ≤ n ∧ x n / x (n-1)-K = a ∧ y n / y (n-1)-J = b}.Infinite ↔
      (a=1 ∧ b=1) ∨
      (a.Prime ∧ b=1 ∧ ¬(a ∣ K → a ∣ J ∧ (J+a).factorization a ∣ (K+a).factorization a ∧
        u.factorization a ≡ v.factorization a [MOD (J+a).factorization a])) ∨
      (a=1 ∧ b.Prime ∧ ¬(b ∣ J → b ∣ K ∧ (K+b).factorization b ∣ (J+b).factorization b ∧
        v.factorization b ≡ u.factorization b [MOD (K+b).factorization b])) ∨
      (a=b ∧ a.Prime ∧ a ∣ K ∧ a ∣ J ∧ u.factorization a ≡ v.factorization a
        [MOD Nat.gcd ((K+a).factorization a) ((J+a).factorization a)]) :=
  (ratio_joint hu hv x1 y1 xx yy a b).trans (recurrent_pairs hu hv a b)

example {K u J v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (∀ d : ℕ, ∀ᶠ n : ℕ in atTop, (d ∣ quot K u n ↔ d ∣ quot J v n)) ↔
      ∀ p : ℕ, p.Prime → (p ∣ K ↔ p ∣ J) ∧
        (p ∣ K → (K+p).factorization p = (J+p).factorization p ∧
          u.factorization p ≡ v.factorization p [MOD (K+p).factorization p]) :=
  same_divisibility hu hv

example (d : ℕ) : {i : ℕ | OeisA135508.a i = d}.Infinite ↔ d=1 ∨ d=2 := oeis_recurrent d

example (i : ℕ) (hi : 1 ≤ i) : OeisA135508.a i = 2 ↔ ∃ j : ℕ, i+1 = 2*4^j := oeis_twos hi
