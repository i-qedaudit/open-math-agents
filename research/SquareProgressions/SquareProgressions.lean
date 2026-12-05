import Mathlib

/-! The sequence and the auxiliary minimum in OEIS A399993. All roots are positive. -/
namespace SquareProgressions

def tauSq (r : ℕ) : ℕ := (r ^ 2).divisors.card

def Progression (n x y z : ℕ) : Prop :=
  0 < x ∧ x < y ∧ y < z ∧ x ^ 2 + z ^ 2 = 2 * y ^ 2 ∧
  tauSq x = 6 * n - 3 ∧ tauSq y = 6 * n - 3 ∧ tauSq z = 6 * n - 3

def middleSquares (n : ℕ) : Set ℕ :=
  {v | ∃ x y z, Progression n x y z ∧ v = y ^ 2}

def allowedScales (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ m.Coprime 1547 ∧ tauSq m = 2 * n - 1}

noncomputable def term (n : ℕ) : ℕ := sInf (middleSquares n)
noncomputable def leastScale (n : ℕ) : ℕ := sInf (allowedScales n)

def Conjecture : Prop := ∀ n : ℕ, 0 < n → term n = 169 * leastScale n ^ 2

theorem tauSq_product {r : ℕ} (hr : r ≠ 0) :
    tauSq r = ∏ q ∈ r.primeFactors, (2 * r.factorization q + 1) := by
  simp [tauSq, Nat.card_divisors (pow_ne_zero 2 hr), Nat.primeFactors_pow,
    Nat.factorization_pow, Finsupp.smul_apply]

theorem tauSq_mul {a b : ℕ} (hab : a.Coprime b) :
    tauSq (a * b) = tauSq a * tauSq b := by
  simpa [tauSq, mul_pow] using ((hab.pow_left 2).pow_right 2).card_divisors_mul

theorem tauSq_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    tauSq (p ^ k) = 2 * k + 1 := by
  rw [tauSq, ← pow_mul, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow hp, Nat.mul_comm k 2]

theorem tauSq_prime {p : ℕ} (hp : p.Prime) : tauSq p = 3 := by
  simpa using tauSq_prime_pow hp 1

theorem tauSq_eq_one {x : ℕ} : tauSq x = 1 ↔ x = 1 := by
  rw [tauSq, Nat.divisors_card_eq_one_iff]
  constructor
  · intro h
    nlinarith
  · rintro rfl
    rfl

theorem term_le {n x y z : ℕ} (h : Progression n x y z) : term n ≤ y ^ 2 :=
  Nat.sInf_le (show y ^ 2 ∈ middleSquares n from ⟨x, y, z, h, rfl⟩)

theorem allowedScales_nonempty {n : ℕ} (hn : 0 < n) : (allowedScales n).Nonempty := by
  refine ⟨2 ^ (n - 1), by positivity, (by decide : Nat.Coprime 2 1547).pow_left _, ?_⟩
  rw [tauSq_prime_pow (by decide : Nat.Prime 2)]
  omega

theorem canonical_progression {n m : ℕ} (hn : 0 < n) (h : m ∈ allowedScales n) :
    Progression n (7 * m) (13 * m) (17 * m) := by
  obtain ⟨hm, hc, hτ⟩ := h
  refine ⟨by positivity, Nat.mul_lt_mul_of_pos_right (by decide) hm,
    Nat.mul_lt_mul_of_pos_right (by decide) hm, by ring, ?_, ?_, ?_⟩
  all_goals
    rw [tauSq_mul (hc.symm.coprime_dvd_left (by decide)), tauSq_prime (by decide), hτ]
    omega

theorem term_positive_and_bounded {n : ℕ} (hn : 0 < n) :
    0 < term n ∧ term n ≤ 169 * leastScale n ^ 2 := by
  have hm : leastScale n ∈ allowedScales n := Nat.sInf_mem (allowedScales_nonempty hn)
  have hp := canonical_progression hn hm
  have hmem : term n ∈ middleSquares n := Nat.sInf_mem
    ⟨_, _, _, _, hp, rfl⟩
  obtain ⟨x, y, z, h, heq⟩ := hmem
  refine ⟨heq ▸ pow_pos (h.1.trans h.2.1) 2, ?_⟩
  calc
    term n ≤ (13 * leastScale n) ^ 2 := term_le hp
    _ = _ := by ring

end SquareProgressions
