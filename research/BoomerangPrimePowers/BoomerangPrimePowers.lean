import BoomerangMinimum

/-! The seven prime-power formulas in A256174, and the restricted-word conjecture under a finite criterion. -/
namespace BoomerangPrimePowers
open BoomerangWalk BoomerangIntegers BoomerangEuclid BoomerangMinimum

/-- All addition runs immediately followed by a reciprocal have length divisible by n. -/
def Restricted (n : ℕ) (w : List Bool) := ∃ r us, w = word (r :: lengths n us)

theorem restricted_minimum {p C q₀ : ℕ} (prime : p.Prime) (ceiling : 2 ^ C ≤ p ^ 2)
    (positive : 0 < q₀) (within : q₀ < p) (budget : price p 1 q₀ ≤ p * C) (k : ℕ) :
    ∃ w : List Bool, Restricted (p ^ (k + 1)) w ∧ w.head? = some true ∧
      run (p ^ (k + 1)) w = 1 ∧ w.length = a (p ^ (k + 1)) := by
  obtain ⟨q, pq, qp, eq⟩ := (across_exponents prime ceiling positive within budget k).1
  obtain ⟨r, us, len, head, ret⟩ := canonical_word prime k pq qp
  exact ⟨_, ⟨r, us, rfl⟩, head, ret, len.trans eq⟩

/-- A witness minimizes the slope and the value at one, certifying the entire affine law. -/
def Certificate (p q₀ A B C : ℕ) : Prop :=
  0 < q₀ ∧ q₀ < p ∧ 2 ^ C ≤ p ^ 2 ∧ A + B ≤ p * C ∧
  BoomerangEuclid.slope p q₀ = A ∧ (runs p q₀).length = B ∧
  ∀ q : Fin p, 0 < q.val → A ≤ BoomerangEuclid.slope p q.val ∧ A + B ≤ price p 1 q.val

instance (p q A B C : ℕ) : Decidable (Certificate p q A B C) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem affine {p q A B C : ℕ} (prime : p.Prime) (h : Certificate p q A B C) (k : ℕ) :
    a (p ^ (k + 1)) = A * p ^ k + B := by
  obtain ⟨positive, within, ceiling, budget, sl, depth, all⟩ := h
  have low := across_exponents prime ceiling positive within
    (by simpa [price, sl, depth] using budget : price p 1 q ≤ p * C) k
  apply Nat.le_antisymm
  · have e : price p (p ^ k) q = A * p ^ k + B := by rw [price, sl, depth]
    exact e ▸ low.2 (show price p (p ^ k) q ∈ prices p (p ^ k) from ⟨q, positive, within, rfl⟩)
  · obtain ⟨j, pj, jp, eq⟩ := low.1
    obtain ⟨a₁, b₁⟩ := all ⟨j, jp⟩ pj
    change A ≤ BoomerangEuclid.slope p j at a₁
    change A + B ≤ BoomerangEuclid.slope p j * 1 + (runs p j).length at b₁
    rw [← eq, price]
    have pp := pow_pos prime.pos k
    have mul := Nat.mul_le_mul_right (p ^ k - 1) a₁
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one] at mul
    have a₂ : A ≤ A * p ^ k := by simpa using Nat.mul_le_mul_left A (show 1 ≤ p ^ k from pp)
    have b₂ : BoomerangEuclid.slope p j ≤ BoomerangEuclid.slope p j * p ^ k := by
      simpa using Nat.mul_le_mul_left (BoomerangEuclid.slope p j) (show 1 ≤ p ^ k from pp)
    omega

theorem powers_two (k : ℕ) : a (2 ^ (k + 1)) = 3 * 2 ^ k + 1 :=
  affine (q := 1) (C := 2) (by decide) (by decide +kernel) k

theorem powers_three (k : ℕ) : a (3 ^ (k + 1)) = 7 * 3 ^ k + 2 :=
  affine (q := 2) (C := 3) (by decide) (by decide +kernel) k

theorem powers_five (k : ℕ) : a (5 ^ (k + 1)) = 17 * 5 ^ k + 3 :=
  affine (q := 3) (C := 4) (by decide) (by decide +kernel) k

theorem powers_seven (k : ℕ) : a (7 ^ (k + 1)) = 30 * 7 ^ k + 3 :=
  affine (q := 5) (C := 5) (by decide) (by decide +kernel) k

theorem powers_eleven (k : ℕ) : a (11 ^ (k + 1)) = 58 * 11 ^ k + 4 :=
  affine (q := 8) (C := 6) (by decide) (by decide +kernel) k

theorem powers_thirteen (k : ℕ) : a (13 ^ (k + 1)) = 70 * 13 ^ k + 5 :=
  affine (q := 8) (C := 6) (by decide) (by decide +kernel) k

theorem powers_seventeen (k : ℕ) : a (17 ^ (k + 1)) = 107 * 17 ^ k + 4 :=
  affine (q := 12) (C := 7) (by decide) (by decide +kernel) k

/-- The indicated explicit word realizes the minimum with B reciprocals. -/
def Realizes (p k q A B : ℕ) : Prop :=
  let w := returnWord p k q
  Restricted (p ^ (k + 1)) w ∧ w.head? = some true ∧ run (p ^ (k + 1)) w = 1 ∧
    w.length = a (p ^ (k + 1)) ∧ w.length = A * p ^ k + B ∧ w.count false = B

theorem realizes {p q A B C : ℕ} (prime : p.Prime) (h : Certificate p q A B C) (k : ℕ) :
    Realizes p k q A B := by
  have minimum := affine prime h k
  obtain ⟨pq, qp, _, _, slope, depth, _⟩ := h
  obtain ⟨len, head, ret⟩ := returnWord_spec prime k pq qp
  rw [price, slope, depth] at len
  exact ⟨⟨_, _, rfl⟩, head, ret, len.trans minimum.symm, len, (returnWord_reciprocals _ _ _).trans depth⟩

theorem seven_words (k : ℕ) :
    Realizes 2 k 1 3 1 ∧ Realizes 3 k 2 7 2 ∧ Realizes 5 k 3 17 3 ∧
    Realizes 7 k 5 30 3 ∧ Realizes 11 k 8 58 4 ∧ Realizes 13 k 8 70 5 ∧
    Realizes 17 k 12 107 4 := by
  exact ⟨realizes (C := 2) (by decide) (by decide +kernel) k,
    realizes (C := 3) (by decide) (by decide +kernel) k,
    realizes (C := 4) (by decide) (by decide +kernel) k,
    realizes (C := 5) (by decide) (by decide +kernel) k,
    realizes (C := 6) (by decide) (by decide +kernel) k,
    realizes (C := 6) (by decide) (by decide +kernel) k,
    realizes (C := 7) (by decide) (by decide +kernel) k⟩

end BoomerangPrimePowers
