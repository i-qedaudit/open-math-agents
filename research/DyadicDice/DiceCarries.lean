import DiceDigits

namespace DiceValuation

open FFL_A402341

theorem separated_digits (k a b : ℕ) (hb : b < 2^k) :
    s (2^k*a+b) = s a + s b := by
  induction k generalizing b with
  | zero =>
    have hz : b = 0 := by simpa using hb
    simp [hz,s]
  | succ k ih =>
    obtain ⟨j,he⟩ | ⟨j,ho⟩ := Nat.even_or_odd b
    · have eqb : b = 2*j := by omega
      have hj : j < 2^k := by rw [pow_succ] at hb; omega
      rw [eqb,show 2^(k+1)*a + 2*j = 2*(2^k*a+j) by rw [pow_succ]; ring,
        s_two_mul,s_two_mul,ih j hj]
    · have eqb : b = 2*j+1 := by omega
      have hj : j < 2^k := by rw [pow_succ] at hb; omega
      rw [eqb,show 2^(k+1)*a+(2*j+1)=2*(2^k*a+j)+1 by rw [pow_succ]; ring,
        odd_digits,odd_digits,ih j hj,Nat.add_assoc]

theorem shifted_digits (k a : ℕ) : s (2^k*a) = s a := by
  simpa [s] using separated_digits k a 0 (by positivity)

theorem strict_low_carry (k h j : ℕ) (hh : 0 < h) (hj : 0 < j) (hl : j < 2^k) :
    s (2^k*h)+1 ≤ s j + s (2^k*h-j) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  have eqn : 2^k*(v+1)-j = 2^k*v + (2^k-j) := by rw [Nat.mul_succ]; omega
  have posj : 0 < s j := by by_contra! bad; have := (digit_zero j).mp (by omega); omega
  have posrest : 0 < s (2^k-j) := by
    by_contra! bad
    have := (digit_zero (2^k-j)).mp (by omega)
    omega
  change s (2^k*(v+1))+1 ≤ s j + s (2^k*(v+1)-j)
  rw [shifted_digits,eqn,separated_digits k v (2^k-j) (by omega)]
  have := s_add_le v 1
  rw [s_one] at this
  omega

theorem top_without_carry (k v : ℕ) :
    s (2^k*(2*v+1)) = s (2^k*(2*v+1)-2^k)+1 := by
  rw [show 2^k*(2*v+1)-2^k = 2^k*(2*v) by rw [Nat.mul_succ, Nat.add_sub_cancel],
    shifted_digits,shifted_digits,odd_digits,s_two_mul]

end DiceValuation
