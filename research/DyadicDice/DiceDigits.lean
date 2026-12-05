import DyadicSource

namespace DiceValuation

open FFL_A402341

theorem odd_digits (m : ℕ) : s (2*m+1) = s m+1 := by
  unfold s
  rw [Nat.digits_def' (by decide) (by omega)]
  rw [show (2*m+1)/2=m by omega, show (2*m+1)%2=1 by omega, List.sum_cons]
  omega

theorem digit_zero (n : ℕ) : s n = 0 ↔ n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp [s]
    obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd (n+1)
    · have e : n+1 = 2*m := by omega
      rw [e,s_two_mul, ih m (by omega)]
      omega
    · have e : n+1 = 2*m+1 := by omega
      rw [e, odd_digits]
      omega

theorem digit_one (n : ℕ) : s n = 1 ↔ ∃ e : ℕ, n = 2^e := by
  constructor
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases n with _ | n
      · simp [s] at hn
      obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd (n+1)
      · have e : n+1 = 2*m := by omega
        rw [e,s_two_mul] at hn
        obtain ⟨i,hi⟩ := ih m (by omega) hn
        exact ⟨i+1, by rw [e,hi,pow_succ']⟩
      · have e : n+1 = 2*m+1 := by omega
        rw [e,odd_digits] at hn
        have zero := (digit_zero m).mp (by omega)
        exact ⟨0, by omega⟩
  · rintro ⟨e,rfl⟩
    induction e with
    | zero => simpa using s_one
    | succ e ih => rwa [pow_succ',s_two_mul]

theorem digit_borrow (m : ℕ) : s m+1 = s (m+1)+padicValNat 2 (m+1) := by
  have h := v_factorial (m+1)
  rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _), v_factorial] at h
  have := s_le m
  have := s_le (m+1)
  omega

theorem pair_criterion (b : ℕ) (hb : 0 < b) :
    padicValNat 2 b = s (b-1) ↔ ∃ e : ℕ, b = 2^e := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  rw [←digit_one, Nat.succ_sub_one]
  change (padicValNat 2 (m+1) = s m) ↔ s (m+1) = 1
  have := digit_borrow m
  omega

end DiceValuation
