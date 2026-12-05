import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace CoprimeParts

/-- Number of integers in the interval from a + 1 to a + L coprime to n. -/
def intervalCount (n a L : ℕ) : ℕ :=
  ((range L).filter fun j => n.Coprime (a + j + 1)).card

def sieveError (n : ℕ) : ℝ := ∑ d ∈ n.divisors, |((μ d : ℤ) : ℝ)|

private theorem indicator (n k : ℕ) (hn : 0 < n) :
    (if n.Coprime k then (1 : ℝ) else 0) =
      ∑ d ∈ n.divisors, if d ∣ k then ((μ d : ℤ) : ℝ) else 0 := by
  have hset : n.divisors.filter (· ∣ k) = (n.gcd k).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hn.ne', (Nat.gcd_pos_of_pos_left k hn).ne']
  rw [← sum_filter, hset]
  have h := DFunLike.congr_fun (moebius_mul_coe_zeta) (n.gcd k)
  rw [coe_mul_zeta_apply, one_apply] at h
  simp only [← Int.cast_sum]
  change (if n.gcd k = 1 then (1 : ℝ) else 0) = _
  rw [h]
  split <;> simp

private theorem prefix_count (n u : ℕ) (hn : 0 < n) :
    (∑ j ∈ range u, if n.Coprime (j + 1) then (1 : ℝ) else 0) =
      ∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ) * ((u / d : ℕ) : ℝ) := by
  simp_rw [indicator n _ hn]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← Nat.card_multiples u d, ← sum_filter]
  simp [mul_comm]

private theorem interval_expansion (n a L : ℕ) (hn : 0 < n) :
    (intervalCount n a L : ℝ) = ∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ) *
      (((a + L) / d : ℕ) - (a / d : ℕ) : ℝ) := by
  have h := prefix_count n (a + L) hn
  rw [sum_range_add, prefix_count n a hn] at h
  have hcount : (intervalCount n a L : ℝ) =
      ∑ j ∈ range L, if n.Coprime (a + j + 1) then (1 : ℝ) else 0 := by
    simp [intervalCount]
  rw [hcount]
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  linarith

private theorem full_period (n : ℕ) : intervalCount n 0 n = n.totient := by
  rw [intervalCount, Nat.totient_eq_card_coprime]
  apply Finset.card_bij' (fun j _ => n - (j + 1)) (fun j _ => n - (j + 1))
  all_goals intro j hj
  all_goals simp only [mem_filter, mem_range, zero_add] at hj ⊢
  all_goals first | omega | skip
  · exact ⟨by omega, (Nat.coprime_self_sub_right (by omega)).2 hj.2⟩
  · refine ⟨by omega, ?_⟩
    rw [show n - (j + 1) + 1 = n - j by omega, Nat.coprime_self_sub_right (by omega)]
    exact hj.2

private theorem density_expansion (n : ℕ) (hn : 0 < n) :
    (n.totient : ℝ) / n = ∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ) / d := by
  have h := interval_expansion n 0 n hn
  rw [full_period] at h
  apply (div_eq_iff (by positivity : (n : ℝ) ≠ 0)).2
  rw [sum_mul]
  refine h.trans (sum_congr rfl fun d hd => ?_)
  have hdpos := Nat.pos_of_mem_divisors hd
  simp only [zero_add, Nat.zero_div, Nat.cast_zero, sub_zero]
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity : (d : ℝ) ≠ 0)]
  ring

private theorem floor_error (a L d : ℕ) (hd : 0 < d) :
    |(((a + L) / d : ℕ) : ℝ) - (a / d : ℕ) - (L : ℝ) / d| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : ((a % d : ℕ) : ℝ) + (d : ℝ) * (a / d : ℕ) = a := by
    exact_mod_cast Nat.mod_add_div a d
  have hb : ((a + L) % d : ℕ) + (d : ℝ) * ((a + L) / d : ℕ) = (a : ℝ) + L := by
    exact_mod_cast Nat.mod_add_div (a + L) d
  have ma : ((a % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt a hd
  have mb : (((a + L) % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt (a + L) hd
  rw [abs_le]
  constructor <;> apply (le_of_mul_le_mul_right (a := (d : ℝ)) · hd')
  all_goals field_simp; nlinarith [Nat.cast_nonneg (α := ℝ) (a % d),
    Nat.cast_nonneg (α := ℝ) ((a + L) % d)]

/-- The error on any translate of an interval is at most the sum of the absolute Möbius
coefficients of the divisors of the modulus. -/
theorem interval_discrepancy (n a L : ℕ) (hn : 0 < n) :
    |(intervalCount n a L : ℝ) - n.totient / (n : ℝ) * L| ≤ sieveError n := by
  rw [interval_expansion n a L hn, density_expansion n hn, sum_mul, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [show ((μ d : ℤ) : ℝ) * _ - ((μ d : ℤ) : ℝ) / d * L =
    ((μ d : ℤ) : ℝ) * ((((a + L) / d : ℕ) : ℝ) - (a / d : ℕ) - (L : ℝ) / d) by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_left (floor_error a L d (Nat.pos_of_mem_divisors hd))
    (abs_nonneg _)).trans_eq (mul_one _)

end CoprimeParts
