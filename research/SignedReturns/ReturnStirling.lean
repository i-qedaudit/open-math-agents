import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

namespace SignedReturns

open scoped BigOperators

/-- Ordered nonempty partitions of h labelled units into r packets. -/
def ordered (h r : ℕ) : ℤ := (r.factorial : ℤ) * (h.stirlingSecond r : ℤ)

def signedUnits (h r : ℕ) : ℤ := (-1 : ℤ)^(h+r) * ordered h r

theorem ordered_succ (h r : ℕ) :
    ordered (h+1) (r+1) = ((r:ℤ)+1)*(ordered h (r+1) + ordered h r) := by
  unfold ordered
  rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add]
  push_cast
  ring

def binomSum (f : ℕ → ℤ) (h : ℕ) : ℤ := ∑ k ∈ Finset.range (h+1), (h.choose k : ℤ)*f k

theorem binom_step (f : ℕ → ℤ) (h : ℕ) :
    binomSum f (h+1) = binomSum f h + binomSum (fun k => f (k+1)) h := by
  have hpad : (∑ k ∈ Finset.range (h+1), (h.choose (k+1) : ℤ)*f (k+1)) + f 0 = binomSum f h := by
    have hh := Finset.sum_range_succ' (fun k => (h.choose k : ℤ)*f k) (h+1)
    rw [Finset.sum_range_succ] at hh
    simpa [binomSum] using hh.symm
  unfold binomSum
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.choose_zero_right,
    Nat.cast_one, one_mul]
  change _ = binomSum f h + _
  rw [← hpad]
  ring

theorem binom_ordered (h r : ℕ) : binomSum (fun j => ordered j r) h = ordered h (r+1) + ordered h r := by
  induction h generalizing r with
  | zero => simp [binomSum, ordered]
  | succ h ih =>
    rw [binom_step, ih]
    cases r with
    | zero =>
      have hz : binomSum (fun j => ordered (j+1) 0) h = 0 := by simp [binomSum, ordered]
      rw [hz, add_zero, ordered_succ h 0]
      simp [ordered]
    | succ r =>
      have hs : binomSum (fun j => ordered (j+1) (r+1)) h =
          ((r:ℤ)+1)*(binomSum (fun j => ordered j (r+1)) h + binomSum (fun j => ordered j r) h) := by
        unfold binomSum
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only
        rw [ordered_succ]
        ring
      rw [hs, ih, ih, ordered_succ h (r+1), ordered_succ h r]
      push_cast
      ring

/-- Convert the sign exponent to its usual nonnegative form. -/
theorem signed_units_value (h r : ℕ) : signedUnits h r =
    (-1 : ℤ)^(h-r) * (r.factorial : ℤ) * (h.stirlingSecond r : ℤ) := by
  by_cases hle : r ≤ h
  · have he : h+r=(h-r)+2*r := by omega
    simp [signedUnits, ordered, he, pow_add, pow_mul, mul_assoc]
  · simp [signedUnits, ordered, Nat.stirlingSecond_eq_zero_of_lt (lt_of_not_ge hle)]

end SignedReturns
