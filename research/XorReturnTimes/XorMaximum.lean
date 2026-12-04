import XorVisits

/-! A340500. Every set bit of a vertex is present in the running maximum. -/
namespace XorMaximum
open XorFlags XorWalk XorReturns XorDyadic XorCopies XorVisits Finset

def peak : ℕ → ℕ
  | 0 => 0
  | t + 1 => max (peak t) (value (t + 1))

theorem below_peak (t : ℕ) : value t ≤ peak t := by
  cases t with
  | zero => rfl
  | succ t => exact le_max_right _ _

theorem peak_mono : Monotone peak := monotone_nat_of_le_succ (fun _ => le_max_left _ _)

theorem peak_bound (m : ℕ) {t : ℕ} (ht : t ≤ stamp (2 ^ m)) : peak t < 2 ^ m := by
  induction t with
  | zero => exact Nat.two_pow_pos m
  | succ t ih => exact max_lt (ih (by omega)) (inside m ht)

theorem peak_copy (m : ℕ) {u : ℕ} (hu : u ≤ stamp (2 ^ m)) : peak (shift m + u) = 2 ^ m + peak u := by
  induction u with
  | zero =>
    have c := (copy m (t := 0) hu).1
    have v : value 0 = 0 := rfl
    simp only [Nat.add_zero, v, Nat.xor_zero] at c
    have b := peak_bound m (t := stamp (2 ^ m)) le_rfl
    change max (peak (stamp (2 ^ m))) (value (shift m)) = 2 ^ m + 0
    rw [c, Nat.add_zero, max_eq_right b.le]
  | succ u ih =>
    have c := (copy m hu).1
    rw [high_xor (inside m hu)] at c
    change max (peak (shift m + u)) (value (shift m + (u + 1))) = 2 ^ m + max (peak u) (value (u + 1))
    rw [c, ih (by omega)]
    omega

theorem lift_and (m : ℕ) {a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) (eq : a &&& b = a) :
    (2 ^ m + a) &&& (2 ^ m + b) = 2 ^ m + a := by
  apply Nat.eq_of_testBit_eq
  intro i
  have bit (x : ℕ) (h : x < 2 ^ m) : (2 ^ m + x).testBit i = if i < m then x.testBit i else (1:ℕ).testBit (i - m) := by
    simpa only [Nat.mul_one] using Nat.testBit_two_pow_mul_add 1 h i
  have old := congrArg (fun x : ℕ => x.testBit i) eq
  simp only [Nat.testBit_and] at old
  rw [Nat.testBit_and, bit a ha, bit b hb]
  split <;> simp_all

theorem before_stamp (m : ℕ) : ∀ t, t ≤ stamp (2 ^ m) → value t &&& peak t = value t := by
  induction m with
  | zero =>
    intro t ht
    have b := inside 0 ht
    have z : value t = 0 := by simpa using b
    simp [z]
  | succ m ih =>
    intro t ht
    by_cases early : t ≤ stamp (2 ^ m)
    · exact ih t early
    let u := t - shift m
    have join : shift m + u = t := by dsimp [u, shift]; omega
    by_cases mid : u ≤ stamp (2 ^ m)
    · have c := (copy m mid).1
      rw [high_xor (inside m mid), join] at c
      have p := peak_copy m mid
      rw [join] at p
      rw [c, p]
      exact lift_and m (inside m mid) (peak_bound m mid) (ih u mid)
    · have pos := Nat.two_pow_pos m
      have small : 2 ^ m - 1 < 2 ^ m := by omega
      have f := before_return (positive_cap m small)
      have hit := (translated_visit m f.le (at_time (2 ^ m - 1) 0)).1
      have past : shift m + time (2 ^ m - 1) 0 ≤ t := by omega
      have le := (below_peak _).trans (peak_mono past)
      rw [hit] at le
      have bound := peak_bound (m + 1) ht
      have size : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
      have e : peak t = 2 ^ (m + 1) - 1 := by omega
      rw [e]
      exact Nat.and_two_pow_sub_one_of_lt_two_pow (inside (m + 1) ht)

theorem long_enough (k : ℕ) : k ≤ stamp k := by
  have h := Finset.single_le_sum (f := cap k) (fun x (_ : x ∈ flag k k) => Nat.zero_le _) (zero_flag k k)
  simpa only [cap_zero, stamp] using h

theorem and_maximum (t : ℕ) : peak t &&& value t = value t := by
  rw [Nat.and_comm]
  exact before_stamp t t ((Nat.lt_two_pow_self (n := t)).le.trans (long_enough _))

end XorMaximum
