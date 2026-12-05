import CrossingCount

/-! Exact local balance between the crossing count and the unit sequence. -/

namespace NestedPlatt

def BoundedDiscrepancy (a : ℕ → ℕ) (β : ℝ) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, |(a n : ℝ) - β * n| ≤ B

theorem crossing_deviation (d : ℕ) {k q r : ℕ} (hr : r < k)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    |((pairCount (seq d k) (k * q + r) : ℕ) : ℝ) -
      (k - 1 : ℕ) * (1 - α) * (k * q + r : ℝ) +
      k * (k - 1 : ℕ) * ((F d q : ℝ) - α * q)| ≤ k * (k - 1 : ℕ) := by
  let c : ℝ := (k - 1 : ℕ)
  let j : ℝ := (completed d (q + 1) - completed d q : ℕ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hj : j ≤ 1 := by dsimp [j]; exact_mod_cast completed_step d q
  have hj0 : 0 ≤ j := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hrk : (r : ℝ) ≤ k := by exact_mod_cast hr.le
  have hcq : (completed d q : ℝ) + j = q - (F d q : ℝ) := by
    dsimp [j]
    rw [Nat.cast_sub (completed_mono d (Nat.le_succ q)), completed_succ, Nat.cast_sub (F_le d q)]
    ring
  have he : (0 : ℝ) ≤ (k - r : ℝ) * j + r * (1 - α) :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hrk) hj0) (mul_nonneg hr0 (by linarith))
  have hu : (k - r : ℝ) * j + r * (1 - α) ≤ k := by
    have ha := mul_le_mul_of_nonneg_left hj (sub_nonneg.2 hrk)
    have hb := mul_le_mul_of_nonneg_left (show 1 - α ≤ 1 by linarith) hr0
    linarith
  rw [prefix_count d hr.le]
  push_cast only [Nat.cast_add, Nat.cast_mul]
  change |k * c * (completed d q : ℝ) + r * c * j - c * (1 - α) * (k * q + r) +
    k * c * ((F d q : ℝ) - α * q)| ≤ k * c
  have hC : (completed d q : ℝ) = q - (F d q : ℝ) - j := by linarith
  rw [hC, show (k : ℝ) * c * (q - (F d q : ℝ) - j) + r * c * j -
      c * (1 - α) * (k * q + r) + k * c * ((F d q : ℝ) - α * q) =
      -(c * ((k - r) * j + r * (1 - α))) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg hc he), mul_comm (k : ℝ) c]
  exact mul_le_mul_of_nonneg_left hu hc

theorem crossing_discrepancy_iff (d : ℕ) {k : ℕ} (hk : 1 < k) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    BoundedDiscrepancy (pairCount (seq d k)) ((k - 1 : ℕ) * (1 - α)) ↔
      BoundedDiscrepancy (F d) α := by
  let c : ℝ := (k - 1 : ℕ)
  let m : ℝ := k * c
  have hp : 0 < m := by dsimp [m, c]; positivity [show 0 < k - 1 by omega]
  constructor
  · rintro ⟨B, hb⟩
    refine ⟨(B + m) / m, fun q => (le_div_iff₀ hp).2 ?_⟩
    have h := crossing_deviation d (q := q) (r := 0) (by omega : 0 < k) h0 h1
    simp only [Nat.cast_zero, add_zero] at h
    have hB := hb (k * q)
    push_cast only [Nat.cast_mul] at hB
    let x : ℝ := (pairCount (seq d k) (k * q) : ℝ) - c * (1 - α) * (k * q)
    let y : ℝ := (F d q : ℝ) - α * q
    change |x + m * y| ≤ m at h
    change |x| ≤ B at hB
    change |y| * m ≤ B + m
    calc
      |y| * m = |m * y| := by rw [abs_mul, abs_of_pos hp, mul_comm]
      _ = |(x + m * y) - x| := by ring_nf
      _ ≤ |x + m * y| + |x| := abs_sub _ _
      _ ≤ B + m := by linarith
  · rintro ⟨B, hb⟩
    refine ⟨m + m * B, ?_⟩
    intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < k ∧ n = k * q + r :=
      ⟨n / k, n % k, Nat.mod_lt _ (by omega), (Nat.div_add_mod n k).symm⟩
    push_cast only [Nat.cast_add, Nat.cast_mul]
    let x : ℝ := (pairCount (seq d k) (k * q + r) : ℝ) - c * (1 - α) * (k * q + r)
    let y : ℝ := (F d q : ℝ) - α * q
    have h : |x + m * y| ≤ m := crossing_deviation d hr h0 h1
    change |x| ≤ m + m * B
    calc
      |x| = |(x + m * y) - m * y| := by ring_nf
      _ ≤ |x + m * y| + |m * y| := abs_sub _ _
      _ ≤ m + m * B := by
        rw [abs_mul, abs_of_pos hp]
        exact add_le_add h (mul_le_mul_of_nonneg_left (hb q) hp.le)

theorem sequence_deviation (d : ℕ) {k q r : ℕ} (hr : r < k) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    |(seq d k (k*q+r) : ℝ) - α * (k*q+r : ℝ) - k * ((F d q : ℝ) - α*q)| ≤ r := by
  have hd : (delta d q : ℝ) ≤ 1 := by exact_mod_cast delta_le d q
  have hz : (0 : ℝ) ≤ delta d q := Nat.cast_nonneg _
  have hh : |(delta d q : ℝ) - α| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [sequence_block d hr]
  push_cast only [Nat.cast_add, Nat.cast_mul]
  rw [show (k : ℝ) * (F d q : ℝ) + r * (delta d q : ℝ) - α * (k * q + r) -
      k * ((F d q : ℝ) - α * q) = r * ((delta d q : ℝ) - α) by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
  simpa using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r)

end NestedPlatt
