import TreeLevels

/-! The fixed vertices and the complete parent fibers, including the initial exceptions. -/

namespace Platt

theorem regular_decreases {k q r : ℕ} {a : ℕ → ℕ} (ha : HasDelay k a)
    (hq : 2 ≤ q) (hr : r < k) : a (k * q + r) < k * q + r := by
  have hg : G q < q := by
    by_contra! hn
    exact (B_above hq).not_ge ((beatty_le_iff q q).2 hn)
  rw [delay_block (by omega) ha hr]
  exact before_block (lt_of_le_of_lt (offset_le r q) hr) hg

theorem fixed_vertices {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) (n : ℕ) :
    a n = n ↔ n = 0 ∨ k ≤ n ∧ n < 2 * k := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < k ∧ n = k * q + r :=
    ⟨n / k, n % k, Nat.mod_lt _ hk, (Nat.div_add_mod n k).symm⟩
  rcases q with _ | _ | q
  · simp [ha.1 r hr, hr.not_ge, eq_comm]
  · simp [small_fixed ha hr]
    omega
  · have hd := regular_decreases (q := q + 2) ha (by omega) hr
    have hb := Nat.mul_le_mul_left k (show 2 ≤ q + 2 by omega)
    rw [Nat.mul_comm k 2] at hb
    change a (k * (q + 2) + r) = k * (q + 2) + r ↔
      k * (q + 2) + r = 0 ∨ k ≤ k * (q + 2) + r ∧ k * (q + 2) + r < 2 * k
    omega

theorem positive_block_fiber {k m q r s : ℕ} {a : ℕ → ℕ} (ha : HasDelay k a)
    (hm : 0 < m) (hr : r < k) (hs : s < k) :
    a (k * q + r) = k * m + s ↔
      (q = B m ∧ r = s) ∨ (step m = 1 ∧ q = B m + 1 ∧ s = 0) := by
  constructor
  · intro he
    have hq : a (k * q + r) / k = m := by rw [he, block_quot hs]
    rcases (child_blocks ha hr).1 hq with h | ⟨hd, h⟩
    · subst q
      rw [copy_child ha hm hr] at he
      exact Or.inl ⟨rfl, by omega⟩
    · subst q
      rw [constant_child ha hd hr] at he
      exact Or.inr ⟨hd, rfl, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hd, rfl, rfl⟩)
    · exact copy_child ha hm hr
    · simpa using constant_child ha hd hr

theorem zero_block {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) (n : ℕ) :
    (a n = 0 ↔ n < k) ∧ (0 < a n → k ≤ a n) := by
  by_cases hn : n < k
  · simp [ha.1 n hn, hn]
  · have hq : 1 ≤ n / k := by rw [Nat.le_div_iff_mul_le hk]; simpa using (le_of_not_gt hn)
    have hg : 1 ≤ G (n / k) := by simpa using G_mono hq
    have hbase := Nat.mul_le_mul_left k hg
    rw [delay_unique hk ha]
    simp only [parent, Nat.mul_one] at hbase ⊢
    omega

end Platt
