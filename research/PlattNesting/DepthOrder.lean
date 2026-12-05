import CrossingRanks

/-! A delayed depth comparison is reversed precisely at the return to equality
of two ordered unit-lag functions. -/

namespace NestedPlatt

theorem offset_le (d q r : ℕ) : r * delta d q ≤ r := by
  simpa using Nat.mul_le_mul_left r (delta_le d q)

theorem depth_reversal_iff (d e : ℕ) {k q r : ℕ} (hr : r < k)
    (hq : F d q ≤ F e q) :
    seq e k (k * q + r) < seq d k (k * q + r) ↔
      0 < r ∧ F d q = F e q ∧ F d (q - 1) < F e (q - 1) := by
  have h1 := F_increment d q
  have h2 := F_increment e q
  have hd := delta_le d q
  have he := delta_le e q
  rw [sequence_block d hr, sequence_block e hr]
  constructor
  · intro h
    have eq : F d q = F e q := by
      by_contra! hn
      exact (earlier_block (offset_le d q r |>.trans_lt hr) (show F d q < F e q by omega)).not_gt h
    rw [eq] at h
    have ht : r * delta e q < r * delta d q := by omega
    have hlt := Nat.lt_of_mul_lt_mul_left ht
    have hrp : 0 < r := by
      cases r with
      | zero => simp at ht
      | succ r => omega
    exact ⟨hrp, eq, by omega⟩
  · rintro ⟨hrp, eq, hlt⟩
    have h0 : delta e q = 0 := by omega
    have hs : delta d q = 1 := by omega
    simp [eq, h0, hs, hrp]

theorem reversal_excess (d e : ℕ) {k q r : ℕ} (hr : r < k)
    (hq : F d q ≤ F e q)
    (hrev : seq e k (k * q + r) < seq d k (k * q + r)) :
    seq d k (k * q + r) = seq e k (k * q + r) + r := by
  obtain ⟨_, eq, hlt⟩ := (depth_reversal_iff d e hr hq).1 hrev
  have h1 := F_increment d q
  have h2 := F_increment e q
  have hd := delta_le d q
  have he := delta_le e q
  have h0 : delta e q = 0 := by omega
  have hs : delta d q = 1 := by omega
  simp [sequence_block d hr, sequence_block e hr, eq, h0, hs]

end NestedPlatt
