import LevelBoundaries

/-! The seed, fixed vertices and the degree of each side of a crossing. -/

namespace NestedPlatt
open Finset

theorem regular_decreases (d : ℕ) {k q r : ℕ} (hq : 2 ≤ q) (hr : r < k) :
    seq d k (k * q + r) < k * q + r := by
  have hf : F d q < q := by
    by_contra! hin
    exact (lower_above d hq).not_ge ((lower_adjunction d q q).2 hin)
  rw [sequence_block d hr]
  have he : r * delta d q ≤ r := by simpa using Nat.mul_le_mul_left r (delta_le d q)
  exact earlier_block (he.trans_lt hr) hf

theorem initial_fixed (d : ℕ) {k r : ℕ} (hr : r < k) : seq d k (k + r) = k + r := by
  simpa [delta] using sequence_block d (q := 1) hr

theorem fixed_vertices (d : ℕ) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    seq d k n = n ↔ n = 0 ∨ k ≤ n ∧ n < 2 * k := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < k ∧ n = k * q + r :=
    ⟨n / k, n % k, Nat.mod_lt _ hk, (Nat.div_add_mod n k).symm⟩
  rcases q with _ | _ | q
  · simp [(seq_hasRecurrence d hk).1 r hr, hr.not_ge, eq_comm]
  · simp [initial_fixed d hr]
    omega
  · have hd := regular_decreases d (q := q + 2) (by omega) hr
    have hb := Nat.mul_le_mul_left k (show 2 ≤ q + 2 by omega)
    rw [Nat.mul_comm k 2] at hb
    change seq d k (k * (q + 2) + r) = k * (q + 2) + r ↔
      k * (q + 2) + r = 0 ∨ k ≤ k * (q + 2) + r ∧ k * (q + 2) + r < 2 * k
    omega

theorem zero_block (d : ℕ) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (seq d k n = 0 ↔ n < k) ∧ (0 < seq d k n → k ≤ seq d k n) := by
  by_cases hn : n < k
  · simp [(seq_hasRecurrence d hk).1 n hn, hn]
  · have hq : 1 ≤ n / k := by rw [Nat.le_div_iff_mul_le hk]; simpa using (le_of_not_gt hn)
    have hg : 1 ≤ F d (n / k) := by simpa using F_mono d hq
    have hb := Nat.mul_le_mul_left k hg
    rw [← recurrence_unique hk (dilated_hasRecurrence d hk)]
    simp only [dilated, Nat.mul_one] at hb ⊢
    omega

theorem right_partners (d : ℕ) {k t r : ℕ} (ht : 0 < t) (hrp : 0 < r) (hr : r < k) (j : ℕ) :
    Inversion (seq d k) (k * childIndex d t + r) j ↔
      ∃ h, h < k ∧ j = k * (childIndex d t + 1) + h := by
  rw [all_inversions d (by omega)]
  constructor
  · rintro ⟨s, a, h, _, _, ha, hh, hi, rfl⟩
    have eq := (block_unique hr ha hi).1
    exact ⟨h, hh, by rw [eq]⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨t, r, h, ht, hrp, hr, hh, rfl, rfl⟩

theorem right_partner_card (d k t : ℕ) :
    ((range k).image (fun h => k * (childIndex d t + 1) + h)).card = k := by
  rw [card_image_of_injective, card_range]
  intro x y he
  exact Nat.add_left_cancel he

theorem left_partner_card (d : ℕ) {k t h : ℕ} (ht : 0 < t) (hh : h < k) :
    (leftPartners (seq d k) (k * (childIndex d t + 1) + h)).card = k - 1 := by
  rw [flat_partners d ht hh, card_image_of_injective, card_range]
  intro x y he
  change k * childIndex d t + (x + 1) = k * childIndex d t + (y + 1) at he
  omega

end NestedPlatt
