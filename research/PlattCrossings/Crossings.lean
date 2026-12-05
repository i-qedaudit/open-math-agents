import Delayed

/-! A strict edge crossing is an inversion of the parent labels in increasing child order. -/

namespace Platt

def Crosses (a : ℕ → ℕ) (i j : ℕ) : Prop := i < j ∧ a j < a i

theorem before_block {k q p r h : ℕ} (hr : r < k) (hp : q < p) :
    k * q + r < k * p + h := by
  calc
    k * q + r < k * q + k := by omega
    _ = k * (q + 1) := by ring
    _ ≤ k * p := Nat.mul_le_mul_left k hp
    _ ≤ k * p + h := by omega

theorem block_order {k q p r h : ℕ} (hr : r < k) (hh : h < k) :
    k * q + r < k * p + h ↔ q < p ∨ q = p ∧ r < h := by
  constructor
  · intro hij
    by_cases hq : q < p
    · exact Or.inl hq
    · have hn : ¬p < q := fun hp => (before_block hh hp).not_gt hij
      have he : q = p := by omega
      subst p
      exact Or.inr ⟨rfl, by omega⟩
  · rintro (hp | ⟨rfl, hp⟩)
    · exact before_block hr hp
    · omega

theorem crossing_blocks {k q p r h : ℕ} (hr : r < k) (hh : h < k) :
    Crosses (parent k) (k * q + r) (k * p + h) ↔
      ∃ t, 0 < t ∧ q = B (B t) ∧ p = B (B t) + 1 ∧ 0 < r := by
  rw [Crosses, parent_block hh, parent_block hr, block_order hr hh,
    block_order (lt_of_le_of_lt (offset_le h p) hh) (lt_of_le_of_lt (offset_le r q) hr)]
  constructor
  · rintro ⟨hchild, hparent⟩
    have hqp : q ≤ p := by rcases hchild with hq | ⟨hq, _⟩ <;> omega
    have hG := G_mono hqp
    have hf : G p = G q ∧ h * step p < r * step q := by
      rcases hparent with hlt | both
      · omega
      · exact both
    have hlt : q < p := by
      rcases hchild with hq | ⟨he, ho⟩
      · exact hq
      · subst p
        have := Nat.mul_le_mul_right (step q) ho.le
        omega
    have hq := (fiber q (G q)).1 rfl
    have hp := (fiber p (G q)).1 hf.1
    have hg := B_gap (G q)
    have hs := step_le (G q)
    have he : step (G q) = 1 := by omega
    obtain ⟨t, ht, hmt⟩ := (step_eq_one_iff _).1 he
    refine ⟨t, ht, ?_, ?_, ?_⟩
    · rw [← hmt]
      omega
    · rw [← hmt]
      omega
    · by_contra! hn
      simp [show r = 0 by omega] at hf
  · rintro ⟨t, ht, rfl, rfl, hrpos⟩
    have hm : 0 < B t := by simpa using B_strict ht
    obtain ⟨hg, hs⟩ := extra_fiber (step_B ht)
    refine ⟨Or.inl (by omega), Or.inr ⟨?_, ?_⟩⟩
    · rw [hg, G_B]
    · simpa [hs, step_B hm] using hrpos

theorem crossing_iff {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) (i j : ℕ) :
    Crosses a i j ↔ ∃ t r h, 0 < t ∧ 0 < r ∧ r < k ∧ h < k ∧
      i = k * B (B t) + r ∧ j = k * (B (B t) + 1) + h := by
  rw [delay_unique hk ha]
  constructor
  · intro hij
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < k ∧ i = k * q + r :=
      ⟨i / k, i % k, Nat.mod_lt _ hk, (Nat.div_add_mod i k).symm⟩
    obtain ⟨p, h, hh, rfl⟩ : ∃ p h, h < k ∧ j = k * p + h :=
      ⟨j / k, j % k, Nat.mod_lt _ hk, (Nat.div_add_mod j k).symm⟩
    obtain ⟨t, ht, rfl, rfl, hrp⟩ := (crossing_blocks hr hh).1 hij
    exact ⟨t, r, h, ht, hrp, hr, hh, rfl, rfl⟩
  · rintro ⟨t, r, h, ht, hrp, hr, hh, rfl, rfl⟩
    exact (crossing_blocks hr hh).2 ⟨t, ht, rfl, rfl, hrp⟩

theorem crossing_endpoints {k t r h : ℕ} {a : ℕ → ℕ} (ha : HasDelay k a)
    (ht : 0 < t) (hr : r < k) (hh : h < k) :
    a (k * B (B t) + r) = k * B t + r ∧
    a (k * (B (B t) + 1) + h) = k * B t := by
  have hk : 0 < k := by omega
  have hm : 0 < B t := by simpa using B_strict ht
  obtain ⟨hg, hs⟩ := extra_fiber (step_B ht)
  rw [delay_block hk ha hr, delay_block hk ha hh, G_B, step_B hm, hg, hs]
  simp

theorem beatty_crossings {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) (i j : ℕ) :
    Crosses a i j ↔ ∃ t r h, 0 < t ∧ 0 < r ∧ r < k ∧ h < k ∧
      i = k * (B t + t - 1) + r ∧ j = k * (B t + t) + h ∧
      a i = k * B t + r ∧ a j = k * B t := by
  rw [crossing_iff hk ha]
  constructor
  · rintro ⟨t, r, h, ht, hrp, hr, hh, rfl, rfl⟩
    have he := B_iterate ht
    have hs : B t + t - 1 = B (B t) := by omega
    exact ⟨t, r, h, ht, hrp, hr, hh, by rw [hs], by rw [← he],
      crossing_endpoints ha ht hr hh⟩
  · rintro ⟨t, r, h, ht, hrp, hr, hh, hi, hj, _, _⟩
    have he := B_iterate ht
    have hs : B t + t - 1 = B (B t) := by omega
    exact ⟨t, r, h, ht, hrp, hr, hh, by rwa [← hs], by rwa [he]⟩

theorem first_block_unique {k q p r h : ℕ} (hr : r < k) (hh : h < k)
    (he : k * q + r = k * p + h) : q = p ∧ r = h := by
  have h1 : ¬ q < p := fun hl => (before_block (h := h) hr hl).ne he
  have h2 : ¬ p < q := fun hl => (before_block (h := r) hh hl).ne he.symm
  have hq : q = p := by omega
  subst p
  exact ⟨rfl, by omega⟩

/-- The partners to the right of a specified rising edge are exactly one full block. -/
theorem right_partners {k t r : ℕ} {a : ℕ → ℕ} (ha : HasDelay k a)
    (ht : 0 < t) (hrp : 0 < r) (hr : r < k) (j : ℕ) :
    Crosses a (k * B (B t) + r) j ↔
      ∃ h < k, j = k * (B (B t) + 1) + h := by
  rw [crossing_iff (by omega) ha]
  constructor
  · rintro ⟨s, u, h, _, _, hu, hh, he, hj⟩
    have hs := (first_block_unique hr hu he).1
    exact ⟨h, hh, hs ▸ hj⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨t, r, h, ht, hrp, hr, hh, rfl, rfl⟩

/-- The partners to the left of a specified constant edge are all positive offsets. -/
theorem left_partners {k t h : ℕ} {a : ℕ → ℕ} (ha : HasDelay k a)
    (ht : 0 < t) (hh : h < k) (i : ℕ) :
    Crosses a i (k * (B (B t) + 1) + h) ↔
      ∃ r, 0 < r ∧ r < k ∧ i = k * B (B t) + r := by
  rw [crossing_iff (by omega) ha]
  constructor
  · rintro ⟨s, r, u, _, hrp, hr, hu, hi, he⟩
    have hs := (first_block_unique hh hu he).1
    exact ⟨r, hrp, hr, by rwa [show B (B t) = B (B s) by omega]⟩
  · rintro ⟨r, hrp, hr, rfl⟩
    exact ⟨t, r, h, ht, hrp, hr, hh, rfl, rfl⟩

end Platt
