import TreeLevels

/-! Projecting the crossing pairs onto their parent labels resolves the OEIS question. -/

namespace Platt

theorem regular_upper_parents {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) (v : ℕ) :
    (∃ i j, Crosses a i j ∧ 2 * k ≤ i ∧ a i = v) ↔
      ∃ t r, 2 ≤ t ∧ 0 < r ∧ r < k ∧ v = k * B t + r := by
  constructor
  · rintro ⟨i, j, hc, hreg, hv⟩
    obtain ⟨t, r, h, ht, hrp, hr, hh, rfl, rfl⟩ := (rooted_crossing_iff hk ha i j).1 ⟨hc, hreg⟩
    exact ⟨t, r, ht, hrp, hr, hv.symm.trans (crossing_endpoints ha (by omega) hr hh).1⟩
  · rintro ⟨t, r, ht, hrp, hr, rfl⟩
    let i := k * B (B t) + r
    let j := k * (B (B t) + 1) + 0
    have hp := (rooted_crossing_iff hk ha i j).2 ⟨t, r, 0, ht, hrp, hr, hk, rfl, rfl⟩
    exact ⟨i, j, hp.1, hp.2, (crossing_endpoints ha (by omega) hr hk).1⟩

theorem lag_two_upper_parents {a : ℕ → ℕ} (ha : HasDelay 2 a) (v : ℕ) :
    (∃ i j, Crosses a i j ∧ 4 ≤ i ∧ a i = v) ↔ ∃ t, 2 ≤ t ∧ v = 1 + 2 * B t := by
  rw [regular_upper_parents (by decide) ha]
  constructor
  · rintro ⟨t, r, ht, hrp, hr, hv⟩
    exact ⟨t, ht, by omega⟩
  · rintro ⟨t, ht, hv⟩
    exact ⟨t, 1, ht, by decide, by decide, by omega⟩

theorem first_or_later {t : ℕ} (ht : 0 < t) : B (B t) = 1 ∨ 4 ≤ B (B t) := by
  by_cases he : t = 1
  · simp [he]
  · right
    simpa using B_strict.monotone (B_strict.monotone (show 2 ≤ t by omega))

theorem seven_counterexample {a : ℕ → ℕ} (ha : HasDelay 2 a) :
    1 + 2 * B 2 = 7 ∧ a 7 = 5 ∧ ∀ j, ¬ Crosses a 7 j ∧ ¬ Crosses a j 7 := by
  have h7 := copy_child (m := 2) (r := 1) ha (by decide) (by decide)
  refine ⟨by simp, by simpa using h7, ?_⟩
  intro j
  constructor
  · intro hc
    obtain ⟨t, r, h, ht, _, hr, _, hi, _⟩ := (crossing_iff (by decide) ha 7 j).1 hc
    rcases first_or_later ht with hs | hs <;> omega
  · intro hc
    obtain ⟨t, r, h, ht, _, _, hh, _, hj⟩ := (crossing_iff (by decide) ha j 7).1 hc
    rcases first_or_later ht with hs | hs <;> omega

theorem crossing_block_disjoint {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    B (B t) ≠ B (B s) + 1 := by
  intro he
  have hp : 0 < B t := by simpa using B_strict ht
  have h1 := step_B hp
  have h2 := (extra_fiber (step_B hs)).2
  rw [he, h2] at h1
  contradiction

theorem no_left_of_rising {k t r : ℕ} {a : ℕ → ℕ} (ha : HasDelay k a)
    (ht : 0 < t) (hr : r < k) (i : ℕ) : ¬ Crosses a i (k * B (B t) + r) := by
  intro hc
  obtain ⟨s, _, u, hs, _, _, hu, _, he⟩ := (crossing_iff (by omega) ha _ _).1 hc
  exact crossing_block_disjoint hs ht (first_block_unique hr hu he).1

theorem no_right_of_constant {k t h : ℕ} {a : ℕ → ℕ} (ha : HasDelay k a)
    (ht : 0 < t) (hh : h < k) (j : ℕ) : ¬ Crosses a (k * (B (B t) + 1) + h) j := by
  intro hc
  obtain ⟨s, r, _, hs, _, hr, _, he, _⟩ := (crossing_iff (by omega) ha _ _).1 hc
  exact crossing_block_disjoint ht hs (first_block_unique hh hr he).1.symm

theorem lag_one_no_crossings {a : ℕ → ℕ} (ha : HasDelay 1 a) (i j : ℕ) : ¬ Crosses a i j := by
  intro hc
  obtain ⟨_, r, _, _, hrp, hr, _⟩ := (crossing_iff (by decide) ha i j).1 hc
  omega

end Platt
