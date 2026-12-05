import Crossings

/-! Consecutive levels of the component rooted at k, and the two child-block rules. -/

namespace Platt

@[simp] theorem B_one : B 1 = 1 := by simpa using B_succ 0
@[simp] theorem G_one : G 1 = 1 := by simpa using G_B 1
@[simp] theorem step_one : step 1 = 1 := by simpa using step_B (m := 1) (by decide)
@[simp] theorem B_two : B 2 = 3 := by simpa using B_gap 1
@[simp] theorem G_two : G 2 = 1 := by simpa using (extra_fiber step_one).1
@[simp] theorem step_two : step 2 = 0 := by simpa using (extra_fiber step_one).2
@[simp] theorem B_three : B 3 = 4 := by simpa using B_gap 2

theorem B_above {m : ℕ} (hm : 2 ≤ m) : m < B m := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have hg : 1 ≤ G q := by simpa using G_mono (show 1 ≤ q by omega)
  rw [B_succ]
  omega

noncomputable def start : ℕ → ℕ
  | 0 => 2
  | d + 1 => B (start d)

def BlockLevel (d q : ℕ) : Prop := start d ≤ q ∧ q < start (d + 1)
def OnLevel (k d n : ℕ) : Prop := BlockLevel d (n / k)

theorem start_ge (d : ℕ) : d + 2 ≤ start d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := B_above (m := start d) (by omega)
    change d + 1 + 2 ≤ B (start d)
    omega

theorem start_strict : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro d
  exact B_above (by have := start_ge d; omega)

theorem level_covers {q : ℕ} (hq : 2 ≤ q) : ∃! d, BlockLevel d q := by
  have existence : ∀ n, 2 ≤ n → ∃ d, BlockLevel d n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn
      by_cases he : n < 2
      · refine ⟨0, ?_⟩
        have heq : n + 1 = 2 := by omega
        simp [BlockLevel, start, heq]
      · obtain ⟨d, hd, hu⟩ := ih (by omega)
        by_cases ht : n + 1 < start (d + 1)
        · exact ⟨d, ⟨by omega, ht⟩⟩
        · have heq : n + 1 = start (d + 1) := by omega
          have hlt := start_strict (show d + 1 < d + 1 + 1 by omega)
          exact ⟨d + 1, ⟨by omega, by omega⟩⟩
  obtain ⟨d, hd⟩ := existence q hq
  refine ⟨d, hd, ?_⟩
  intro e he
  obtain ⟨hl, hu⟩ := hd
  obtain ⟨hl', hu'⟩ := he
  rcases lt_trichotomy e d with h | h | h
  · have := start_strict.monotone (show e + 1 ≤ d by omega)
    omega
  · exact h
  · have := start_strict.monotone (show d + 1 ≤ e by omega)
    omega

theorem block_quot {k q r : ℕ} (hr : r < k) : (k * q + r) / k = q := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem parent_index {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) (n : ℕ) :
    a n / k = G (n / k) := by
  rw [delay_unique hk ha]
  exact block_quot (lt_of_le_of_lt (offset_le _ _) (Nat.mod_lt n hk))

theorem level_parent_iff {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a)
    (d n : ℕ) : OnLevel k (d + 1) n ↔ OnLevel k d (a n) := by
  change (B (start d) ≤ n / k ∧ n / k < B (start (d + 1))) ↔
    (start d ≤ a n / k ∧ a n / k < start (d + 1))
  rw [parent_index hk ha, beatty_le_iff, ← not_le, beatty_le_iff, not_le]

theorem level_zero_parent {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a)
    {n : ℕ} (hn : OnLevel k 0 n) : a n = k := by
  obtain ⟨hl, hu⟩ := hn
  change 2 ≤ n / k at hl
  change n / k < B 2 at hu
  rw [B_two] at hu
  rw [delay_unique hk ha]
  simp [parent, show n / k = 2 by omega]

theorem small_fixed {k r : ℕ} {a : ℕ → ℕ} (ha : HasDelay k a) (hr : r < k) :
    a (k + r) = k + r := by
  simpa using delay_block (q := 1) (by omega) ha hr

theorem level_reaches_root {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a)
    {d n : ℕ} (hn : OnLevel k d n) : a^[d + 1] n = k := by
  induction d generalizing n with
  | zero => simpa using level_zero_parent hk ha hn
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((level_parent_iff hk ha d n).1 hn)

theorem child_blocks {k m q r : ℕ} {a : ℕ → ℕ} (ha : HasDelay k a) (hr : r < k) :
    a (k * q + r) / k = m ↔ q = B m ∨ step m = 1 ∧ q = B m + 1 := by
  rw [parent_index (by omega) ha, block_quot hr, fiber]
  have hg := B_gap m
  have hs := step_le m
  omega

theorem copy_child {k m r : ℕ} {a : ℕ → ℕ} (ha : HasDelay k a) (hm : 0 < m)
    (hr : r < k) : a (k * B m + r) = k * m + r := by
  simp [delay_block (by omega) ha hr, step_B hm]

theorem constant_child {k m h : ℕ} {a : ℕ → ℕ} (ha : HasDelay k a)
    (hm : step m = 1) (hh : h < k) : a (k * (B m + 1) + h) = k * m := by
  obtain ⟨hg, hs⟩ := extra_fiber hm
  simp [delay_block (by omega) ha hh, hg, hs]

/-- Requiring regular children removes precisely the family of inversions at fixed vertices. -/
theorem rooted_crossing_iff {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) (i j : ℕ) :
    (Crosses a i j ∧ 2 * k ≤ i) ↔ ∃ t r h, 2 ≤ t ∧ 0 < r ∧ r < k ∧ h < k ∧
      i = k * B (B t) + r ∧ j = k * (B (B t) + 1) + h := by
  constructor
  · rintro ⟨hij, hreg⟩
    obtain ⟨t, r, h, ht, hrp, hr, hh, hi, hj⟩ := (crossing_iff hk ha i j).1 hij
    refine ⟨t, r, h, ?_, hrp, hr, hh, hi, hj⟩
    by_contra! hsmall
    have he : t = 1 := by omega
    simp [he] at hi
    omega
  · rintro ⟨t, r, h, ht, hrp, hr, hh, rfl, rfl⟩
    have ht' : 0 < t := by omega
    refine ⟨(crossing_iff hk ha _ _).2 ⟨t, r, h, ht', hrp, hr, hh, rfl, rfl⟩, ?_⟩
    have hm : 4 ≤ B (B t) := by simpa using B_strict.monotone (B_strict.monotone ht)
    have hb := Nat.mul_le_mul_left k (show 2 ≤ B (B t) by omega)
    omega

theorem crossing_on_levels {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a)
    {i j : ℕ} (hc : Crosses a i j) (hi : 2 * k ≤ i) :
    ∃ d, OnLevel k d (a i) ∧ OnLevel k d (a j) ∧
      OnLevel k (d + 1) i ∧ OnLevel k (d + 1) j := by
  obtain ⟨t, r, h, ht, _, hr, hh, rfl, rfl⟩ := (rooted_crossing_iff hk ha i j).1 ⟨hc, hi⟩
  have hm : 3 ≤ B t := by simpa using B_strict.monotone ht
  obtain ⟨d, hd, _⟩ := level_covers (q := B t) (by omega)
  obtain ⟨h1, h2⟩ := crossing_endpoints ha (show 0 < t by omega) hr hh
  have hu : OnLevel k d (a (k * B (B t) + r)) := by
    change BlockLevel d (_ / k)
    rwa [h1, block_quot hr]
  have hv : OnLevel k d (a (k * (B (B t) + 1) + h)) := by
    change BlockLevel d (_ / k)
    simpa [h2, Nat.mul_div_cancel_left _ hk] using hd
  exact ⟨d, hu, hv, (level_parent_iff hk ha _ _).2 hu, (level_parent_iff hk ha _ _).2 hv⟩

end Platt
