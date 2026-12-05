import ExtremalChildren
import BlockDilation

/-! The ordered child lists and the countdown to the next branching block. -/

namespace NestedPlatt
open Function

/-- Number of further first-child steps needed for a product of j unit steps. -/
def waitSteps (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, m => if delta d m = 1 then waitSteps d j (F d m) else j + 1

theorem wait_le (d j m : ℕ) : waitSteps d j m ≤ j := by
  induction j generalizing m with
  | zero => exact le_rfl
  | succ j ih =>
    rw [waitSteps]
    split
    · exact (ih _).trans (Nat.le_succ _)
    · exact le_rfl

theorem wait_zero_iff (d j m : ℕ) : waitSteps d j m = 0 ↔ slope d j m = 1 := by
  induction j generalizing m with
  | zero => simp [waitSteps]
  | succ j ih =>
    rw [waitSteps, slope_first]
    by_cases he : delta d m = 1
    · simp [he, ih]
    · have h0 : delta d m = 0 := by have := delta_le d m; omega
      simp [h0]

theorem wait_drop_depth (d j m : ℕ) : waitSteps d j m = waitSteps d (j + 1) m - 1 := by
  induction j generalizing m with
  | zero => have := wait_le d 1 m; change 0 = waitSteps d 1 m - 1; omega
  | succ j ih =>
    by_cases he : delta d m = 1
    · simpa only [waitSteps, if_pos he] using ih (F d m)
    · simp [waitSteps, he]

theorem wait_first_child (d j : ℕ) {m : ℕ} (hm : 0 < m) :
    waitSteps d j (lower d m) = waitSteps d j m - 1 := by
  cases j with
  | zero => rfl
  | succ j =>
    change (if delta d (lower d m) = 1 then waitSteps d j (F d (lower d m)) else j + 1) = _
    rw [delta_lower d hm, if_pos rfl, F_lower, wait_drop_depth]

theorem wait_flat_child {d m : ℕ} (hm : 0 < m) (hb : slope d d m = 1) :
    waitSteps d d (lower d m + 1) = d := by
  obtain ⟨_, h0⟩ := flat_child hm hb
  cases d with
  | zero => rfl
  | succ d => simp [waitSteps, h0]

theorem wait_after_first (d j e : ℕ) {m : ℕ} (hm : 0 < m) :
    waitSteps d j ((lower d)^[e] m) = waitSteps d j m - e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [iterate_succ_apply', wait_first_child d j (lower_iter_pos d e hm), ih]
    omega

theorem flat_descent {d m : ℕ} (hm : 0 < m) (hb : slope d d m = 1) (e : ℕ) :
    slope d d ((lower d)^[e] (lower d m + 1)) = 1 ↔ d ≤ e := by
  rw [← wait_zero_iff, wait_after_first d d e (Nat.succ_pos _), wait_flat_child hm hb]
  omega

theorem branch_keeps_branch {d m : ℕ} (hm : 0 < m) (hb : slope d d m = 1) :
    slope d d (lower d m) = 1 := by
  rw [← wait_zero_iff, wait_first_child d d hm, (wait_zero_iff d d m).2 hb]

theorem root_branches (d : ℕ) : slope d d 1 = 1 :=
  (slope_rank d d (Nat.zero_lt_one)).2 ⟨1, Nat.zero_lt_one, (lower_iter_one d d).symm⟩

theorem initial_wait (d : ℕ) : waitSteps d d 2 = d := by
  simpa using wait_flat_child (m := 1) Nat.zero_lt_one (root_branches d)

theorem child_blocks (d : ℕ) {k m q r : ℕ} (hm : 0 < m) (hr : r < k) :
    seq d k (k * q + r) / k = m ↔ q = lower d m ∨ slope d d m = 1 ∧ q = lower d m + 1 := by
  rw [seq_index d (by omega), block_quot hr, fiber]
  have hg := lower_gap d hm
  have hs := slope_le d d m
  omega

theorem copy_child (d : ℕ) {k m r : ℕ} (hm : 0 < m) (hr : r < k) :
    seq d k (k * lower d m + r) = k * m + r := by simp [sequence_block d hr, delta_lower d hm]

theorem constant_child {d k m r : ℕ} (hm : 0 < m) (hb : slope d d m = 1) (hr : r < k) :
    seq d k (k * (lower d m + 1) + r) = k * m := by
  obtain ⟨hg, hd⟩ := flat_child hm hb
  simp [sequence_block d hr, hg, hd]

theorem positive_fiber (d : ℕ) {k m q r s : ℕ} (hm : 0 < m) (hr : r < k) (hs : s < k) :
    seq d k (k * q + r) = k * m + s ↔ (q = lower d m ∧ r = s) ∨
      (slope d d m = 1 ∧ q = lower d m + 1 ∧ s = 0) := by
  constructor
  · intro he
    have hpar : seq d k (k * q + r) / k = m := by rw [he, block_quot hs]
    obtain hq | ⟨hb, hq⟩ := (child_blocks d hm hr).1 hpar
    · subst q
      rw [copy_child d hm hr] at he
      exact Or.inl ⟨rfl, by omega⟩
    · subst q
      rw [constant_child hm hb hr] at he
      exact Or.inr ⟨hb, rfl, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hb, rfl, rfl⟩)
    · exact copy_child d hm hr
    · simpa using constant_child hm hb hr

end NestedPlatt
