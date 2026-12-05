import BranchGrammar
import CrossingCount

/-! Rooted levels, exact first crossings and the delayed Fibonacci recurrence. -/

namespace NestedPlatt
open Function

def start (d e : ℕ) := (lower d)^[e] 2
def width (d e : ℕ) := start d (e + 1) - start d e
def InLevel (d k e n : ℕ) : Prop := start d e ≤ n / k ∧ n / k < start d (e + 1)

@[simp] theorem start_zero (d : ℕ) : start d 0 = 2 := rfl
theorem start_succ (d e : ℕ) : start d (e + 1) = lower d (start d e) := iterate_succ_apply' _ _ _
@[simp] theorem start_one (d : ℕ) : start d 1 = 3 := by rw [start_succ, start_zero, lower_two]

theorem start_add (d e j : ℕ) : start d (e + j) = (lower d)^[j] (start d e) := by
  rw [Nat.add_comm, start, iterate_add_apply]
  rfl

theorem start_ge (d e : ℕ) : e + 2 ≤ start d e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have h := lower_above d (m := start d e) (by omega)
    rw [start_succ]
    omega

theorem start_strict (d : ℕ) : StrictMono (start d) :=
  strictMono_nat_of_lt_succ fun e => by
    rw [start_succ]
    exact lower_above d (by have := start_ge d e; omega)

theorem covers_level (d : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ∃! e, start d e ≤ q ∧ q < start d (e + 1) := by
  have ex : ∀ n, 2 ≤ n → ∃ e, start d e ≤ n ∧ n < start d (e + 1) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn
      by_cases he : 2 ≤ n
      · obtain ⟨e, hl, hu⟩ := ih he
        by_cases h : n + 1 < start d (e + 1)
        · exact ⟨e, by omega, h⟩
        · have heq : n + 1 = start d (e + 1) := by omega
          have hlt := start_strict d (show e + 1 < e + 1 + 1 by omega)
          exact ⟨e + 1, by omega, by omega⟩
      · exact ⟨0, hn, by change n + 1 < start d 1; rw [start_one]; omega⟩
  obtain ⟨e, hl, hu⟩ := ex q hq
  refine ⟨e, ⟨hl, hu⟩, ?_⟩
  rintro b ⟨hl', hu'⟩
  rcases lt_trichotomy b e with h | h | h
  · have := (start_strict d).monotone (show b + 1 ≤ e by omega)
    omega
  · exact h
  · have := (start_strict d).monotone (show e + 1 ≤ b by omega)
    omega

theorem parent_level (d : ℕ) {k : ℕ} (hk : 0 < k) (e n : ℕ) :
    InLevel d k (e + 1) n ↔ InLevel d k e (seq d k n) := by
  change (start d (e + 1) ≤ n / k ∧ n / k < start d (e + 1 + 1)) ↔
    (start d e ≤ seq d k n / k ∧ seq d k n / k < start d (e + 1))
  rw [start_succ d (e + 1), start_succ d e, lower_adjunction, ← not_le, lower_adjunction,
    not_le, seq_index d hk]

theorem first_level_parent (d : ℕ) {k n : ℕ} (hk : 0 < k) (hn : InLevel d k 0 n) :
    seq d k n = k := by
  obtain ⟨hl, hu⟩ := hn
  simp only [start_zero, Nat.zero_add, start_one] at hl hu
  have hg := F_sum d 1
  simp at hg
  have hq : n / k = 2 := by omega
  rw [← Nat.div_add_mod n k, sequence_block d (Nat.mod_lt _ hk), hq]
  simp [delta, hg]

theorem reaches_root (d : ℕ) {k : ℕ} (hk : 0 < k) {e n : ℕ} (hn : InLevel d k e n) :
    (seq d k)^[e + 1] n = k := by
  induction e generalizing n with
  | zero => simpa using first_level_parent d hk hn
  | succ e ih =>
    rw [iterate_succ_apply]
    exact ih ((parent_level d hk e n).1 hn)

theorem lower_formula (d : ℕ) {m : ℕ} (hm : 0 < m) :
    lower d m = m + (F d)^[d] (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp [lower, upper, Nat.add_right_comm]

theorem lower_pred (d : ℕ) {m : ℕ} (hm : 0 < m) :
    F d (lower d m - 1) = m - 1 := by
  have h := F_increment d (lower d m)
  rw [F_lower, delta_lower d hm] at h
  omega

theorem lower_iter_pred (d j : ℕ) {m : ℕ} (hm : 0 < m) :
    (F d)^[j] ((lower d)^[j] m - 1) = m - 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply (F d), iterate_succ_apply' (lower d), lower_pred d (lower_iter_pos d j hm), ih]

theorem delayed_fibonacci (d e : ℕ) :
    start d (e + d + 1) + 1 = start d (e + d) + start d e := by
  have hm : 0 < start d e := by have := start_ge d e; omega
  have hn : 0 < start d (e + d) := by have := start_ge d (e + d); omega
  have h := lower_iter_pred d d hm
  rw [← start_add] at h
  rw [start_succ, lower_formula d hn, h]
  omega

theorem start_early (d : ℕ) {e : ℕ} (he : e ≤ d + 1) : start d e = e + 2 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have hle : e ≤ d := by omega
    have h := lower_iter_pred d e (m := 2) (by decide)
    change (F d)^[e] (start d e - 1) = 1 at h
    have hv : (F d)^[d] (start d e - 1) = 1 := by
      have split := iterate_add_apply (F d) (d - e) e (start d e - 1)
      rw [Nat.sub_add_cancel hle, h, F_iter_one] at split
      exact split
    rw [start_succ, lower_formula d (by have := start_ge d e; omega), hv, ih (by omega)]

theorem first_rank (d : ℕ) : branchIndex d 2 = d + 2 ∧ childIndex d 2 = d + 3 :=
  ⟨start_early d (by omega), start_early d (by omega)⟩

theorem completed_lower (d : ℕ) {m : ℕ} (hm : 0 < m) :
    completed d (lower d m) = lower d m - m := by
  have hp : 0 < lower d m := by simpa using lower_strict d hm
  have hh := completed_succ d (lower d m - 1)
  rw [Nat.sub_add_cancel hp, lower_pred d hm] at hh
  omega

theorem level_count (d k e : ℕ) :
    pairCount (seq d k) (k * start d (e + 2)) -
    pairCount (seq d k) (k * start d (e + 1)) =
      k * (k - 1) * (width d (e + 1) - width d e) := by
  have hc (j : ℕ) : completed d (start d (j + 1)) = width d j := by
    have h := completed_lower d (m := start d j) (by have := start_ge d j; omega)
    simpa only [width, start_succ] using h
  rw [full_blocks, full_blocks, hc (e + 1), hc e,
    Nat.mul_sub (k * (k - 1)) (width d (e + 1)) (width d e)]

theorem rooted_inversions (d : ℕ) {k : ℕ} (hk : 0 < k) (i j : ℕ) :
    (Inversion (seq d k) i j ∧ 2 * k ≤ i) ↔ ∃ t r h, 2 ≤ t ∧ 0 < r ∧ r < k ∧ h < k ∧
      i = k * childIndex d t + r ∧ j = k * (childIndex d t + 1) + h := by
  constructor
  · rintro ⟨hc, hreg⟩
    obtain ⟨t, r, h, ht, hrp, hr, hh, hi, hj⟩ := (all_inversions d hk i j).1 hc
    refine ⟨t, r, h, ?_, hrp, hr, hh, hi, hj⟩
    by_contra! hbad
    have he : t = 1 := by omega
    simp [he] at hi
    omega
  · rintro ⟨t, r, h, ht, hrp, hr, hh, rfl, rfl⟩
    refine ⟨(all_inversions d hk _ _).2 ⟨t, r, h, by omega, hrp, hr, hh, rfl, rfl⟩, ?_⟩
    have hq := (childIndex_strict d).monotone ht
    rw [(first_rank d).2] at hq
    have := Nat.mul_le_mul_left k (show 2 ≤ childIndex d t by omega)
    omega

theorem crossing_levels (d : ℕ) {k : ℕ} (hk : 0 < k) {i j : ℕ}
    (hc : Inversion (seq d k) i j) (hi : 2 * k ≤ i) :
    ∃ e, InLevel d k e (seq d k i) ∧ InLevel d k e (seq d k j) ∧
      InLevel d k (e + 1) i ∧ InLevel d k (e + 1) j := by
  obtain ⟨t, r, h, ht, _, hr, hh, rfl, rfl⟩ := (rooted_inversions d hk i j).1 ⟨hc, hi⟩
  have hm := (lower_strict d).monotone.iterate d ht
  change branchIndex d 2 ≤ branchIndex d t at hm
  rw [(first_rank d).1] at hm
  obtain ⟨e, he, _⟩ := covers_level d (q := branchIndex d t) (by omega)
  obtain ⟨h1, h2⟩ := inversion_parents d (show 0 < t by omega) hr hh
  have hu : InLevel d k e (seq d k (k * childIndex d t + r)) := by
    simpa only [InLevel, h1, block_quot hr] using he
  have hv : InLevel d k e (seq d k (k * (childIndex d t + 1) + h)) := by
    simpa only [InLevel, h2, Nat.mul_div_cancel_left _ hk] using he
  exact ⟨e, hu, hv, (parent_level d hk _ _).2 hu, (parent_level d hk _ _).2 hv⟩

end NestedPlatt
