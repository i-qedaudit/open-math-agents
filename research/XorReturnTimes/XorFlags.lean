import Mathlib

/-! Descending spans of XOR labels and the capacities they assign to vertices. -/
namespace XorFlags
open Finset

theorem cancel (x j : ℕ) : (x ^^^ j) ^^^ j = x := by simp
theorem swap {x y j : ℕ} : x ^^^ j = y ↔ y ^^^ j = x := by
  constructor <;> rintro rfl <;> simp
theorem right_cancel {x y j : ℕ} (h : x ^^^ j = y ^^^ j) : x = y := by
  simpa only [cancel] using congrArg (· ^^^ j) h
theorem left_cancel {x y j : ℕ} (h : j ^^^ x = j ^^^ y) : x = y := by
  exact right_cancel (j := j) (by simpa only [Nat.xor_comm j] using h)

def grow (s : Finset ℕ) (j : ℕ) := s ∪ s.image (· ^^^ j)

theorem mem_grow (s : Finset ℕ) (j x : ℕ) :
    x ∈ grow s j ↔ x ∈ s ∨ x ^^^ j ∈ s := by
  simp only [grow, mem_union, mem_image, swap (y := x)]
  aesop

theorem grow_invariant (s : Finset ℕ) (j x : ℕ) : x ^^^ j ∈ grow s j ↔ x ∈ grow s j := by
  rw [mem_grow, mem_grow, cancel, or_comm]

/-- The span of the last i labels below k is obtained by adjoining one generator at a time. -/
def flag (k : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | i + 1 => grow (flag k i) (k - (i + 1))

theorem increasing (k : ℕ) : Monotone (flag k) := by
  apply monotone_nat_of_le_succ
  intro i
  exact Finset.subset_union_left

theorem zero_flag (k i : ℕ) : 0 ∈ flag k i := (increasing k (Nat.zero_le i)) (by simp [flag])

def active (k x j : ℕ) := j < k ∧ x ∈ flag k (k - j)
instance (k x j : ℕ) : Decidable (active k x j) := inferInstanceAs (Decidable (_ ∧ _))
def labels (k x : ℕ) := (range k).filter (active k x)
/-- Number of outgoing labels allowed at a vertex for the return with k departures from zero. -/
def cap (k x : ℕ) := (labels k x).card

theorem mem_labels {k x j : ℕ} : j ∈ labels k x ↔ active k x j := by
  simp only [labels, mem_filter, mem_range, active, and_self_left]

theorem closed_down {k x i j : ℕ} (ij : i ≤ j) (hj : active k x j) : active k x i :=
  ⟨lt_of_le_of_lt ij hj.1, (increasing k (by omega : k - j ≤ k - i)) hj.2⟩

theorem lt_cap {k x j : ℕ} : j < cap k x ↔ active k x j := by
  constructor
  · intro h
    by_contra miss
    have sub : labels k x ⊆ range j := by
      intro i hi
      exact mem_range.mpr (by by_contra! ge; exact miss (closed_down ge (mem_labels.mp hi)))
    have le := card_le_card sub
    rw [card_range] at le
    exact (Nat.not_lt_of_ge le) h
  · intro hit
    have sub : range (j + 1) ⊆ labels k x := fun i hi => mem_labels.mpr (closed_down (Nat.le_of_lt_succ (mem_range.mp hi)) hit)
    have le := card_le_card sub
    rw [card_range] at le
    exact Nat.lt_of_succ_le le

theorem cap_le (k x : ℕ) : cap k x ≤ k := by
  simpa only [cap, labels, card_range] using card_le_card (filter_subset (active k x) (range k))

theorem cap_zero (k : ℕ) : cap k 0 = k := by
  have s : labels k 0 = range k := by ext i; simp [mem_labels, active, zero_flag]
  simp [cap, s]

theorem edge_reverse (k x j : ℕ) : j < cap k (x ^^^ j) ↔ j < cap k x := by
  rw [lt_cap, lt_cap]
  unfold active
  apply and_congr_right
  intro h
  have e : k - j = (k - (j + 1)) + 1 := by omega
  have f : k - (k - (j + 1) + 1) = j := by omega
  rw [e, flag, f, grow_invariant]

theorem cap_in_flag {k x : ℕ} (p : 0 < cap k x) : x ∈ flag k k := by
  simpa using (lt_cap.mp p).2

/-- The last edge at a nonzero vertex leads to zero or to a vertex of strictly greater capacity. -/
theorem parent {k x : ℕ} (nx : x ≠ 0) (p : 0 < cap k x) :
    x ^^^ (cap k x - 1) = 0 ∨ cap k x < cap k (x ^^^ (cap k x - 1)) := by
  let j := cap k x - 1
  have jc : j + 1 = cap k x := by dsimp [j]; omega
  have h := lt_cap.mp (show j < cap k x by omega)
  have ge := cap_le k x
  have prev : x ^^^ j ∈ flag k (k - (j + 1)) := by
    have a := h.2
    rw [show k - j = k - (j + 1) + 1 by omega, flag, show k - (k - (j + 1) + 1) = j by omega, mem_grow] at a
    apply a.resolve_left
    intro e
    by_cases endpt : j + 1 = k
    · rw [endpt, Nat.sub_self, flag, mem_singleton] at e
      exact nx e
    · have next := lt_cap.mpr (show active k x (j + 1) from ⟨by omega, e⟩)
      omega
  by_cases en : j + 1 = k
  · left
    simpa only [en, Nat.sub_self, flag, mem_singleton] using prev
  · right
    exact jc ▸ (lt_cap.mpr (show active k (x ^^^ j) (j + 1) from ⟨by omega, prev⟩))

theorem range_labels (k x : ℕ) : labels k x = range (cap k x) := by
  ext i
  rw [mem_labels, mem_range, lt_cap]

end XorFlags
