import XorFlags

/-! The departure counters, their interpretation as visits, and flow conservation. -/
namespace XorWalk
open XorFlags Finset

structure State where
  index : ℕ
  counts : ℕ → ℕ

def mark (a b : ℕ) := if a = b then 1 else 0
def bump (c : ℕ → ℕ) (u x : ℕ) := c x + mark u x
def step (s : State) : State := ⟨s.index ^^^ s.counts s.index, bump s.counts s.index⟩

def walk : ℕ → State
  | 0 => ⟨0, fun _ => 0⟩
  | n + 1 => step (walk n)

def value (n : ℕ) := (walk n).index
/-- Number of visits to x strictly before zero-based time n. -/
def count (n x : ℕ) := (walk n).counts x

theorem next (t : ℕ) : value (t + 1) = value t ^^^ count t (value t) := rfl
theorem count_succ (t x : ℕ) : count (t + 1) x = count t x + mark (value t) x := rfl

theorem prior_visits (t x : ℕ) : count t x = ((List.range t).map value).count x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [count_succ, ih, List.range_succ, List.map_append, List.count_append]
    by_cases eq : value t = x <;> simp [mark, eq]

theorem count_mono (x : ℕ) : Monotone (fun t => count t x) :=
  monotone_nat_of_le_succ (fun t => by rw [count_succ]; omega)

/-- Incoming edge labels used at x, reconstructed from the departure counters. -/
def used (k : ℕ) (c : ℕ → ℕ) (x : ℕ) := (range k).filter (fun j => j < c (x ^^^ j))

theorem mem_used {k j x : ℕ} {c : ℕ → ℕ} : j ∈ used k c x ↔ j < k ∧ j < c (x ^^^ j) := by simp [used]

theorem changed {k p j x : ℕ} {c : ℕ → ℕ} (small : c p < k) :
    j ∈ used k (bump c p) x ↔ j ∈ used k c x ∨ (j = c p ∧ p ^^^ j = x) := by
  simp only [mem_used, bump, mark]
  by_cases e : p = x ^^^ j
  · have h := (swap (x := p) (y := x) (j := j)).mpr e.symm
    simp only [if_pos e, h, and_true]
    rw [← e]
    omega
  · have h : p ^^^ j ≠ x := fun h => e (swap.mp h).symm
    simp [e, h]

theorem used_step {k p : ℕ} {c : ℕ → ℕ} (small : c p < k) (x : ℕ) :
    (used k (bump c p) x).card = (used k c x).card + mark (p ^^^ c p) x := by
  by_cases e : p ^^^ c p = x
  · have s : used k (bump c p) x = insert (c p) (used k c x) := by
      ext j
      rw [changed small, mem_insert]
      aesop
    have no : c p ∉ used k c x := by rw [← e, mem_used, cancel]; omega
    simp only [s, card_insert_of_notMem no, mark, if_pos e]
  · have s : used k (bump c p) x = used k c x := by
      ext j
      rw [changed small]
      constructor
      · rintro (h|⟨rfl, h⟩)
        · exact h
        · exact (e h).elim
      · exact Or.inl
    simp [s, mark, e]

theorem used_subset {k x : ℕ} {c : ℕ → ℕ} (h : ∀ y, c y ≤ cap k y) :
    used k c x ⊆ labels k x := by
  intro j hj
  exact mem_labels.mpr (lt_cap.mp ((edge_reverse k x j).mp ((mem_used.mp hj).2.trans_le (h _))))

/-- At time t the walk visits x with exactly rank earlier occurrences of x. -/
def AtVisit (x rank t : ℕ) := value t = x ∧ count t x = rank

theorem visit_exists {n x r : ℕ} (h : r < count n x) : ∃ t < n, AtVisit x r t := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    by_cases lt : r < count n x
    · obtain ⟨t, ht, atv⟩ := ih lt
      exact ⟨t, by omega, atv⟩
    · rw [count_succ] at h
      by_cases eq : value n = x
      · simp [mark, eq] at h
        exact ⟨n, by omega, eq, by omega⟩
      · simp [mark, eq] at h
        exact (lt h).elim

theorem visit_unique {x r a b : ℕ} (ha : AtVisit x r a) (hb : AtVisit x r b) : a = b := by
  have before {t u : ℕ} (h : AtVisit x r t) (le : t < u) : r < count u x := by
    have k : count (t + 1) x = r + 1 := by rw [count_succ, h.1, h.2]; simp [mark]
    exact lt_of_lt_of_le (by omega : r < count (t + 1) x) (count_mono x le)
  by_contra! ne
  rcases lt_or_gt_of_ne ne with lo|hi
  · have l := before ha lo; rw [hb.2] at l; omega
  · have l := before hb hi; rw [ha.2] at l; omega

end XorWalk
