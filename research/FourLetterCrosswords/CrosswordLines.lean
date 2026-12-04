import Mathlib

/-! White runs and the arithmetic of a line of length five times an integer. -/
namespace CrosswordLines
open Finset

abbrev Line := ℕ → Bool

def starts (n : ℕ) (w : Line) : Finset ℕ :=
  (range n).filter fun s => w s = true ∧ (s = 0 ∨ w (s - 1) = false)

def count (n : ℕ) (w : Line) : ℕ := (starts n w).card

def Four (n : ℕ) (w : Line) : Prop :=
  ∀ s ∈ starts n w, s + 3 < n ∧ ∀ i, s ≤ i → i ≤ s + 3 → w i = true

def middle (m : ℕ) : Finset ℕ :=
  (range (5 * m)).filter fun i => 1 ≤ i % 5 ∧ i % 5 ≤ 3

def ends (m : ℕ) : Finset ℕ := {1, 5 * m - 2}

def trimmed (m : ℕ) : Finset ℕ := middle m \ ends m

def outer (m : ℕ) : Finset ℕ := range (5 * m) \ middle m

def deficit (m : ℕ) (w : Line) : ℕ := m - count (5 * m) w

theorem mem_starts {n s : ℕ} {w : Line} :
    s ∈ starts n w ↔ s < n ∧ w s = true ∧ (s = 0 ∨ w (s - 1) = false) := by
  simp [starts]

theorem periodic_sum (f : ℕ → ℕ) (m k : ℕ) :
    (∑ i ∈ range (5 * m + k), f (i % 5)) =
      m * (∑ i ∈ range 5, f (i % 5)) + ∑ i ∈ range k, f (i % 5) := by
  have shift (a i : ℕ) : (5 * a + i) % 5 = i % 5 := by omega
  have chunks (a : ℕ) : (∑ i ∈ range (5 * a), f (i % 5)) =
      a * (∑ i ∈ range 5, f (i % 5)) := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.mul_succ, sum_range_add, ih, Nat.succ_mul a]; simp only [shift]
  rw [sum_range_add, chunks]
  simp only [shift]

theorem middle_card (m : ℕ) : (middle m).card = 3 * m := by
  let f (r : ℕ) := if 1 ≤ r ∧ r ≤ 3 then 1 else 0
  have block : (∑ i ∈ range 5, f (i % 5)) = 3 := by decide
  have h := periodic_sum f m 0
  simp only [Nat.add_zero, block, range_zero, sum_empty] at h
  simpa only [middle, card_filter, f, Nat.mul_comm] using h

theorem ends_card {m : ℕ} (hm : 2 ≤ m) : (ends m).card = 2 :=
  card_pair (by omega)

theorem ends_sub {m : ℕ} (hm : 2 ≤ m) : ends m ⊆ middle m := by
  intro i hi
  simp only [ends, mem_insert, mem_singleton] at hi
  simp only [middle, mem_filter, mem_range]
  rcases hi with rfl | rfl <;> omega

theorem trimmed_card {m : ℕ} (hm : 2 ≤ m) : (trimmed m).card + 2 = 3 * m := by
  simpa only [trimmed, ends_card hm, middle_card] using
    card_sdiff_add_card_eq_card (ends_sub hm)

theorem spaced {n : ℕ} {w : Line} (full : Four n w) {i j : ℕ}
    (hi : i ∈ starts n w) (hj : j ∈ starts n w) (lt : i < j) : i + 5 ≤ j := by
  obtain ⟨_, _, zero | black⟩ := mem_starts.mp hj
  · omega
  · by_contra! near
    have white := (full i hi).2 (j - 1) (by omega) (by omega)
    simp [black] at white

theorem positions {n : ℕ} {w : Line} (full : Four n w) :
    ∃ f : ℕ → ℕ, ∀ j < count n w, f j ∈ starts n w ∧
      5 * j ≤ f j ∧ f j + 5 * (count n w - 1 - j) + 4 ≤ n := by
  let c := count n w
  let ord := (starts n w).orderEmbOfFin (k := c) rfl
  let f (i : ℕ) := if h : i < c then ord ⟨i,h⟩ else 0
  have at_index (i : ℕ) (h : i < c) : f i = ord ⟨i,h⟩ := dif_pos h
  have mem (i : ℕ) (h : i < c) : f i ∈ starts n w := by
    rw [at_index i h]
    exact (starts n w).orderEmbOfFin_mem rfl _
  have gap (i : ℕ) (h : i + 1 < c) : f i + 5 ≤ f (i + 1) := by
    have h₀ : i < c := by omega
    apply spaced full (mem i h₀) (mem (i + 1) h)
    rw [at_index i h₀, at_index (i + 1) h]
    exact ord.strictMono (show (⟨i,h₀⟩ : Fin c) < ⟨i + 1,h⟩ from by simp)
  have travel (j k : ℕ) (h : j + k < c) : f j + 5 * k ≤ f (j + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have old := ih (by omega)
      have next := gap (j + k) (by omega)
      change _ ≤ f (j + k + 1)
      omega
  refine ⟨f, ?_⟩
  intro j hj
  change j < c at hj
  have first := travel 0 j (by omega)
  simp only [Nat.zero_add] at first
  let k := c - 1 - j
  have last : j + k = c - 1 := by dsimp [k]; omega
  have tail := travel j k (by omega)
  rw [last] at tail
  have within := (full (f (c - 1)) (mem _ (by omega))).1
  refine ⟨mem j hj, by omega, ?_⟩
  change f j + 5 * k + 4 ≤ n
  omega

theorem count_le {m : ℕ} {w : Line} (full : Four (5 * m) w) : count (5 * m) w ≤ m := by
  by_contra! bad
  obtain ⟨f, pos⟩ := positions full
  obtain ⟨_,_,bound⟩ := pos 0 (by omega)
  omega

theorem maximal_middle {m : ℕ} {w : Line} (full : Four (5 * m) w)
    (maximal : count (5 * m) w = m) {i : ℕ} (hi : i ∈ middle m) : w i = true := by
  obtain ⟨hin, low, high⟩ := mem_filter.mp hi
  have hin := mem_range.mp hin
  obtain ⟨f, pos⟩ := positions full
  obtain ⟨mem, l, u⟩ := pos (i / 5) (by omega)
  rw [maximal] at u
  exact (full _ mem).2 i (by omega) (by omega)

theorem maximal_gap {m : ℕ} {w : Line} (full : Four (5 * m) w)
    (maximal : count (5 * m) w = m) {j : ℕ} (hj : j < m - 1) :
    w (5 * j + 4) = false ∨ w (5 * j + 5) = false := by
  obtain ⟨f, pos⟩ := positions full
  obtain ⟨mem, l, u⟩ := pos (j + 1) (by omega)
  rw [maximal] at u
  obtain ⟨_,_,zero | black⟩ := mem_starts.mp mem
  · omega
  · have shape : f (j + 1) - 1 = 5 * j + 4 ∨ f (j + 1) - 1 = 5 * j + 5 := by omega
    rcases shape with e | e
    · exact Or.inl (e ▸ black)
    · exact Or.inr (e ▸ black)

end CrosswordLines
