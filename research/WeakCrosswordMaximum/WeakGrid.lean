import WeakLines

/-! A weak grid in Ferland and Pratt's sense satisfies Three+ in each direction. -/
namespace WeakGrid
open Finset WeakLines

abbrev Board := ℕ → ℕ → Bool

def transpose (g : Board) : Board := fun r c => g c r
def Legal (n : ℕ) (g : Board) : Prop :=
  (∀ r < n, Three n (g r)) ∧ (∀ c < n, Three n (transpose g c))

def rowTotal (n : ℕ) (g : Board) : ℕ := ∑ i ∈ range n, count n (g i)
def clues (n : ℕ) (g : Board) : ℕ := rowTotal n g + rowTotal n (transpose g)
def cost (m : ℕ) (g : Board) : ℕ := ∑ i ∈ range (size m), deficit m (g i)
def totalCost (m : ℕ) (g : Board) : ℕ := cost m g + cost m (transpose g)

def maxima (m : ℕ) (g : Board) : Finset ℕ :=
  (range (size m)).filter (fun i => count (size m) (g i) = m)

theorem mem_maxima {m i : ℕ} {g : Board} :
    i ∈ maxima m g ↔ i < size m ∧ count (size m) (g i) = m := by simp [maxima]

theorem legal_transpose {n : ℕ} {g : Board} (h : Legal n g) : Legal n (transpose g) :=
  ⟨h.2,h.1⟩

theorem totalCost_transpose (m : ℕ) (g : Board) :
    totalCost m (transpose g) = totalCost m g := Nat.add_comm ..

theorem score_cost {m : ℕ} {g : Board} (h : Legal (size m) g) :
    clues (size m) g + totalCost m g = 2*(size m*m) := by
  have row (b : Board) (ok : ∀ i < size m, Three (size m) (b i)) :
      rowTotal (size m) b + cost m b = size m*m := by
    have eq (i : ℕ) (hi : i ∈ range (size m)) : count (size m) (b i) + deficit m (b i) = m := by
      have le := count_le (ok i (mem_range.mp hi))
      unfold deficit
      omega
    have t := sum_congr rfl eq
    rw [sum_add_distrib] at t
    simpa [rowTotal,cost] using t
  have a := row g h.1
  have b := row (transpose g) h.2
  unfold clues totalCost
  omega

theorem positive_deficit {m i : ℕ} {g : Board} (h : Legal (size m) g) (hi : i < size m)
    (missing : i ∉ maxima m g) : 1 ≤ deficit m (g i) := by
  have le := count_le (h.1 i hi)
  have ne : count (size m) (g i) ≠ m := fun eq => missing (mem_maxima.mpr ⟨hi,eq⟩)
  unfold deficit
  omega

theorem max_entry {m r c : ℕ} {g : Board} (h : Legal (size m) g)
    (hr : r ∈ maxima m g) (hc : c < size m) : g r c = decide (c%4≠3) := by
  obtain ⟨rn,eq⟩ := mem_maxima.mp hr
  exact maximal_color hc (h.1 r rn) eq

theorem same_residue {m r c : ℕ} {g : Board} (h : Legal (size m) g)
    (hr : r ∈ maxima m g) (hc : c ∈ maxima m (transpose g)) : r%4=3 ↔ c%4=3 := by
  have a := max_entry h hr (mem_maxima.mp hc).1
  have b := max_entry (legal_transpose h) hc (mem_maxima.mp hr).1
  change g r c = _ at b
  by_cases er : r%4=3 <;> by_cases ec : c%4=3 <;> simp_all

theorem alignment {m : ℕ} {g : Board} (h : Legal (size m) g)
    (rows : (maxima m g).Nonempty) (cols : (maxima m (transpose g)).Nonempty) :
    (maxima m g ⊆ special m ∧ maxima m (transpose g) ⊆ special m) ∨
    (maxima m g ⊆ ordinary m ∧ maxima m (transpose g) ⊆ ordinary m) := by
  obtain ⟨r,hr⟩ := rows
  obtain ⟨c,hc⟩ := cols
  by_cases er : r%4=3
  · have ec := (same_residue h hr hc).mp er
    exact Or.inl ⟨fun i hi => mem_special.mpr ⟨(mem_maxima.mp hi).1,(same_residue h hi hc).mpr ec⟩,
      fun j hj => mem_special.mpr ⟨(mem_maxima.mp hj).1,(same_residue h hr hj).mp er⟩⟩
  · have ec := (same_residue h hr hc).not.mp er
    exact Or.inr ⟨fun i hi => mem_ordinary.mpr ⟨(mem_maxima.mp hi).1,(same_residue h hi hc).not.mpr ec⟩,
      fun j hj => mem_ordinary.mpr ⟨(mem_maxima.mp hj).1,(same_residue h hr hj).not.mp er⟩⟩

end WeakGrid
