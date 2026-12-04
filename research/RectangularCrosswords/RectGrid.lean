import RectLines
import WeakGrid

/-! Rectangular boards and the deficit relative to the largest possible line counts. -/
namespace RectGrid
open Finset RectResidues RectLines
open WeakLines (Line count)
open WeakGrid (Board transpose)

def Legal (k h w : ℕ) (g : Board) : Prop :=
  (∀ i<h, Minimum k w (g i)) ∧ (∀ j<w, Minimum k h (transpose g j))

def rowScore (h w : ℕ) (g : Board) : ℕ := ∑ i ∈ range h, count w (g i)
def clues (h w : ℕ) (g : Board) : ℕ := rowScore h w g + rowScore w h (transpose g)
def cost (k r c : ℕ) (g : Board) : ℕ := ∑ i ∈ range (span k r), loss k c (g i)
def totalCost (k r c : ℕ) (g : Board) : ℕ := cost k r c g+cost k c r (transpose g)
def maxima (k r c : ℕ) (g : Board) : Finset ℕ :=
  (range (span k r)).filter (fun i => count (span k c) (g i)=c+1)

/-- The side parameter counts separator coordinates in a completely filled line. -/
def Eligible (k t : ℕ) : Prop := 2 ≤ k ∧ k ≤ t ∧ (3 ≤ k ∨ 4 ≤ t)

theorem eligible_three {k t : ℕ} (h : Eligible k t) : 3 ≤ t := by rcases h with ⟨_,_,_ | _⟩ <;> omega

theorem mem_maxima {k r c i : ℕ} {g : Board} :
    i ∈ maxima k r c g ↔ i<span k r ∧ count (span k c) (g i)=c+1 := by simp [maxima]

theorem legal_transpose {k h w : ℕ} {g : Board} (ok : Legal k h w g) : Legal k w h (transpose g) :=
  ⟨ok.2,ok.1⟩

theorem cost_transpose (k r c : ℕ) (g : Board) :
    totalCost k c r (transpose g)=totalCost k r c g := Nat.add_comm ..

theorem score_cost {k r c : ℕ} {g : Board} (h : Legal k (span k r) (span k c) g) :
    clues (span k r) (span k c) g + totalCost k r c g = span k r*(c+1) + span k c*(r+1) := by
  have row (a b : ℕ) (p : Board) (ok : ∀ i < span k a, Minimum k (span k b) (p i)) :
      rowScore (span k a) (span k b) p+cost k a b p=span k a*(b+1) := by
    have point (i : ℕ) (hi : i ∈ range (span k a)) : count (span k b) (p i)+loss k b (p i)=b+1 := by
      have le := count_bound (ok i (mem_range.mp hi))
      unfold loss
      omega
    have eq := sum_congr rfl point
    rw [sum_add_distrib] at eq
    simpa [rowScore,cost] using eq
  have a := row r c g h.1
  have b := row c r (transpose g) h.2
  unfold clues totalCost
  omega

theorem loss_pos {k r c i : ℕ} {g : Board} (h : Legal k (span k r) (span k c) g)
    (hi : i<span k r) (absent : i ∉ maxima k r c g) : 1 ≤ loss k c (g i) := by
  have le := count_bound (h.1 i hi)
  have ne : count (span k c) (g i) ≠ c+1 := fun eq => absent (mem_maxima.mpr ⟨hi,eq⟩)
  unfold loss
  omega

theorem max_entry {k r c i j : ℕ} {g : Board} (ok : Legal k (span k r) (span k c) g)
    (hi : i ∈ maxima k r c g) (hj : j<span k c) : g i j=decide (j%(k+1) ≠ k) := by
  obtain ⟨rn,eq⟩ := mem_maxima.mp hi
  exact maximal_color hj (ok.1 i rn) eq

theorem same_residue {k r c i j : ℕ} {g : Board} (ok : Legal k (span k r) (span k c) g)
    (hi : i ∈ maxima k r c g) (hj : j ∈ maxima k c r (transpose g)) :
    i%(k+1)=k ↔ j%(k+1)=k := by
  have a := max_entry ok hi (mem_maxima.mp hj).1
  have b := max_entry (legal_transpose ok) hj (mem_maxima.mp hi).1
  change g i j = _ at b
  by_cases er : i%(k+1)=k <;> by_cases ec : j%(k+1)=k <;> simp_all

theorem alignment {k r c : ℕ} {g : Board} (h : Legal k (span k r) (span k c) g)
    (rows : (maxima k r c g).Nonempty) (cols : (maxima k c r (transpose g)).Nonempty) :
    (maxima k r c g ⊆ separators k r ∧ maxima k c r (transpose g) ⊆ separators k c) ∨
    (maxima k r c g ⊆ ordinary k r ∧ maxima k c r (transpose g) ⊆ ordinary k c) := by
  obtain ⟨i,hi⟩ := rows
  obtain ⟨j,hj⟩ := cols
  by_cases er : i%(k+1)=k
  · have ec := (same_residue h hi hj).mp er
    exact Or.inl ⟨fun _ hx => mem_separators.mpr ⟨(mem_maxima.mp hx).1,(same_residue h hx hj).mpr ec⟩,
      fun _ hx => mem_separators.mpr ⟨(mem_maxima.mp hx).1,(same_residue h hi hx).mp er⟩⟩
  · have ec := (same_residue h hi hj).not.mp er
    exact Or.inr ⟨fun _ hx => mem_ordinary.mpr ⟨(mem_maxima.mp hx).1,(same_residue h hx hj).not.mpr ec⟩,
      fun _ hx => mem_ordinary.mpr ⟨(mem_maxima.mp hx).1,(same_residue h hi hx).not.mp er⟩⟩

end RectGrid
