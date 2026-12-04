import BlackBands

/-! Every grid attaining the clue bound has enough black squares in disjoint bands. -/
namespace BlackLower
open Finset BlackBands FerlandBounds RectGrid
open WeakLines (count)
open WeakGrid (Board transpose)

def cells (h w : ℕ) (g : Board) : ℕ :=
  ∑ i ∈ range h, ∑ j ∈ range w, black (g i j)

def minimum (r s : ℕ) : ℕ := dim r*s+6*r

theorem minimum_symmetric (r s : ℕ) : minimum r s=minimum s r := by
  unfold minimum dim
  ring

theorem cells_transpose (h w : ℕ) (g : Board) : cells w h (transpose g)=cells h w g := by
  unfold cells transpose
  exact sum_comm

theorem count_le {r s : ℕ} {g : Board} (legal : Legal 3 (dim r) (dim s) g)
    {i : ℕ} (hi : i<dim r) : count (dim s) (g i) ≤ s+1 := by
  simpa only [dim_side] using line_bound (t:=s+1) (w:=g i) (dim_side s ▸ legal.1 i hi)

theorem row_le {r s : ℕ} {g : Board} (legal : Legal 3 (dim r) (dim s) g) :
    rowScore (dim r) (dim s) g ≤ dim r*(s+1) := by
  calc
    _ ≤ ∑ _i ∈ range (dim r), (s+1) := sum_le_sum fun _ hi => count_le legal (mem_range.mp hi)
    _ = _ := by simp

theorem saturated {r s : ℕ} {g : Board} (legal : Legal 3 (dim r) (dim s) g)
    (optimal : clues (dim r) (dim s) g=target (r+1) (s+1)) :
    ∀ i<dim r, count (dim s) (g i)=s+1 := by
  have opposite := row_le (legal_transpose legal)
  rw [clues,target,←dim_side r,←dim_side s] at optimal
  intro i hi
  by_contra ne
  have strict : rowScore (dim r) (dim s) g<∑ _t ∈ range (dim r), (s+1) :=
    sum_lt_sum (fun _ ht => count_le legal (mem_range.mp ht))
      ⟨i,mem_range.mpr hi,lt_of_le_of_ne (count_le legal hi) ne⟩
  simp only [sum_const,card_range,smul_eq_mul] at strict
  omega

theorem split_cells (r s : ℕ) (g : Board) : cells (dim r) (dim s) g=
    (∑ i ∈ range (dim r), inside s (fun j => black (g i j)))+
    ∑ u ∈ range 6, ∑ i ∈ range (dim r), black (g i (edge s u)) := by
  unfold cells
  rw [sum_congr rfl (fun i _ => partition s (fun j => black (g i j))),sum_add_distrib]
  apply congrArg (fun x => _+x)
  exact sum_comm

theorem lower {r s : ℕ} {g : Board} (legal : Legal 3 (dim r) (dim s) g)
    (optimal : clues (dim r) (dim s) g=target (r+1) (s+1)) :
    minimum r s ≤ cells (dim r) (dim s) g := by
  have rows := saturated legal optimal
  have mirrored : clues (dim s) (dim r) (transpose g)=target (s+1) (r+1) := by
    change rowScore _ _ (transpose g)+rowScore _ _ g=_
    rw [Nat.add_comm]
    exact optimal.trans (Nat.add_comm _ _)
  have cols := saturated (legal_transpose legal) mirrored
  have horizontal : dim r*s ≤ ∑ i ∈ range (dim r), inside s (fun j => black (g i j)) := by
    calc
      _ = ∑ _i ∈ range (dim r), s := by simp
      _ ≤ _ := sum_le_sum fun i hi => inside_lower (legal.1 i (mem_range.mp hi)) (rows i (mem_range.mp hi))
  have vertical (u : ℕ) (hu : u ∈ range 6) : r ≤ ∑ i ∈ range (dim r), black (g i (edge s u)) := by
    have bound := edge_bound s (mem_range.mp hu)
    have le := inside_lower (legal.2 _ bound) (cols _ bound)
    rw [partition]
    exact le.trans (Nat.le_add_right _ _)
  rw [split_cells,minimum]
  apply Nat.add_le_add horizontal
  calc
    6*r = ∑ _u ∈ range 6, r := by simp
    _ ≤ _ := sum_le_sum vertical

end BlackLower
