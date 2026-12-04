import FerlandMarks
import FerlandColumns

/-! Six-row optimal grids with two reflected, staggered patterns of interior marks. -/
namespace FerlandThin
open FerlandBounds FerlandWalks FerlandColumns FerlandMarks FerlandHoles RectGrid
open WeakGrid (Board transpose)

def grid (s : ℕ) : Board := fun i j =>
  if i<3 then line (marks s false) j else line (marks s true) j

theorem row_eq (s i : ℕ) : grid s i=line (marks s (decide (3 ≤ i))) := by
  funext j
  by_cases small : i<3
  · simp [grid,small,show ¬3 ≤ i by omega]
  · simp [grid,small,show 3 ≤ i by omega]

theorem col_eq (s j : ℕ) : transpose (grid s) j=band (line (marks s false) j) (line (marks s true) j) := rfl

theorem col_live (s j : ℕ) : line (marks s false) j=true ∨ line (marks s true) j=true := by
  simp only [line,decide_eq_true_eq]
  by_cases h : j ∈ marks s false
  · right
    intro other
    have := apart h other
    omega
  · exact Or.inl h

theorem legal (s : ℕ) : Legal 3 6 (width s) (grid s) := by
  constructor
  · intro i _; rw [row_eq]; exact (row_profile _ _).1
  · intro j _; rw [col_eq]; exact (band_profile _ _ (col_live s j)).1

theorem reflect_color {s j : ℕ} (lower : Bool) (hj : j<width s) :
    line (marks s (!lower)) (width s-1-j)=line (marks s lower) j :=
  Bool.decide_congr (not_congr (reflected_mem lower hj))

theorem turn (s : ℕ) : Symmetric 6 (width s) (grid s) := by
  intro i hi j hj
  by_cases small : i<3
  · simpa [grid,small,show ¬6-1-i<3 by omega] using reflect_color false hj
  · simpa [grid,small,show 6-1-i<3 by omega] using reflect_color true hj

theorem col_interval {s i j k : ℕ} (a : cell 6 (width s) (grid s) (i,k))
    (b : cell 6 (width s) (grid s) (j,k)) :
    Walk (cell 6 (width s) (grid s)) (i,k) (j,k) := by
  obtain ⟨ai,ak,aw⟩ := a
  obtain ⟨bj,_,bw⟩ := b
  change i<6 at ai
  change j<6 at bj
  change grid s i k=true at aw
  change grid s j k=true at bw
  apply vertical
  intro t low high
  refine ⟨by dsimp; omega,ak,?_⟩
  change grid s t k=true
  by_cases ht : t<3
  · rcases (show i<3 ∨ j<3 by omega) with h|h
    · simpa [grid,ht,h] using aw
    · simpa [grid,ht,h] using bw
  · rcases (show ¬i<3 ∨ ¬j<3 by omega) with h|h
    · simpa [grid,ht,h] using aw
    · simpa [grid,ht,h] using bw

theorem bridge {s j : ℕ} (hj : j+1<width s) :
    ∃ i, cell 6 (width s) (grid s) (i,j) ∧ cell 6 (width s) (grid s) (i,j+1) := by
  by_cases top : j ∈ marks s false ∨ j+1 ∈ marks s false
  · have outside (t : ℕ) (lo : j ≤ t) (hi : t ≤ j+1) : t ∉ marks s true := by
      intro inside
      rcases top with h|h <;> have := apart h inside <;> omega
    exact ⟨3,⟨by change 3<6; decide,by dsimp; omega,decide_eq_true (outside j (by omega) (by omega))⟩,
      ⟨by change 3<6; decide,hj,decide_eq_true (outside (j+1) (by omega) (by omega))⟩⟩
  · exact ⟨0,⟨by change 0<6; decide,by dsimp; omega,decide_eq_true (fun h => top (Or.inl h))⟩,
      ⟨by change 0<6; decide,hj,decide_eq_true (fun h => top (Or.inr h))⟩⟩

theorem connected (s : ℕ) : Connected (cell 6 (width s) (grid s)) := by
  apply column_chain _ (fun _ _ _ => col_interval) (fun _ => bridge)
  refine ⟨by decide,by dsimp [width]; omega,?_⟩
  apply decide_eq_true
  intro h
  obtain ⟨i,hi,eq⟩ := mem_marks.mp h
  have room := mark_room false hi
  omega

theorem thin_rules (s : ℕ) : Rules 6 (width s) (grid s) := ⟨legal s,turn s,connected s⟩

theorem thin_score (s : ℕ) : clues 6 (width s) (grid s)=target 1 (s+1) := by
  change clues (side 1) (side (s+1)) (grid s)=_
  apply attains
  · intro i _; rw [row_eq]; exact (row_profile _ _).2
  · intro j _; rw [col_eq]; exact (band_profile _ _ (col_live s j)).2

end FerlandThin
