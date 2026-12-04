import SixMarks
import SixConnected

/-! Every width from five admits a connected symmetric grid with n+6 floor((n-1)/4) clues. -/
namespace SixConstruction
open WeakGrid (Board transpose)
open WeakLines (count)
open FerlandBounds FerlandColumns FerlandHoles SixMarks SixConnected RectGrid Finset

def grid (s d : ℕ) : Board := fun i j =>
  if i<3 then line (marks s d false) j else line (marks s d true) j

theorem row_eq (s d i : ℕ) : grid s d i=line (marks s d (decide (3 ≤ i))) := by
  funext j
  by_cases small : i<3
  · simp [grid,small,show ¬3 ≤ i by omega]
  · simp [grid,small,show 3 ≤ i by omega]

theorem column (s d j : ℕ) : RectLines.Minimum 3 6 (transpose (grid s d) j) ∧
    count 6 (transpose (grid s d) j)=1 := by
  apply band_profile
  simp only [line,decide_eq_true_eq]
  by_cases h : j ∈ marks s d false
  · right
    intro other
    have := apart h other
    omega
  · exact Or.inl h

theorem reflect_color {s d j : ℕ} (lower : Bool) (hj : j<width s d) :
    line (marks s d (!lower)) (width s d-1-j)=line (marks s d lower) j :=
  Bool.decide_congr (not_congr (reflected_mem lower hj))

theorem symmetric (s d : ℕ) : Symmetric 6 (width s d) (grid s d) := by
  intro i hi j hj
  by_cases small : i<3
  · simpa [grid,small,show ¬6-1-i<3 by omega] using reflect_color false hj
  · simpa [grid,small,show 6-1-i<3 by omega] using reflect_color true hj

theorem bridge (s d j : ℕ) : ∃ i<6, grid s d i j=true ∧ grid s d i (j+1)=true := by
  by_cases top : j ∈ marks s d false ∨ j+1 ∈ marks s d false
  · have outside (t : ℕ) (lo : j ≤ t) (hi : t ≤ j+1) : t ∉ marks s d true := by
      intro inside
      rcases top with h|h <;> have := apart h inside <;> omega
    exact ⟨3,by decide,decide_eq_true (outside j (by omega) (by omega)),
      decide_eq_true (outside (j+1) (by omega) (by omega))⟩
  · exact ⟨0,by decide,decide_eq_true (fun h => top (Or.inl h)),decide_eq_true (fun h => top (Or.inr h))⟩

theorem rules (s d : ℕ) : Rules 6 (width s d) (grid s d) := by
  refine ⟨⟨?_,fun j _ => (column s d j).1⟩,symmetric s d,?_⟩
  · intro i _
    rw [row_eq]
    exact (SixMarks.profile s d _).1
  · apply by_columns (fun j _ => (column s d j).1) _ (fun j _ => bridge s d j)
    refine ⟨by decide,by dsimp [width]; omega,?_⟩
    apply decide_eq_true
    intro h
    obtain ⟨i,hi,eq⟩ := mem_marks.mp h
    have room := mark_room d false hi
    omega

theorem score (s d : ℕ) : clues 6 (width s d) (grid s d)=width s d+6*(s+1) := by
  have row (i : ℕ) : count (width s d) (grid s d i)=s+1 := by
    rw [row_eq]; exact (SixMarks.profile s d _).2
  unfold clues rowScore
  simp [row,fun j => (column s d j).2,Nat.add_comm]

theorem baseline {n : ℕ} (hn : 5 ≤ n) : n+6*((n-1)/4) ∈ scores 6 n := by
  let s := (n-5)/4
  let d := (n-5)%4
  have eq : width s d=n := by dsimp [width,s,d]; omega
  have cnt : s+1=(n-1)/4 := by dsimp [s]; omega
  have wit : width s d+6*(s+1) ∈ scores 6 (width s d) := ⟨grid s d,rules s d,score s d⟩
  rwa [eq,cnt] at wit

end SixConstruction
