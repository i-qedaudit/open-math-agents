import BlackWitness

/-! Ferland's Question 5 at every square side at least six congruent to two modulo four. -/
namespace MinimumBlackSquares
open BlackBands BlackLower BlackWitness FerlandBounds FerlandRectangles RectGrid
open WeakGrid (Board transpose)

/-- Black-cell counts of boards whose clue score is greatest among all admissible boards. -/
def counts (h w : ℕ) : Set ℕ := {b | ∃ g : Board, Rules h w g ∧
    IsGreatest (scores h w) (clues h w g) ∧ cells h w g=b}

theorem witness (r s : ℕ) : ∃ g : Board, Rules (dim r) (dim s) g ∧
    clues (dim r) (dim s) g=target (r+1) (s+1) ∧ cells (dim r) (dim s) g=minimum r s := by
  cases r with
  | zero => exact ⟨FerlandThin.grid s,FerlandThin.thin_rules s,FerlandThin.thin_score s,thin_count s⟩
  | succ r =>
    cases s with
    | zero =>
      refine ⟨transpose (FerlandThin.grid (r+1)),rules_transpose (FerlandThin.thin_rules _),?_,?_⟩
      · rw [transpose_clues]
        exact (FerlandThin.thin_score (r+1)).trans (Nat.add_comm _ _)
      · rw [cells_transpose,thin_count,minimum_symmetric]
    | succ s =>
      refine ⟨FerlandThick.grid r s,?_,?_,thick_count r s⟩
      · rw [dim_side,dim_side]
        exact FerlandThick.thick_rules r s
      · rw [dim_side,dim_side]
        exact FerlandThick.thick_score r s

theorem least (r s : ℕ) : IsLeast (counts (dim r) (dim s)) (minimum r s) := by
  have top : IsGreatest (scores (dim r) (dim s)) (target (r+1) (s+1)) := by
    rw [dim_side,dim_side]
    exact FerlandRectangles.greatest (by omega) (by omega)
  obtain ⟨g,rules,best,number⟩ := witness r s
  refine ⟨⟨g,rules,best ▸ top,number⟩,?_⟩
  rintro b ⟨board,valid,opt,rfl⟩
  exact lower valid.three (le_antisymm (top.2 opt.1) (opt.2 top.1))

theorem area (r s : ℕ) : minimum r s=(dim r*dim s-36)/4 := by
  have eq : 4*minimum r s+36=dim r*dim s := by unfold minimum dim; ring
  omega

theorem exact_rectangle {h w : ℕ} (hh : 6 ≤ h) (hw : 6 ≤ w) (rh : h%4=2) (rw : w%4=2) :
    IsLeast (counts h w) ((h*w-36)/4) := by
  have a : dim ((h-6)/4)=h := by unfold dim; omega
  have b : dim ((w-6)/4)=w := by unfold dim; omega
  have thm := least ((h-6)/4) ((w-6)/4)
  rwa [area,a,b] at thm

/-- Among maximum-clue American grids of the specified square size, the least black count is exact. -/
theorem exact_square {n : ℕ} (hn : 6 ≤ n) (res : n%4=2) : IsLeast (counts n n) ((n*n-36)/4) :=
  exact_rectangle hn hn res res

theorem ten_by_ten : IsLeast (counts 10 10) 16 := exact_square (by decide) (by decide)
theorem eighteen_by_eighteen : IsLeast (counts 18 18) 72 := exact_square (by decide) (by decide)

end MinimumBlackSquares
