import WeakUpper
import WeakConstruction

/-! Ferland and Pratt, Maximal Crossword Grids (2019), Conjecture 7.3. -/
namespace WeakCrosswordMaximum
open WeakLines WeakGrid WeakUpper WeakStripes WeakConstruction

/-- Attainable numbers of horizontal and vertical clues for a square satisfying Three+. -/
def scores (n : ℕ) : Set ℕ := {v | ∃ g : Board, Legal n g ∧ clues n g = v}

theorem attaining {m : ℕ} (hm : 4 ≤ m) : target m ∈ scores (size m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have dim : size (4+k) = side (k+2) := by unfold size side; omega
  rw [dim]
  refine ⟨grid (k+2),grid_legal _,?_⟩
  rw [grid_score,target,show 4+k-1=k+3 by omega]
  ring

theorem greatest {m : ℕ} (hm : 4 ≤ m) : IsGreatest (scores (size m)) (target m) := by
  refine ⟨attaining hm,?_⟩
  rintro v ⟨g,h,rfl⟩
  exact upper hm h

/-- The maximum in the original side-length formulation, attained by a legal grid. -/
theorem ferland_pratt_7_3 {n : ℕ} (hn : 15 ≤ n) (residue : n%4=3) :
    IsGreatest (scores n) ((n^2-2*n+5)/2) := by
  let k := (n-15)/4
  have decomp : n=4*k+15 := by dsimp only [k]; omega
  have sideEq : size (4+k)=n := by unfold size; omega
  have algebra : 2*target (4+k)+2*n=n^2+5 := by
    rw [decomp,target,show 4+k-1=k+3 by omega]
    ring
  have bound : 2*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n (by omega)
  have value : target (4+k) = (n^2-2*n+5)/2 := by omega
  simpa only [sideEq,value] using (greatest (m:=4+k) (by omega))

theorem first_beyond_table : IsGreatest (scores 51) 1252 := by
  simpa using ferland_pratt_7_3 (n:=51) (by decide) (by decide)

end WeakCrosswordMaximum
