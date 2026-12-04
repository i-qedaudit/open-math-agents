import SixReversal
import SixSaturated
import SixColumnShape

/-! Row symmetry, the vertical cap, and the two central cells of an occupied column. -/
namespace SixTotals
open Finset RectGrid RectLines FerlandBounds SixColumnShape
open WeakGrid (Board transpose)
open WeakLines (count)

theorem rows {n : ℕ} {g : Board} (ok : Rules 6 n g) : rowScore 6 n g=
    2*(count n (g 0)+count n (g 1)+count n (g 2)) := by
  have p0 : count n (g 5)=count n (g 0) := SixReversal.paired ok (i:=0) (by decide)
  have p1 : count n (g 4)=count n (g 1) := SixReversal.paired ok (i:=1) (by decide)
  have p2 : count n (g 3)=count n (g 2) := SixReversal.paired ok (i:=2) (by decide)
  simp only [rowScore,sum_range_succ,sum_range_zero,Nat.zero_add,p0,p1,p2]
  omega

theorem down {n : ℕ} {g : Board} (ok : Rules 6 n g) : rowScore n 6 (transpose g) ≤ n := by
  unfold rowScore
  calc
    _ ≤ ∑ _i ∈ range n, 1 := sum_le_sum (fun i hi => line_bound (t:=1) (ok.three.2 i (mem_range.mp hi)))
    _ = n := by simp

theorem row_cap {n i : ℕ} {g : Board} (ok : Rules 6 n g) (hi : i<6) :
    count n (g i) ≤ (n+1)/4 := SixSaturated.line_cap (ok.three.1 i hi)

theorem plain_upper {n : ℕ} {g : Board} (ok : Rules 6 n g) : clues 6 n g ≤ n+6*((n+1)/4) := by
  unfold clues
  rw [rows ok]
  have c0 := row_cap ok (i:=0) (by decide)
  have c1 := row_cap ok (i:=1) (by decide)
  have c2 := row_cap ok (i:=2) (by decide)
  have d := down ok
  omega

theorem away {n u j : ℕ} {g : Board} (ok : Rules 6 n g) (small : u<3) (jc : j<n)
    (top : g u j=true) (bottom : g (5-u) j=true) : g 2 j=true ∧ g 3 j=true := by
  have middle (i : ℕ) (pos : i=2 ∨ i=3) : g i j=true :=
    convex (w:=transpose g j) (ok.three.2 j jc) (i:=u) (j:=i) (k:=5-u) (by omega) (by omega)
      top bottom (by omega) (by omega)
  exact ⟨middle _ (Or.inl rfl),middle _ (Or.inr rfl)⟩

theorem white_line {n : ℕ} {w : WeakLines.Line} (hn : 0<n) (white : ∀ i<n, w i=true) : count n w=1 := by
  have shape : WeakLines.starts n w={0} := by
    ext i
    rw [WeakLines.mem_starts,mem_singleton]
    constructor
    · rintro ⟨hi,_,rfl|black⟩
      · rfl
      · have h := white (i-1) (by omega)
        simp [black] at h
    · rintro rfl; exact ⟨hn,white 0 hn,Or.inl rfl⟩
  simp [count,shape]

end SixTotals
