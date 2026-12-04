import BlackLower
import FerlandRectangles

/-! Counting the black squares of the periodic construction and the six-row construction. -/
namespace BlackWitness
open Finset BlackBands BlackLower FerlandBounds FerlandThick FerlandPeriodic
open WeakGrid (Board transpose)

theorem clip_index {s t d : ℕ} (ht : t<s+1) (hd : d<4) :
    clip (limit s) (index t d)=1+4*t+d := by
  unfold clip limit index
  omega

theorem clip_edge {s u : ℕ} (hu : u<6) :
    clip (limit s) (edge (s+1) u)=if u<3 then 0 else limit s := by
  unfold clip edge limit
  split <;> omega

theorem stripe_band {s t z : ℕ} (ht : t<s+1) (hz : z<4) :
    band (fun j => black (stripe (limit s) z j)) t=1 := by
  unfold band
  have eq (d : ℕ) (hd : d ∈ range 4) :
      black (stripe (limit s) z (index t d))=black (decide ((1+d)%4 ≠ z)) := by
    unfold stripe
    rw [clip_index ht (mem_range.mp hd),show (1+4*t+d)%4=(1+d)%4 by omega]
  rw [sum_congr rfl eq]
  interval_cases z <;> decide

theorem white_corner {r s u v : ℕ} (hu : u<6) (hv : v<6) :
    grid r s (edge (r+1) v) (edge (s+1) u)=true := by
  change decide (clip (limit s) _%4 ≠ FerlandTile.phase (clip (limit r) _))=true
  rw [clip_edge hu,clip_edge hv,decide_eq_true_eq]
  unfold FerlandTile.phase limit
  split_ifs <;> omega

theorem thick_count (r s : ℕ) :
    cells (dim (r+1)) (dim (s+1)) (grid r s)=minimum (r+1) (s+1) := by
  let g := grid r s
  have row (i : ℕ) : inside (s+1) (fun j => black (g i j))=s+1 := by
    unfold inside
    have one (t : ℕ) (ht : t ∈ range (s+1)) : band (fun j => black (g i j)) t=1 := by
      rw [show g i=stripe (limit s) (FerlandTile.phase (clip (limit r) i)) by rfl]
      exact stripe_band (mem_range.mp ht) (FerlandTile.phase_bound _)
    rw [sum_congr rfl one]
    simp
  have column (u : ℕ) (hu : u ∈ range 6) :
      ∑ i ∈ range (dim (r+1)), black (g i (edge (s+1) u))=r+1 := by
    let j := edge (s+1) u
    have inside_one (t : ℕ) (ht : t ∈ range (r+1)) : band (fun i => black (g i j)) t=1 := by
      change band (fun i => black (transpose (grid r s) j i)) t=1
      rw [FerlandThick.col_eq]
      exact stripe_band (mem_range.mp ht) (FerlandTile.inverse_bound _)
    have zero (v : ℕ) (hv : v ∈ range 6) : black (g (edge (r+1) v) j)=0 := by
      rw [show g (edge (r+1) v) j=true from white_corner (mem_range.mp hu) (mem_range.mp hv)]
      rfl
    change (∑ i ∈ range (dim (r+1)), black (g i j))=r+1
    rw [partition,inside,outside,sum_congr rfl inside_one,sum_congr rfl zero]
    simp
  change cells _ _ g=_
  rw [split_cells,sum_congr rfl (fun i _ => row i),sum_congr rfl column]
  simp [minimum]

theorem thin_row (s i : ℕ) :
    ∑ j ∈ range (dim s), black (FerlandThin.grid s i j)=s := by
  rw [FerlandThin.row_eq]
  let marks := FerlandMarks.marks s (decide (3 ≤ i))
  have inside (j : ℕ) (hj : j ∈ marks) : j<dim s := by
    obtain ⟨t,ht,rfl⟩ := FerlandMarks.mem_marks.mp hj
    have room := (FerlandMarks.mark_room (decide (3 ≤ i)) ht).2
    unfold FerlandMarks.width at room
    unfold dim
    omega
  have membership : (range (dim s)).filter (fun j => j ∈ marks)=marks := by
    ext j
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    exact inside _
  have val (j : ℕ) : black (FerlandHoles.line marks j)=(if j ∈ marks then 1 else 0) := by
    by_cases hj : j ∈ marks <;> simp [black,FerlandHoles.line,hj]
  change (∑ j ∈ range (dim s), black (FerlandHoles.line marks j))=s
  simp_rw [val]
  rw [sum_boole,membership]
  simp [marks,FerlandMarks.marks,card_image_of_injective _ (FerlandMarks.mark_inj ..)]

theorem thin_count (s : ℕ) : cells (dim 0) (dim s) (FerlandThin.grid s)=minimum 0 s := by
  unfold cells minimum
  rw [sum_congr rfl (fun i _ => thin_row s i)]
  simp

end BlackWitness
