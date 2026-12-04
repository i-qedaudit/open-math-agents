import SixBandProfile
import SixWhiteColumns
import FerlandRectangles

/-! A six-row grid is optimal exactly when it has the local row, column and seam data. -/
namespace SixStripBoard
open SixBandProfile SixWhiteColumns BlackBands BlackLower RigidityProfile
open FerlandBounds RectGrid
open WeakGrid (Board transpose)
open WeakLines (count starts mem_starts)

structure Local (s : ℕ) (g : Board) : Prop where
  rows : ∀ i<6, ∃ b : Bands s, Records b (g i)
  cols : ∀ j<dim s, ∃ m ∈ columns, paints m (fun i => g i j)
  seams : ∀ j, j+1<dim s → ∃ i<6, g i j=true ∧ g i (j+1)=true
  turn : Symmetric 6 (dim s) g

theorem local_of_optimal {s : ℕ} {g : Board} (ok : Rules 6 (dim s) g)
    (opt : clues 6 (dim s) g=target 1 (s+1)) : Local s g := by
  have rwds := saturated (r:=0) (s:=s) ok.three opt
  have alt : clues (dim s) (dim 0) (transpose g)=target (s+1) (0+1) :=
    (Nat.add_comm ..).trans (opt.trans (Nat.add_comm ..))
  have cwds := saturated (r:=s) (s:=0) (g:=transpose g) (legal_transpose ok.three) alt
  have admissible (j : ℕ) (hj : j<dim s) : test (fun i => g i j) := by
    apply (line_test (transpose g j)).mp
    refine ⟨ok.three.2 j hj,?_⟩
    have one : count 6 (transpose g j)=1 := cwds j hj
    obtain ⟨i,hi⟩ : (starts 6 (transpose g j)).Nonempty := Finset.card_pos.mp (by change 0<count _ _; omega)
    obtain ⟨bound,white,_⟩ := mem_starts.mp hi
    exact ⟨i,bound,white⟩
  refine ⟨?_,fun j hj => (mask_table _).mp (admissible j hj),
    (intersections (by unfold dim; omega) admissible).mp ok.connected,ok.turn⟩
  intro i hi
  obtain ⟨p,hp⟩ := exists_profile (ok.three.1 i hi) (rwds i hi)
  exact ⟨Bands.ofProfile p,from_reads hp⟩

theorem optimal_of_local {s : ℕ} {g : Board} (data : Local s g) :
    Rules 6 (dim s) g ∧ clues 6 (dim s) g=target 1 (s+1) := by
  have rows (i : ℕ) (hi : i<6) :
      RectLines.Minimum 3 (dim s) (g i) ∧ count (dim s) (g i)=s+1 := by
    obtain ⟨b,hb⟩ := data.rows i hi
    exact realize hb
  have cols (j : ℕ) (hj : j<dim s) : test (fun i => g i j) := (mask_table _).mpr (data.cols j hj)
  refine ⟨⟨⟨fun i hi => (rows i hi).1,fun j hj => ((line_test (transpose g j)).mpr (cols j hj)).1⟩,
    data.turn,(intersections (by unfold dim; omega) cols).mpr data.seams⟩,?_⟩
  rw [dim_side]
  apply attains (a:=1) (b:=s+1) (g:=g)
  · simpa only [←dim_side s,show side 1=6 by rfl] using fun i (hi : i<6) => (rows i hi).2
  · simpa only [←dim_side s,show side 1=6 by rfl] using fun j (hj : j<dim s) => one (w:=transpose g j) (cols j hj)

theorem equivalence {s : ℕ} {g : Board} : Local s g ↔
    Rules 6 (dim s) g ∧ IsGreatest (scores 6 (dim s)) (clues 6 (dim s) g) := by
  have best : IsGreatest (scores 6 (dim s)) (target 1 (s+1)) := by
    rw [dim_side]
    exact FerlandRectangles.greatest (a:=1) (b:=s+1) (by decide) (by omega)
  constructor
  · intro data
    obtain ⟨ok,score⟩ := optimal_of_local data
    exact ⟨ok,score.symm ▸ best⟩
  · rintro ⟨ok,maximal⟩
    exact local_of_optimal ok (le_antisymm (best.2 maximal.1) (maximal.2 best.1))

end SixStripBoard
