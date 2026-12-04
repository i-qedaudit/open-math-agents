import RigidityFill
import RigidityFinite
import FerlandRectangles

/-! The two boundary bands determine every optimum rectangular grid in this residue class. -/
namespace RigidityOnly
open RigidityFill RigidityFinite RigidityProjection RigidityDesign BlackBands FerlandBounds RectGrid
open WeakGrid (Board transpose)

theorem only_designs {r s : ℕ} {g : Board} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (rules : Rules (dim r) (dim s) g) (opt : clues (dim r) (dim s) g=target (r+1) (s+1)) :
    ∃ k<32, Same (dim r) (dim s) g (grid (dim r) (dim s) k) := by
  let h := dim r
  let w := dim s
  obtain ⟨k,hk,pattern⟩ := projection_matches hr hs (optimum_projection hr hs rules opt)
    (RigidityCorners.clear_projected hr hs rules)
  have edges {i j : ℕ} (hi : i<dim (kept r)) (hj : j<dim (kept s)) :
      g (embed r i) (embed s j)=grid h w k (embed r i) (embed s j) := by
    have eq := pattern i hi j hj
    simpa only [restrictBoard,h,w,grid,embed_tag hr hi,embed_tag hs hj] using eq
  have rows := BlackLower.saturated rules.three opt
  have alt : clues (dim s) (dim r) (transpose g)=target (s+1) (r+1) :=
    (Nat.add_comm ..).trans (opt.trans (Nat.add_comm ..))
  have cols := BlackLower.saturated (legal_transpose rules.three) alt
  have horizontal {i : ℕ} (hi : i<dim (kept r)) :
      ∀ j<w, g (embed r i) j=grid h w k (embed r i) j := by
    apply line_eq hs (rules.three.1 _ (embed_bound hi)) (rows _ (embed_bound hi)) _ (fun _ hj => edges hi hj)
    intro big
    have tagBound := tag_lt (by unfold dim; omega) (embed_bound hi)
    exact anchor_of_table big (horizontal_table ⟨k,hk⟩ ⟨_,tagBound⟩)
  refine ⟨k,hk,?_⟩
  intro i hi j hj
  have vertical : ∀ v<h, g v j=grid h w k v j := by
    apply line_eq (v:=fun i => grid h w k i j) hr (rules.three.2 j hj) (cols j hj) _ (fun _ hv => horizontal hv j hj)
    intro big
    have tagBound := tag_lt (by unfold dim; omega) hj
    exact anchor_of_table big (vertical_table ⟨k,hk⟩ ⟨_,tagBound⟩)
  exact vertical i hi

theorem optimal_is_design {r s : ℕ} {g : Board} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (rules : Rules (dim r) (dim s) g)
    (greatest : IsGreatest (scores (dim r) (dim s)) (clues (dim r) (dim s) g)) :
    ∃ k<32, Same (dim r) (dim s) g (grid (dim r) (dim s) k) := by
  have top : IsGreatest (scores (dim r) (dim s)) (target (r+1) (s+1)) := by
    rw [dim_side,dim_side]
    exact FerlandRectangles.greatest (by omega) (by omega)
  exact only_designs hr hs rules (le_antisymm (top.2 greatest.1) (greatest.2 top.1))

end RigidityOnly
