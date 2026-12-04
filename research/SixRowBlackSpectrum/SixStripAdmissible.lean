import SixStripGeometry

/-! Every compatible nonempty band word draws a connected optimal grid. -/
namespace SixStripAdmissible
open SixWhiteColumns SixStripData SixStripBits SixStripSeams SixColumnCoding
open SixStripDrawing SixStripGeometry BlackBands FerlandBounds

def Bridge {s : ℕ} (a : Layout s) (j : ℕ) :=
  ∃ i : Fin 6, draw a i j=true ∧ draw a i (j+1)=true

theorem boundary_bridge {s : ℕ} {a : Layout s} (v : Consistent a) (hs : 0<s) {j : ℕ} (hj : j<3) : Bridge a j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · obtain ⟨i,live⟩ := (all_columns a (by unfold dim; omega : 0<dim s)).1
    have next := ((frame_semantics _).mp v.frameOK i).1 ((front _ _ _ (by decide : 0<3)) ▸ live)
    exact ⟨i,live,(front a i 1 (by decide)).trans next⟩
  · obtain ⟨i,live⟩ := (all_columns a (by unfold dim; omega : 1<dim s)).1
    have next := ((frame_semantics _).mp v.frameOK i).2 ((front _ _ _ (by decide : 1<3)) ▸ live)
    exact ⟨i,live,(front a i 2 (by decide)).trans next⟩
  · obtain ⟨i,left,right⟩ := ((starts_semantics ..).mp (v.initial hs)).1
    exact ⟨i,(front a i 2 (by decide)).trans left,(inner a i hs (by decide : 0<4)).trans right⟩

theorem reverse_bridge {s j k : ℕ} {a : Layout s} (v : Consistent a) (eq : j+k+2=dim s)
    (h : Bridge a k) : Bridge a j := by
  obtain ⟨i,left,right⟩ := h
  have first := (rotation v i i.isLt (k+1) (by omega)).trans right
  have second := (rotation v i i.isLt k (by omega)).trans left
  rw [show dim s-1-(k+1)=j by omega] at first
  rw [show dim s-1-k=j+1 by omega] at second
  exact ⟨reverseRow i,first,second⟩

theorem all_bridges {s : ℕ} {a : Layout s} (v : Consistent a) (hs : 0<s) {j : ℕ}
    (hj : j+1<dim s) : Bridge a j := by
  by_cases frontC : j<3
  · exact boundary_bridge v hs frontC
  by_cases right : 3+4*s-1 ≤ j
  · let k := dim s-2-j
    have eq : j+k+2=dim s := by dsimp [k]; omega
    have small : k<3 := by dsimp [k]; unfold dim; omega
    exact reverse_bridge v eq (boundary_bridge v hs small)
  let t := (j-3)/4
  let d := (j-3)%4
  have ht : t<s := by dsimp [t]; omega
  have hd : d<4 := Nat.mod_lt _ (by decide)
  have eq : j=index t d := by dsimp [index,t,d]; omega
  by_cases last : d=3
  · have next : t+1<s := by unfold index at eq; omega
    obtain ⟨i,left,rgt⟩ := ((ordered_semantics ..).mp (v.joins _ next)).1
    rw [eq,last]
    refine ⟨i,(inner a i ht (by decide)).trans left,?_⟩
    rw [show index t 3+1=index (t+1) 0 by unfold index; omega]
    exact (inner a i next (by decide)).trans rgt
  · obtain ⟨ab,bc,cd⟩ := ((band_semantics _).mp (v.bandOK t ht)).1
    have path : step (col (a.bands t) d) (col (a.bands t) (d+1)) := by
      rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with z|z|z <;> rw [z] <;> assumption
    obtain ⟨i,left,rgt⟩ := path
    rw [eq]
    refine ⟨i,(inner a i ht hd).trans left,?_⟩
    rw [show index t d+1=index t (d+1) by unfold index; omega]
    exact (inner a i ht (by omega)).trans rgt

theorem admissible {s : ℕ} {a : Layout s} (hs : 0<s) (v : Consistent a) : SixStripBoard.Local s (draw a) := by
  refine ⟨fun i hi => ⟨_,records v ⟨i,hi⟩⟩,fun j hj => (mask_table _).mp (all_columns a hj),?_,rotation v⟩
  intro j hj
  obtain ⟨i,left,right⟩ := all_bridges v hs hj
  exact ⟨i,i.isLt,left,right⟩

end SixStripAdmissible
