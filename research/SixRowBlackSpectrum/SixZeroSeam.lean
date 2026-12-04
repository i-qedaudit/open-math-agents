import SixStripUniqueness
import SixTransferSeeds

/-! At width six the only interior seam is the one between a frame and its half-turn. -/
namespace SixZeroSeam
open SixStripUniqueness SixStripExtraction SixStripDrawing SixStripAdmissible SixStripGeometry
open SixColumnCoding SixWhiteColumns SixStripSeams SixStripBits SixStripData SixStripEndpoints SixTransferSeeds
open WeakGrid (Board)

def central (f : ℕ) := overlap (col f 2) (columns[flip (digit f 2)]?.getD 0)

theorem middle (a : Layout 0) : central a.frame=true ↔ Bridge a 2 := by
  let z : Fin 10 := ⟨digit a.frame 2,digit_lt ..⟩
  have upper := (palette a.frame 2).1
  have small := palette_table (⟨flip z,flip_small z⟩ : Fin 10)
  have left (i : Fin 6) : draw a i 2=mask z i := front a i 2 (by decide)
  have right (i : Fin 6) : draw a i 3=mask ⟨flip z,flip_small z⟩ i :=
    (rear a i 0 (by decide)).trans (flip_palette z i).symm
  change overlap (col a.frame 2) (columns[flip z]?.getD 0)=true ↔ _
  rw [overlap_iff upper small.1]
  constructor
  · rintro ⟨i,p,q⟩
    exact ⟨i,(left i).trans p,(right i).trans q⟩
  · rintro ⟨i,p,q⟩
    exact ⟨i,(left i).symm.trans p,(right i).symm.trans q⟩

theorem valid_zero {a : Layout 0} (v : Consistent a) (center : central a.frame=true) :
    SixStripBoard.Local 0 (draw a) := by
  have head (j : ℕ) (hj : j<2) : Bridge a j := by
    obtain ⟨i,live⟩ := (all_columns a (by unfold BlackBands.dim; omega : j<BlackBands.dim 0)).1
    have w := (front a i j (by omega)).symm
    have p := (frame_semantics _).mp v.frameOK i
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact ⟨i,live,(front a i 1 (by decide)).trans (p.1 (w ▸ live))⟩
    · exact ⟨i,live,(front a i 2 (by decide)).trans (p.2 (w ▸ live))⟩
  refine ⟨fun i hi => ⟨_,records v ⟨i,hi⟩⟩,fun j hj => (mask_table _).mp (all_columns a hj),?_,rotation v⟩
  intro j hj
  have h : Bridge a j := by
    rcases lt_trichotomy j 2 with lo|eq|hi
    · exact head _ lo
    · subst j; exact (middle a).mp center
    · exact reverse_bridge v (k:=4-j) (by unfold BlackBands.dim at *; omega) (head _ (by omega))
  obtain ⟨i,left,right⟩ := h
  exact ⟨i,i.isLt,left,right⟩

theorem recovered_central {g : Board} (v : SixStripBoard.Local 0 g) : central (extract v).frame=true := by
  apply (middle _).mpr
  obtain ⟨i,hi,left,right⟩ := v.seams 2 (by decide)
  exact ⟨⟨i,hi⟩,(recovered v ⟨i,hi⟩ (by decide : 2<BlackBands.dim 0)).trans left,
    (recovered v ⟨i,hi⟩ (by decide : 3<BlackBands.dim 0)).trans right⟩

end SixZeroSeam
