import SixStripGeometry
import SixReadBands

/-! Recover the strip names from a labeled optimal board and draw its exact colors back. -/
namespace SixStripExtraction
open SixColumnCoding SixWhiteColumns SixStripData SixStripDrawing SixStripGeometry
open SixStripBoard SixStripBits BlackBands
open WeakGrid (Board)

def named {s : ℕ} {g : Board} (v : Local s g) (j : ℕ) : Fin 10 :=
  if hj : j<dim s then ⟨code (fun i => g i j),by
    obtain ⟨z,eq,_⟩ := decode_code _ ((mask_table _).mpr (v.cols j hj))
    rw [←eq]
    exact z.isLt⟩ else 0

theorem named_paints {s : ℕ} {g : Board} (v : Local s g) {j : ℕ} (hj : j<dim s) (i : Fin 6) :
    mask (named v j) i=g i j := by
  obtain ⟨z,eq,paint⟩ := decode_code _ ((mask_table _).mpr (v.cols j hj))
  have same : named v j=z := Fin.ext (by simpa [named,hj] using eq.symm)
  rw [same]
  exact (paint i).symm

def frontTypes {s : ℕ} {g : Board} (v : Local s g) (d : Fin 3) := named v d
def bandTypes {s : ℕ} {g : Board} (v : Local s g) (t : ℕ) (d : Fin 4) := named v (index t d)

def extract {s : ℕ} {g : Board} (v : Local s g) : Layout s where
  frame := pack3 (frontTypes v 0) (frontTypes v 1) (frontTypes v 2)
  bands t := pack4 (bandTypes v t 0) (bandTypes v t 1) (bandTypes v t 2) (bandTypes v t 3)

theorem frame_code {s : ℕ} {g : Board} (v : Local s g) (i : Fin 6) (d : Fin 3) :
    bit (extract v).frame i d=g i d := by
  unfold bit col
  rw [show digit (extract v).frame d=frontTypes v d from digits3 (frontTypes v) d]
  exact named_paints v (by have := d.isLt; unfold dim; omega) i

theorem band_code {s : ℕ} {g : Board} (v : Local s g) (i : Fin 6) {t : ℕ} (ht : t<s) (d : Fin 4) :
    bit ((extract v).bands t) i d=g i (index t d) := by
  unfold bit col
  rw [show digit ((extract v).bands t) d=bandTypes v t d from digits4 (bandTypes v t) d]
  exact named_paints v (index_bound ht d.isLt) i

theorem recovered {s : ℕ} {g : Board} (v : Local s g) (i : Fin 6) {j : ℕ} (hj : j<dim s) :
    draw (extract v) i j=g i j := by
  rcases positions hj with left|⟨t,ht,d,hd,rfl⟩|⟨d,hd,rfl⟩
  · exact (front _ _ _ left).trans (frame_code v i ⟨j,left⟩)
  · exact (inner _ _ ht hd).trans (band_code v i ht ⟨d,hd⟩)
  · rw [rear _ _ _ hd]
    have back := frame_code v (reverseRow i) ⟨2-d,by omega⟩
    have turn := v.turn i i.isLt (3+4*s+d) hj
    rw [show dim s-1-(3+4*s+d)=2-d by unfold dim; omega] at turn
    exact back.trans turn

end SixStripExtraction
