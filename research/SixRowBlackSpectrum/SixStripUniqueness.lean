import SixExtractSymmetry
import SixStripAdmissible

/-! The bounded names of all strips are uniquely determined by the board they draw. -/
namespace SixStripUniqueness
open SixExtractSymmetry SixColumnCoding SixStripData SixStripDrawing SixStripExtraction SixStripBoard
open SixStripBits SixStripAdmissible BlackBands
open WeakGrid (Board)

theorem equal_frames {x y : ℕ} (hx : x<1000) (hy : y<1000)
    (same : ∀ i : Fin 6, ∀ d : Fin 3, bit x i d=bit y i d) : x=y := by
  have digits (d : Fin 3) : digit x d=digit y d := by
    have fit : mask ⟨digit x d,digit_lt ..⟩=mask ⟨digit y d,digit_lt ..⟩ := funext (fun i => same i d)
    exact congrArg Fin.val (mask_injective fit)
  have a : digit x 0=digit y 0 := digits 0
  have b : digit x 1=digit y 1 := digits 1
  have c : digit x 2=digit y 2 := digits 2
  rw [←reconstruct3 hx,←reconstruct3 hy,a,b,c]

def Bounded {s : ℕ} (a : Layout s) := a.frame<1000 ∧ ∀ t<s, a.bands t<10000

theorem unique {s : ℕ} {a b : Layout s} (ha : Bounded a) (hb : Bounded b)
    (eq : ∀ i : Fin 6, ∀ j<dim s, draw a i j=draw b i j) :
    a.frame=b.frame ∧ ∀ t<s, a.bands t=b.bands t := by
  constructor
  · apply equal_frames ha.1 hb.1
    intro i d
    exact (front a i d d.isLt).symm.trans ((eq i d (by have := d.isLt; unfold dim; omega)).trans (front b i d d.isLt))
  · intro t ht
    apply equal_strips (ha.2 t ht) (hb.2 t ht)
    intro i d
    exact (inner a i ht d.isLt).symm.trans ((eq i _ (index_bound ht d.isLt)).trans (inner b i ht d.isLt))

theorem extracted_bounded {s : ℕ} {g : Board} (v : Local s g) : Bounded (extract v) :=
  ⟨frame_bound (frontTypes v 0).isLt (frontTypes v 1).isLt (frontTypes v 2).isLt,fun t _ => extracted_bound v t⟩

theorem actual_layout {s : ℕ} {g : Board} (v : Local s g) :
    ∃ a : Layout s, Bounded a ∧ Consistent a ∧ ∀ i : Fin 6, ∀ j<dim s, draw a i j=g i j :=
  ⟨extract v,extracted_bounded v,consistent v,fun i _ hj => recovered v i hj⟩

end SixStripUniqueness
