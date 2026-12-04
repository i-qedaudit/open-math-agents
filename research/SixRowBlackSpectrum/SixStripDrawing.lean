import SixStripEndpoints
import SixStripBoard

/-! A half-turn symmetric sequence of admissible strips determines each complete six-row line. -/
namespace SixStripDrawing
open BlackBands RigidityProfile SixBandProfile SixColumnCoding SixStripEndpoints
open SixStripData SixStripBits SixStripSeams FerlandBounds
open WeakGrid (Board)

structure Layout (s : ℕ) where
  frame : ℕ
  bands : ℕ → ℕ

structure Consistent {s : ℕ} (a : Layout s) : Prop where
  frameOK : SixStripData.frameOK a.frame=true
  bandOK : ∀ t<s, SixStripData.bandOK (a.bands t)=true
  turned : ∀ t<s, a.bands (s-1-t)=reflect (a.bands t)
  initial : 0 < s → SixStripData.starts a.frame (a.bands 0)=true
  joins : ∀ t, t+1<s → SixStripData.ordered (a.bands t) (a.bands (t+1))=true
  thin : s=0 → ∀ i : Fin 6, width (border a.frame i)+width (border a.frame (reverseRow i)) ≤ 3

def draw {s : ℕ} (a : Layout s) : Board := fun i j =>
  if j<3 then bit a.frame i j else if j<3+4*s then bit (a.bands ((j-3)/4)) i ((j-3)%4)
  else bit a.frame (5-i) (2-(j-(3+4*s)))

theorem front {s : ℕ} (a : Layout s) (i d : ℕ) (hd : d<3) : draw a i d=bit a.frame i d := by simp [draw,hd]
theorem inner {s t d : ℕ} (a : Layout s) (i : ℕ) (ht : t<s) (hd : d<4) :
    draw a i (index t d)=bit (a.bands t) i d := by
  unfold draw index
  rw [if_neg (by omega),if_pos (by omega),show (3+4*t+d-3)/4=t by omega,show (3+4*t+d-3)%4=d by omega]
theorem rear {s : ℕ} (a : Layout s) (i d : ℕ) (hd : d<3) :
    draw a i (3+4*s+d)=bit a.frame (5-i) (2-d) := by
  unfold draw
  rw [if_neg (by omega),if_neg (by omega),show 3+4*s+d-(3+4*s)=d by omega]

theorem reverse_twice (i : Fin 6) : reverseRow (reverseRow i)=i := by
  apply Fin.ext
  have hi := i.isLt
  dsimp [reverseRow]
  omega

theorem row_order {s : ℕ} {a : Layout s} (v : Consistent a) (t : ℕ) (ht : t<s) (i : Fin 6) :
    HasInterval (slice (a.bands t) i) := ((band_semantics _).mp (v.bandOK t ht)).2 i

theorem start_bound {s : ℕ} {a : Layout s} (v : Consistent a) (hs : 0<s) (i : Fin 6) :
    width (border a.frame i) ≤ lower (slice (a.bands 0) i) := by
  exact ((first_iff (border a.frame i) (slice (a.bands 0) i) ((frame_semantics _).mp v.frameOK i) (row_order v 0 hs i))).mp
    (((starts_semantics ..).mp (v.initial hs)).2 i)

theorem last_bound {s : ℕ} {a : Layout s} (v : Consistent a) (hs : 0<s) (i : Fin 6) :
    upper (slice (a.bands (s-1)) i) ≤ 3-width (border a.frame (reverseRow i)) := by
  have tied := v.turned (s-1) (by omega)
  rw [show s-1-(s-1)=0 by omega] at tied
  have bound := start_bound v hs (reverseRow i)
  have order := row_order v (s-1) (by omega) i
  have rev := opposite_lower (x:=a.bands (s-1)) (i:=reverseRow i) (by simpa only [reverse_twice] using order)
  rw [reverse_twice] at rev
  rw [tied,rev] at bound
  have small := (interval_iff _).mp order
  omega

def rowBands {s : ℕ} {a : Layout s} (v : Consistent a) (i : Fin 6) : Bands s where
  first := width (border a.frame i)
  final := 3-width (border a.frame (reverseRow i))
  lower t := lower (slice (a.bands t) i)
  upper t := upper (slice (a.bands t) i)
  ends := ⟨width_le _,by omega⟩
  interval := by
    intro t ht
    have h := (interval_iff _).mp (row_order v t ht i)
    exact ⟨h.1,by omega⟩
  join := by
    intro t ht
    by_cases z : t=0
    · subst t; exact start_bound v ht i
    · rw [if_neg z]
      have prev : t-1+1<s := by omega
      have eq := ((ordered_semantics ..).mp (v.joins _ prev)).2 i
      rw [show t-1+1=t by omega] at eq
      exact (next_iff _ _ (row_order v _ (by omega) i) (row_order v _ ht i)).mp eq
  atEnd := by
    by_cases z : s=0
    · rw [if_pos z]; have bound := v.thin z i; omega
    · rw [if_neg z]; exact last_bound v (by omega) i

theorem records {s : ℕ} {a : Layout s} (v : Consistent a) (i : Fin 6) :
    Records (rowBands v i) (draw a i) := by
  refine ⟨?_,?_,?_⟩
  · intro d hd
    rw [front _ _ _ hd]
    exact margin v.frameOK i ⟨d,hd⟩
  · intro t ht d hd
    rw [inner _ _ ht hd]
    exact ((interval_iff _).mp (row_order v t ht i)).2.2 ⟨d,hd⟩
  · intro d hd
    rw [rear _ _ _ hd]
    change bit a.frame (reverseRow i) (2-d)=false ↔ 3-width (border a.frame (reverseRow i)) ≤ d
    have cell := margin v.frameOK (reverseRow i) ⟨2-d,by omega⟩
    have wd := width_le (border a.frame (reverseRow i))
    change bit a.frame (reverseRow i) (2-d)=false ↔ 2-d<width (border a.frame (reverseRow i)) at cell
    rw [cell]
    omega

end SixStripDrawing
