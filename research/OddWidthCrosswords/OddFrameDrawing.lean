import OddBandChains
import OddStripTests
import OddFrameBoard

/-! Draw a grid from its two margins and a symmetric path of three-column bands. -/
namespace OddFrameDrawing
open OddFrameData OddBandChains OddStripTests OddFrameProfile OddFrameBoard
open SixStripBits SixColumnCoding SixBandProfile BlackBands
open WeakGrid (Board)
structure Valid (s f : ℕ) (a : ℕ → ℕ) : Prop where
  frame : f ∈ frames
  path : Path s a
  first : 0<s → starts f (a 0)=true
  thin : s=0 → OddFrameData.thin f=true

def draw (s f : ℕ) (a : ℕ → ℕ) : Board := fun i j =>
  if j<2 then bit f i j else if 3+4*s ≤ j then bit f (5-i) (1-(j-(3+4*s)))
  else if (j-2)%4=0 then true else bit (a ((j-2)/4)) i ((j-2)%4-1)

theorem front (s f : ℕ) (a : ℕ → ℕ) (i : ℕ) {d : ℕ} (hd : d<2) :
    draw s f a i d=bit f i d := by simp [draw,hd]

theorem back (s f : ℕ) (a : ℕ → ℕ) (i d : ℕ) :
    draw s f a i (3+4*s+d)=bit f (5-i) (1-d) := by
  rw [draw,if_neg (by omega),if_pos (by omega),show 3+4*s+d-(3+4*s)=d by omega]

theorem full {s t : ℕ} (f : ℕ) (a : ℕ → ℕ) (i : ℕ) (ht : t ≤ s) :
    draw s f a i (4*t+2)=true := by
  rw [draw,if_neg (by omega),if_neg (by omega),if_pos (by omega)]

theorem inner {s t d : ℕ} (f : ℕ) (a : ℕ → ℕ) (i : ℕ) (ht : t<s) (hd : d<3) :
    draw s f a i (index t d)=bit (a t) i d := by
  unfold draw index
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
      show (3+4*t+d-2)/4=t by omega,show (3+4*t+d-2)%4-1=d by omega]

theorem positions {s j : ℕ} (hj : j<width s) : j<2 ∨ (∃ k ≤ s, j=4*k+2) ∨
    (∃ t<s, ∃ d<3, j=index t d) ∨ ∃ d<2, j=3+4*s+d := by
  by_cases left : j<2
  · exact Or.inl left
  by_cases right : 3+4*s ≤ j
  · exact Or.inr (.inr (.inr ⟨j-(3+4*s),by unfold width at hj; omega,by omega⟩))
  by_cases anch : (j-2)%4=0
  · exact Or.inr (.inl ⟨(j-2)/4,by omega,by omega⟩)
  · exact Or.inr (.inr (.inl ⟨(j-2)/4,by omega,(j-2)%4-1,by omega,by unfold index; omega⟩))

theorem left_margin {s f : ℕ} {a : ℕ → ℕ} (v : Valid s f a) (hs : 0<s) (i : Fin 6) :
    widthAt f i ≤ lo (a 0) i := (initial_test _ v.frame _ (v.path.alphabet _ hs)).1 (v.first hs) i

theorem right_margin {s f : ℕ} {a : ℕ → ℕ} (v : Valid s f a) (hs : 0<s) (i : Fin 6) :
    hi (a (s-1)) i ≤ 2-widthAt f (reverseRow i) := by
  have back := v.path.reflection (s-1) (by omega)
  rw [show s-1-(s-1)=0 by omega] at back
  have bound := left_margin v hs (reverseRow i)
  rw [back,mirror_interval _ (v.path.alphabet (s-1) (by omega)) i] at bound
  have hiB := (band_values _ (v.path.alphabet (s-1) (by omega)) i).2.1
  omega

def rowBands {s f : ℕ} {a : ℕ → ℕ} (v : Valid s f a) (i : Fin 6) : Bands s where
  first := widthAt f i
  final := 2-widthAt f (reverseRow i)
  lower t := lo (a t) i
  upper t := hi (a t) i
  ends := ⟨(frame_values _ v.frame i).1.trans (by decide),by omega⟩
  interval t ht := ⟨(band_values _ (v.path.alphabet _ ht) i).1,(band_values _ (v.path.alphabet _ ht) i).2.1.trans (by decide)⟩
  join t ht := by
    split_ifs with zero
    · subst t
      exact left_margin v ht i
    · have jp := v.path.consecutive (t-1) (by omega)
      rw [show t-1+1=t by omega] at jp
      exact (next_test _ (v.path.alphabet _ (by omega)) _ (v.path.alphabet _ ht)).1 jp i
  atEnd := by
    split_ifs with zero
    · have h := (thin_test _ v.frame).1 (v.thin zero) i
      omega
    · exact right_margin v (by omega) i

theorem records {s f : ℕ} {a : ℕ → ℕ} (v : Valid s f a) (i : Fin 6) :
    Records (rowBands v i) (padded (width s) (draw s f a i)) := by
  constructor
  · intro d hd
    rw [padded,if_pos (by unfold width; omega)]
    by_cases active : d<2
    · rw [front _ _ _ _ active]
      exact (frame_values _ v.frame i).2 ⟨d,active⟩
    · have wd := (frame_values _ v.frame i).1
      obtain rfl : d=2 := by omega
      change draw s f a i (4*0+2)=false ↔ 2<widthAt f i
      rw [full _ _ _ (Nat.zero_le s)]
      simp
      omega
  · constructor
    · intro t ht d hd
      rw [padded,if_pos (by unfold width index; omega)]
      by_cases active : d<3
      · rw [inner _ _ _ ht active]
        exact (band_values _ (v.path.alphabet _ ht) i).2.2 ⟨d,active⟩
      · have limit := (band_values _ (v.path.alphabet _ ht) i).2.1
        obtain rfl : d=3 := by omega
        rw [show index t 3=4*(t+1)+2 by unfold index; omega,full _ _ _ (by omega)]
        change true=false ↔ _ ∧ 3 ≤ hi (a t) i
        simp
        omega
    · intro d hd
      change padded (width s) (draw s f a i) (3+4*s+d)=false ↔ 2-widthAt f (reverseRow i) ≤ d
      have wd := (frame_values _ v.frame (reverseRow i)).1
      by_cases active : d<2
      · rw [padded,if_pos (by unfold width; omega),back]
        have mark := (frame_values _ v.frame (reverseRow i)).2 (⟨1-d,by omega⟩ : Fin 2)
        change bit f (5-i) (1-d)=false ↔ 1-d<widthAt f (reverseRow i) at mark
        rw [mark]
        omega
      · rw [padded,if_neg (by unfold width; omega)]
        simp
        omega

theorem legal_row {s f : ℕ} {a : ℕ → ℕ} (v : Valid s f a) (i : Fin 6) :
    ∃ p : RigidityProfile.Profile s, Describes p (draw s f a i) := by
  obtain ⟨minLong,sat⟩ := SixBandProfile.realize (records v i)
  have size : dim s=width s+1 := by unfold dim width; omega
  rw [size] at minLong sat
  apply row_profile.1
  constructor
  · exact (pad_minimum ..).1 minLong
  · simpa only [WeakLines.count,pad_starts] using sat

end OddFrameDrawing
