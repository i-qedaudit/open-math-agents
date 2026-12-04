import SixExtractChecks

/-! The recovered band names inherit their half-turn and both boundary constraints. -/
namespace SixExtractSymmetry
open SixExtractChecks SixColumnCoding SixStripData SixStripDrawing SixStripExtraction SixStripBoard
open SixStripBits SixStripSeams SixReadBands SixStripEndpoints SixStripGeometry BlackBands
open WeakGrid (Board)

theorem equal_strips {x y : ℕ} (hx : x<10000) (hy : y<10000)
    (same : ∀ i : Fin 6, ∀ d : Fin 4, bit x i d=bit y i d) : x=y := by
  have digits (d : Fin 4) : digit x d=digit y d := by
    have fit : mask ⟨digit x d,digit_lt ..⟩=mask ⟨digit y d,digit_lt ..⟩ := funext (fun i => same i d)
    exact congrArg Fin.val (mask_injective fit)
  have h0 : digit x 0=digit y 0 := digits 0
  have h1 : digit x 1=digit y 1 := digits 1
  have h2 : digit x 2=digit y 2 := digits 2
  have h3 : digit x 3=digit y 3 := digits 3
  rw [←reconstruct4 hx,←reconstruct4 hy,h0,h1,h2,h3]

theorem extracted_bound {s : ℕ} {g : Board} (v : Local s g) (t : ℕ) : (extract v).bands t<10000 :=
  band_bound (bandTypes v t 0).isLt (bandTypes v t 1).isLt (bandTypes v t 2).isLt (bandTypes v t 3).isLt

theorem extracted_turn {s : ℕ} {g : Board} (v : Local s g) {t : ℕ} (ht : t<s) :
    (extract v).bands (s-1-t)=reflect ((extract v).bands t) := by
  apply equal_strips (extracted_bound ..) (reflect_small _)
  intro i d
  rw [band_code v i (by omega : s-1-t<s) d,reflect_bit,band_code v (reverseRow i) ht (reversePos d)]
  have h := v.turn (reverseRow i) (reverseRow i).isLt (index t (reversePos d)) (index_bound ht (reversePos d).isLt)
  rw [reflect_pos ht (reversePos d).isLt] at h
  have ir := i.isLt
  have dr := d.isLt
  have row : 6-1-(reverseRow i:ℕ)=i := by dsimp [reverseRow]; omega
  have pos : 3-(reversePos d:ℕ)=d := by dsimp [reversePos]; omega
  rwa [row,pos] at h

theorem extracted_thin {s : ℕ} {g : Board} (v : Local s g) (z : s=0) (i : Fin 6) :
    width (border (extract v).frame i)+width (border (extract v).frame (reverseRow i)) ≤ 3 := by
  subst s
  obtain ⟨b,hb⟩ := v.rows i i.isLt
  have eq : reverseEnd 0 (g i)=frontWord (g (reverseRow i)) := by
    funext d
    have h := v.turn i i.isLt (3+4*0+(2-(d:ℕ))) (by have := d.isLt; unfold dim; omega)
    rw [show dim 0-1-(3+4*0+(2-(d:ℕ)))=d by have := d.isLt; unfold dim; omega] at h
    exact h.symm
  rw [frame_word,frame_word,←eq,(read_front hb).2,(read_suffix hb).2]
  have room : b.first ≤ b.final := by simpa using b.atEnd
  have top := b.ends
  omega

theorem consistent {s : ℕ} {g : Board} (v : Local s g) : Consistent (extract v) :=
  ⟨frame_ok v,fun _ => band_ok v,fun _ => extracted_turn v,initial_ok v,fun _ => join_ok v,extracted_thin v⟩

end SixExtractSymmetry
