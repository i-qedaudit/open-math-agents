import SixStripExtraction

/-! The line records and white crossings force the strip conditions in an extracted board. -/
namespace SixExtractChecks
open SixColumnCoding SixStripData SixStripDrawing SixStripExtraction SixStripBoard SixStripBits
open SixStripSeams SixReadBands SixStripEndpoints BlackBands
open WeakGrid (Board)

theorem frame_word {s : ℕ} {g : Board} (v : Local s g) (i : Fin 6) :
    border (extract v).frame i=frontWord (g i) := funext (frame_code v i)
theorem band_word {s : ℕ} {g : Board} (v : Local s g) (i : Fin 6) {t : ℕ} (ht : t<s) :
    slice ((extract v).bands t) i=bandWord (g i) t := funext (band_code v i ht)

theorem frame_ok {s : ℕ} {g : Board} (v : Local s g) : frameOK (extract v).frame=true := by
  apply (frame_semantics _).mpr
  intro i
  obtain ⟨b,hb⟩ := v.rows i i.isLt
  change Prefix (border (extract v).frame i)
  rw [frame_word]
  exact (read_front hb).1

theorem band_ok {s : ℕ} {g : Board} (v : Local s g) {t : ℕ} (ht : t<s) : bandOK ((extract v).bands t)=true := by
  apply (band_semantics _).mpr
  have two {d : ℕ} (hd : d<3) : step (col ((extract v).bands t) d) (col ((extract v).bands t) (d+1)) := by
    have jr : index t d+1<dim s := by unfold index dim; omega
    obtain ⟨i,ir,left,right⟩ := v.seams _ jr
    have e : index t d+1=index t (d+1) := by unfold index; omega
    rw [e] at right
    exact ⟨⟨i,ir⟩,(band_code v ⟨i,ir⟩ ht ⟨d,by omega⟩).trans left,
      (band_code v ⟨i,ir⟩ ht ⟨d+1,by omega⟩).trans right⟩
  refine ⟨⟨two (by decide : 0<3),two (by decide : 1<3),two (by decide : 2<3)⟩,?_⟩
  intro i
  obtain ⟨b,hb⟩ := v.rows i i.isLt
  change HasInterval (slice ((extract v).bands t) i)
  rw [band_word v i ht]
  exact (read_interval hb ht).1

theorem initial_ok {s : ℕ} {g : Board} (v : Local s g) (hs : 0<s) :
    starts (extract v).frame ((extract v).bands 0)=true := by
  apply (starts_semantics ..).mpr
  obtain ⟨i,hi,left,right⟩ := v.seams 2 (by unfold dim; omega)
  refine ⟨⟨⟨i,hi⟩,(frame_code v ⟨i,hi⟩ 2).trans left,(band_code v ⟨i,hi⟩ hs 0).trans right⟩,?_⟩
  intro u
  obtain ⟨b,hb⟩ := v.rows u u.isLt
  change ∀ d : Fin 3, border (extract v).frame u d=false →
    slice ((extract v).bands 0) u ⟨d,by have := d.isLt; omega⟩=true
  rw [frame_word,band_word v u hs]
  obtain ⟨fp,fe⟩ := read_front hb
  obtain ⟨ip,le,_⟩ := read_interval hb hs
  apply (first_iff _ _ fp ip).mpr
  rw [fe,le]
  simpa using b.join 0 hs

theorem join_ok {s : ℕ} {g : Board} (v : Local s g) {t : ℕ} (ht : t+1<s) :
    ordered ((extract v).bands t) ((extract v).bands (t+1))=true := by
  apply (ordered_semantics ..).mpr
  have cut : index t 3+1=index (t+1) 0 := by unfold index; omega
  have bound : index t 3+1<dim s := by unfold index dim; omega
  obtain ⟨i,hi,left,right⟩ := v.seams _ bound
  rw [cut] at right
  refine ⟨⟨⟨i,hi⟩,(band_code v ⟨i,hi⟩ (by omega : t<s) 3).trans left,(band_code v ⟨i,hi⟩ ht 0).trans right⟩,?_⟩
  intro u
  obtain ⟨b,hb⟩ := v.rows u u.isLt
  change Forward (slice ((extract v).bands t) u) (slice ((extract v).bands (t+1)) u)
  rw [band_word v u (by omega : t<s),band_word v u ht]
  obtain ⟨p,_,upper⟩ := read_interval hb (by omega : t<s)
  obtain ⟨q,lower,_⟩ := read_interval hb ht
  apply (next_iff _ _ p q).mpr
  rw [upper,lower]
  simpa using b.join (t+1) ht

end SixExtractChecks
