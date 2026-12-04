import OddFrameBoard
import OddStripTests
import OddBandChains

/-! Recover the two-column frame and three-column bands of an optimal odd-width grid. -/
namespace OddFrameExtraction
open OddFrameProfile OddFrameBoard OddFrameData OddStripTests SixWhiteColumns SixStripBits SixColumnCoding
open BlackBands RigidityProfile
open WeakGrid (Board)

def named {s : ℕ} {g : Board} (h : Local s g) (j : ℕ) : Fin 10 :=
  if hj : j<width s then ⟨code (fun i => g i j),by
    obtain ⟨z,eq,_⟩ := decode_code _ (h.cols j hj)
    rw [←eq]
    exact z.isLt⟩ else 0

theorem paints_code {s : ℕ} {g : Board} (h : Local s g) {j : ℕ} (hj : j<width s) (i : Fin 6) :
    mask (named h j) i=g i j := by
  obtain ⟨z,eq,paint⟩ := decode_code _ (h.cols j hj)
  have val : named h j=z := Fin.ext (by simpa [named,hj] using eq.symm)
  rw [val]
  exact (paint i).symm

def frame {s : ℕ} {g : Board} (h : Local s g) := (named h 0:ℕ)+10*(named h 1:ℕ)
def block {s : ℕ} {g : Board} (h : Local s g) (t : ℕ) :=
  pack3 (named h (index t 0)) (named h (index t 1)) (named h (index t 2))

theorem frame_bound {s : ℕ} {g : Board} (h : Local s g) : frame h<100 := by
  have := (named h 0).isLt
  have := (named h 1).isLt
  unfold frame
  omega

theorem block_bound {s : ℕ} {g : Board} (h : Local s g) (t : ℕ) : block h t<1000 :=
  SixColumnCoding.frame_bound (named h _).isLt (named h _).isLt (named h _).isLt

theorem frame_pixel {s : ℕ} {g : Board} (h : Local s g) (i : Fin 6) (d : Fin 2) : bit (frame h) i d=g i d := by
  have p := (named h 0).isLt
  have q := (named h 1).isLt
  have num : SixStripData.digit (frame h) d=named h d := by
    fin_cases d
    · change ((named h 0:ℕ)+10*(named h 1:ℕ))/1%10=(named h 0:ℕ)
      omega
    · change ((named h 0:ℕ)+10*(named h 1:ℕ))/10%10=(named h 1:ℕ)
      omega
  unfold bit SixStripData.col
  rw [num]
  exact paints_code h (by have := d.isLt; unfold width; omega) i

theorem bound_index {s t d : ℕ} (ht : t<s) (hd : d<4) : index t d<width s := by unfold index width; omega

theorem block_pixel {s : ℕ} {g : Board} (h : Local s g) (i : Fin 6) {t : ℕ} (ht : t<s)
    (d : Fin 3) : bit (block h t) i d=g i (index t d) := by
  let z (a : Fin 3) := named h (index t a)
  have num : SixStripData.digit (block h t) d=z d := digits3 z d
  unfold bit SixStripData.col
  rw [num]
  exact paints_code h (bound_index ht (by have := d.isLt; omega)) i

theorem front_row {s : ℕ} {p : Profile s} {w : WeakLines.Line} (hr : Describes p w) (d : Fin 2) :
    w d=false ↔ (d:ℕ)<p.first 0 := by
  have hd := d.isLt
  simpa [padded,show (d:ℕ)<width s by unfold width; omega] using
    SixBandProfile.front (to_padded hr) (by omega : (d:ℕ)<3)

theorem band_row {s : ℕ} {p : Profile s} {w : WeakLines.Line} (hr : Describes p w) {t : ℕ} (ht : t<s) (d : Fin 3) :
    w (index t d)=false ↔ p.last t ≤ d ∧ (d:ℕ) ≤ p.first (t+1) := by
  have hd : (d:ℕ)<4 := by have := d.isLt; omega
  simpa [padded,bound_index ht hd] using SixBandProfile.interval (to_padded hr) ht hd

theorem good_frame {s : ℕ} {g : Board} (h : Local s g) : frame h ∈ frames := by
  apply frame_mem.2
  refine ⟨frame_bound h,(frame_test ⟨_,frame_bound h⟩).2 ?_⟩
  intro i first
  obtain ⟨p,hr⟩ := h.rows i i.isLt
  have a := (frame_pixel h i 0).symm.trans first
  change bit (frame h) i (1 : Fin 2)=true
  rw [frame_pixel]
  cases b : g i 1 with
  | true => exact b
  | false =>
    have e := (front_row hr 1).1 b
    have lower : 0<p.first 0 := by change 1<p.first 0 at e; omega
    have := (front_row hr 0).2 lower
    simp_all

theorem good_block {s : ℕ} {g : Board} (h : Local s g) {t : ℕ} (ht : t<s) : block h t ∈ bands := by
  refine band_mem.2 ⟨block_bound ..,(band_test ⟨_,block_bound ..⟩).2 ?_⟩
  have bridge (d : Fin 2) : step (SixStripData.col (block h t) d) (SixStripData.col (block h t) (d+1:ℕ)) := by
    have hd := d.isLt
    have second : index t d+1=index t (d+1) := by unfold index; omega
    obtain ⟨i,hi,a,b⟩ := h.seams (index t d) (by rw [second]; apply bound_index ht; omega)
    rw [second] at b
    exact ⟨⟨i,hi⟩,(block_pixel h ⟨i,hi⟩ ht ⟨d,by omega⟩).trans a,
      (block_pixel h ⟨i,hi⟩ ht ⟨d+1,by omega⟩).trans b⟩
  refine ⟨bridge 0,bridge 1,?_⟩
  intro i
  obtain ⟨p,hr⟩ := h.rows i i.isLt
  have left := hr.1 t (by omega)
  have right := (p.room (t+1) (by omega)).1.trans (hr.1 _ (by omega))
  exact ⟨⟨p.last t,Nat.lt_succ_of_le left⟩,⟨p.first (t+1),Nat.lt_succ_of_le right⟩,p.gap t ht,
    fun d => by
      change bit (block h t) i d=false ↔ p.last t ≤ d ∧ (d:ℕ) ≤ p.first (t+1)
      rw [block_pixel h i ht]
      exact band_row hr ht d⟩

end OddFrameExtraction
