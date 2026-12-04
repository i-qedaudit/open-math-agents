import OddFrameExtraction
import OddFrameDrawing

/-! The frame and bands read from a winner satisfy every path condition and draw its exact pixels. -/
namespace OddFrameRecovery
open OddFrameExtraction OddFrameBoard OddFrameProfile OddFrameDrawing OddStripTests OddFrameData
open SixStripBits SixColumnCoding RigidityProfile BlackBands
open WeakGrid (Board)

theorem prefix_unique : ∀ a b : Fin 3, (∀ d : Fin 2, (d:ℕ)<a ↔ (d:ℕ)<b) → a=b := by decide
theorem interval_unique : ∀ a b c d : Fin 3, a ≤ b → c ≤ d →
    (∀ z : Fin 3, (a ≤ z ∧ z ≤ b) ↔ c ≤ z ∧ z ≤ d) → a=c ∧ b=d := by decide
theorem suffix_unique : ∀ a b : Fin 3, (∀ d : Fin 2, (a:ℕ) ≤ d ↔ 1-(d:ℕ)<b) → (a:ℕ)=2-b := by decide

theorem left_value {s : ℕ} {g : Board} (h : Local s g) (i : Fin 6) {p : Profile s}
    (hr : Describes p (g i)) : widthAt (frame h) i=p.first 0 := by
  have table := frame_values _ (good_frame h) i
  have b := (p.room 0 (Nat.zero_le s)).1.trans (hr.1 _ (Nat.zero_le s))
  have e := prefix_unique ⟨widthAt (frame h) i,Nat.lt_succ_of_le table.1⟩ ⟨p.first 0,Nat.lt_succ_of_le b⟩ (fun d =>
    (table.2 d).symm.trans (by rw [frame_pixel h i d]; exact front_row hr d))
  exact congrArg Fin.val e

theorem band_ends {s : ℕ} {g : Board} (h : Local s g) (i : Fin 6) {p : Profile s}
    (hr : Describes p (g i)) {t : ℕ} (ht : t<s) :
    lo (block h t) i=p.last t ∧ hi (block h t) i=p.first (t+1) := by
  obtain ⟨ordered,bound,table⟩ := band_values _ (good_block h ht) i
  have a := hr.1 t (by omega)
  have b := (p.room (t+1) (by omega)).1.trans (hr.1 _ (by omega))
  have eq := interval_unique ⟨lo (block h t) i,Nat.lt_succ_of_le (ordered.trans bound)⟩
    ⟨hi (block h t) i,Nat.lt_succ_of_le bound⟩ ⟨p.last t,Nat.lt_succ_of_le a⟩
    ⟨p.first (t+1),Nat.lt_succ_of_le b⟩ ordered (p.gap t ht) (fun z => (table z).symm.trans (by
      rw [block_pixel h i ht z]
      exact band_row hr ht z))
  exact ⟨congrArg Fin.val eq.1,congrArg Fin.val eq.2⟩

theorem back_pixel {s : ℕ} {g : Board} (h : Local s g) (i : Fin 6) (d : Fin 2) :
    bit (frame h) (reverseRow i) (1-d)=g i (3+4*s+d) := by
  have hd := d.isLt
  have turn := h.turn i i.isLt (3+4*s+d) (by unfold width; omega)
  rw [show width s-1-(3+4*s+d)=1-d by unfold width; omega] at turn
  exact (frame_pixel h (reverseRow i) ⟨1-d,by omega⟩).trans turn

theorem right_value {s : ℕ} {g : Board} (h : Local s g) (i : Fin 6) {p : Profile s}
    (hr : Describes p (g i)) : p.last s=2-widthAt (frame h) (reverseRow i) := by
  have tab := frame_values _ (good_frame h) (reverseRow i)
  apply suffix_unique ⟨_,Nat.lt_succ_of_le (hr.1 s le_rfl)⟩ ⟨_,Nat.lt_succ_of_le tab.1⟩
  intro d
  have hd := d.isLt
  have rd := SixBandProfile.back (to_padded hr) (show (d:ℕ)<3 by omega)
  rw [padded,if_pos (by unfold width; omega)] at rd
  rw [←rd,←back_pixel h i d]
  exact tab.2 ⟨1-d,by omega⟩

theorem reflected {s : ℕ} {g : Board} (h : Local s g) {t : ℕ} (ht : t<s) :
    block h (s-1-t)=mirror (block h t) := by
  apply band_equal (good_block h (by omega)) (all_ink _ (good_block h ht)).2.1
  intro i d
  have hd := d.isLt
  have atJ := OddFrameExtraction.bound_index (show s-1-t<s by omega) (by omega : (d:ℕ)<4)
  have turn := h.turn i i.isLt (index (s-1-t) d) atJ
  rw [show width s-1-index (s-1-t) d=index t (2-d) by unfold width index; omega] at turn
  rw [block_pixel h i (by omega) d,mirror_pixels _ (good_block h ht),block_pixel h _ ht]
  exact turn.symm

theorem consistent {s : ℕ} {g : Board} (h : Local s g) : Valid s (frame h) (block h) := by
  refine ⟨good_frame h,⟨fun _ ht => good_block h ht,fun _ ht => reflected h ht,?_⟩,?_,?_⟩
  · intro t ht
    apply (next_test _ (good_block h (by omega)) _ (good_block h ht)).2
    intro i
    obtain ⟨p,hr⟩ := h.rows i i.isLt
    rw [(band_ends h i hr (by omega : t<s)).2,(band_ends h i hr ht).1]
    exact (p.room (t+1) (by omega)).1
  · intro hs
    apply (initial_test _ (good_frame h) _ (good_block h hs)).2
    intro i
    obtain ⟨p,hr⟩ := h.rows i i.isLt
    rw [left_value h i hr,(band_ends h i hr hs).1]
    exact (p.room 0 (by omega)).1
  · intro zero
    subst s
    apply (thin_test _ (good_frame h)).2
    intro i
    obtain ⟨p,hr⟩ := h.rows i i.isLt
    have room := (p.room 0 (by decide)).1
    rw [←left_value h i hr,right_value h i hr] at room
    have b := (frame_values _ (good_frame h) (reverseRow i)).1
    omega

theorem recovered {s : ℕ} {g : Board} (h : Local s g) (i : Fin 6) {j : ℕ} (hj : j<width s) :
    draw s (frame h) (block h) i j=g i j := by
  rcases positions hj with left|⟨k,hk,rfl⟩|⟨t,ht,d,hd,rfl⟩|⟨d,hd,rfl⟩
  · exact (front _ _ _ _ left).trans (frame_pixel h i ⟨j,left⟩)
  · obtain ⟨p,hr⟩ := h.rows i i.isLt
    exact (full _ _ _ hk).trans (anchor hr hk).symm
  · exact (inner _ _ _ ht hd).trans (block_pixel h i ht ⟨d,hd⟩)
  · exact (back ..).trans (back_pixel h i ⟨d,hd⟩)

end OddFrameRecovery
