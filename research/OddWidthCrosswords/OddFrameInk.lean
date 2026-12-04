import OddFrameDrawing
import SixStripInk

/-! The fully white anchor contributes zero black cells, and each interior band has baseline six. -/
namespace OddFrameInk
open OddFrameProfile OddFrameDrawing OddFrameData OddBandChains OddStripTests
open Finset BlackBands BlackLower
open SixStripInk (palette_ink)
open SixStripData (digit dark borderDark)
open SixStripBits (digit_lt)

def colInk (s f : ℕ) (a : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range 6, black (draw s f a i j)

theorem front_ink {s f d : ℕ} (a : ℕ → ℕ) (hd : d<2) : colInk s f a d=dark (digit f d) := by
  unfold colInk
  simp_rw [front _ _ _ _ hd]
  exact (palette_ink ⟨digit f d,digit_lt ..⟩).1
theorem back_ink {s f : ℕ} (a : ℕ → ℕ) (d : ℕ) : colInk s f a (3+4*s+d)=dark (digit f (1-d)) := by
  unfold colInk
  simp_rw [back]
  exact (palette_ink ⟨digit f (1-d),digit_lt ..⟩).2
theorem band_ink {s f t d : ℕ} (a : ℕ → ℕ) (ht : t<s) (hd : d<3) :
    colInk s f a (index t d)=dark (digit (a t) d) := by
  unfold colInk
  simp_rw [inner _ _ _ ht hd]
  exact (palette_ink ⟨digit (a t) d,digit_lt ..⟩).1
theorem white_ink {s f t : ℕ} (a : ℕ → ℕ) (ht : t ≤ s) : colInk s f a (4*t+2)=0 := by
  simp [colInk,full _ _ _ ht,black]

theorem band_total {s f t : ℕ} (a : ℕ → ℕ) (ht : t<s) :
    band (colInk s f a) t=borderDark (a t) := by
  have zero : colInk s f a (index t 3)=0 := by
    rw [show index t 3=4*(t+1)+2 by unfold index; omega,white_ink _ (by omega)]
  simp only [band,sum_range_succ,sum_range_zero,Nat.zero_add]
  rw [zero,band_ink a ht (by decide),band_ink a ht (by decide),band_ink a ht (by decide)]
  rfl

theorem total {s f : ℕ} (a : ℕ → ℕ) :
    cells 6 (width s) (draw s f a)=2*twoInk f+∑ t ∈ range s, borderDark (a t) := by
  unfold cells
  rw [sum_comm]
  change (∑ j ∈ range (width s), colInk s f a j)=_
  rw [show width s=3+4*s+2 by unfold width; omega,sum_range_add,sum_range_add,inner_sum]
  unfold inside
  rw [sum_congr rfl (fun t ht => band_total a (mem_range.mp ht))]
  have f0 := front_ink (s:=s) (f:=f) a (by decide : 0<2)
  have f1 := front_ink (s:=s) (f:=f) a (by decide : 1<2)
  have f2 : colInk s f a 2=0 := white_ink _ (Nat.zero_le s)
  simp only [sum_range_succ,sum_range_zero,Nat.zero_add,f0,f1,f2,back_ink]
  unfold twoInk
  simp
  omega

theorem center_even : ∀ x ∈ centers, excess x%2=0 := by decide +kernel

theorem repeated {s x : ℕ} (hs : 2 ≤ s) (hx : x ∈ live) :
    (∑ t ∈ range s, excess (wordAt s x t))=2*excess x := by
  have ex := (repeatable x hx).2.2.1
  have flip := (all_ink _ (live_mem hx)).2.2.2
  calc
    _=∑ t ∈ range s, ((if t=0 then excess x else 0)+(if t=s-1 then excess x else 0)) := by
      apply sum_congr rfl
      intro t _
      by_cases z : t=0
      · subst t
        simp [wordAt,show 0 ≠ s-1 by omega]
      · by_cases endp : t=s-1
        · rw [wordAt,if_neg z,if_pos endp,flip,if_neg z,if_pos endp,Nat.zero_add]
        · simp [wordAt,z,endp,ex]
    _=_ := by
      rw [sum_add_distrib]
      simp [show 0<s by omega,show s-1<s by omega,two_mul]

theorem model_ink {s f x : ℕ} (h : Valid s f (wordAt s x)) (entry : x ∈ seed s f) :
    cells 6 (width s) (draw s f (wordAt s x))=6*s+2*weight s (f,x) := by
  rw [total]
  have baseline (t : ℕ) (ht : t ∈ range s) :
      borderDark (wordAt s x t)=6+excess (wordAt s x t) := by
    have b := (all_ink _ (h.path.alphabet t (mem_range.mp ht))).2.2.1
    unfold excess
    omega
  rw [sum_congr rfl baseline,sum_add_distrib]
  simp only [sum_const,card_range,smul_eq_mul]
  match s with
  | 0 => simp [weight]
  | 1 =>
    have member : x ∈ centers := (List.mem_filter.1 (show x ∈ centers.filter (starts f) from entry)).1
    have hz := center_even x member
    simp [weight,wordAt]
    omega
  | n+2 =>
    have mem : x ∈ live := (List.mem_filter.1 (show x ∈ live.filter (starts f) from entry)).1
    rw [repeated (by omega) mem]
    simp [weight]
    omega

end OddFrameInk
