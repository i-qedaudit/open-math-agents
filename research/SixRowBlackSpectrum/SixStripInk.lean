import SixStripReversal

/-! Count actual black cells by summing the ten possible column masks across the board. -/
namespace SixStripInk
open Finset SixStripData SixWhiteColumns SixStripReversal SixColumnCoding SixStripBits SixStripDrawing
open BlackBands BlackLower

def columnInk {s : ℕ} (a : Layout s) (j : ℕ) := ∑ i ∈ range 6, black (draw a i j)

theorem palette_ink : ∀ z : Fin 10,
    (∑ i ∈ range 6, black ((columns[(z:ℕ)]?.getD 0).testBit i))=dark z ∧
    (∑ i ∈ range 6, black ((columns[(z:ℕ)]?.getD 0).testBit (5-i)))=dark z := by decide +kernel

theorem front_ink {s d : ℕ} (a : Layout s) (hd : d<3) : columnInk a d=dark (digit a.frame d) := by
  unfold columnInk
  simp_rw [front a _ d hd]
  exact (palette_ink ⟨digit a.frame d,digit_lt ..⟩).1

theorem rear_ink {s d : ℕ} (a : Layout s) (hd : d<3) :
    columnInk a (3+4*s+d)=dark (digit a.frame (2-d)) := by
  unfold columnInk
  simp_rw [rear a _ d hd]
  exact (palette_ink ⟨digit a.frame (2-d),digit_lt ..⟩).2

theorem inside_ink {s t d : ℕ} (a : Layout s) (ht : t<s) (hd : d<4) :
    columnInk a (index t d)=dark (digit (a.bands t) d) := by
  unfold columnInk
  simp_rw [inner a _ ht hd]
  exact (palette_ink ⟨digit (a.bands t) d,digit_lt ..⟩).1

theorem outside_ink {s : ℕ} (a : Layout s) : outside s (columnInk a)=2*borderDark a.frame := by
  rw [edge_sum]
  rw [sum_congr rfl (fun j hj => front_ink a (mem_range.mp hj)),
      sum_congr rfl (fun j hj => rear_ink a (mem_range.mp hj))]
  simp [sum_range_succ,borderDark]
  omega

theorem band_ink {s t : ℕ} (a : Layout s) (ht : t<s) (hb : a.bands t ∈ bands) :
    band (columnInk a) t=6+excess (a.bands t) := by
  unfold band
  rw [sum_congr rfl (fun d hd => inside_ink a ht (mem_range.mp hd))]
  have h := (band_reflection _ hb).2.2.2
  unfold excess
  unfold borderDark at *
  simp only [sum_range_succ,sum_range_zero,Nat.zero_add]
  omega

theorem total {s : ℕ} (a : Layout s) (hb : ∀ t<s, a.bands t ∈ bands) :
    cells 6 (dim s) (draw a)=6*s+2*borderDark a.frame+∑ t ∈ range s, excess (a.bands t) := by
  unfold cells
  rw [sum_comm]
  change (∑ j ∈ range (dim s), columnInk a j)=_
  rw [partition,outside_ink]
  unfold inside
  rw [sum_congr rfl (fun t ht => band_ink a (mem_range.mp ht) (hb t (mem_range.mp ht))),
      sum_add_distrib]
  simp only [sum_const,card_range,smul_eq_mul]
  omega

end SixStripInk
