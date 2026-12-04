import SixStripBits

/-! Numerical names for columns and unique encoding of a frame or separator band. -/
namespace SixColumnCoding
open SixStripData SixStripBits SixWhiteColumns

def mask (z : Fin 10) (i : Fin 6) := (columns[(z:ℕ)]?.getD 0).testBit i
def code (v : Column) := columns.findIdx (fun z => decide (paints z v))
def reverseRow (i : Fin 6) : Fin 6 := ⟨5-i,by omega⟩

theorem column_codes : ∀ z : Fin 10, test (mask z) ∧ code (mask z)=z := by decide +kernel
theorem decode_code : ∀ v : Column, test v → ∃ z : Fin 10, (z:ℕ)=code v ∧ ∀ i, v i=mask z i := by decide +kernel
theorem mask_injective : Function.Injective mask := by
  intro i j eq
  exact Fin.ext (((column_codes i).2.symm.trans (congrArg code eq)).trans (column_codes j).2)
theorem flip_small : ∀ z : Fin 10, flip z<10 := by decide
theorem flip_palette : ∀ z : Fin 10, ∀ i : Fin 6, mask ⟨flip z,flip_small z⟩ i=mask z (reverseRow i) := by decide
theorem flip_twice : ∀ z : Fin 10, flip (flip z)=z := by decide

def pack3 (a b c : ℕ) := a+10*b+100*c
def pack4 (a b c d : ℕ) := pack3 a b c+1000*d

theorem frame_bound {a b c : ℕ} (ha : a<10) (hb : b<10) (hc : c<10) :
    pack3 a b c<1000 := by unfold pack3; omega
theorem band_bound {a b c d : ℕ} (ha : a<10) (hb : b<10) (hc : c<10) (hd : d<10) :
    pack4 a b c d<10000 := by unfold pack4 pack3; omega

theorem digits3 (z : Fin 3 → Fin 10) (i : Fin 3) :
    digit (pack3 (z 0) (z 1) (z 2)) i=z i := by
  have a := (z 0).isLt
  have b := (z 1).isLt
  have c := (z 2).isLt
  fin_cases i <;> dsimp [digit,pack3] <;> omega
theorem digits4 (z : Fin 4 → Fin 10) (i : Fin 4) :
    digit (pack4 (z 0) (z 1) (z 2) (z 3)) i=z i := by
  have a := (z 0).isLt
  have b := (z 1).isLt
  have c := (z 2).isLt
  have d := (z 3).isLt
  fin_cases i <;> dsimp [digit,pack4,pack3] <;> omega

theorem reconstruct3 {x : ℕ} (hx : x<1000) : pack3 (digit x 0) (digit x 1) (digit x 2)=x := by
  dsimp [digit,pack3]; omega
theorem reconstruct4 {x : ℕ} (hx : x<10000) :
    pack4 (digit x 0) (digit x 1) (digit x 2) (digit x 3)=x := by
  dsimp [digit,pack4,pack3]; omega

def reversePos (d : Fin 4) : Fin 4 := ⟨3-d,by omega⟩
def reverseDigit (x : ℕ) (d : Fin 4) : Fin 10 :=
  ⟨flip (digit x (reversePos d)),flip_small ⟨_,digit_lt ..⟩⟩

theorem reflect_digit (x : ℕ) (d : Fin 4) : digit (reflect x) d=flip (digit x (reversePos d)) := by
  exact digits4 (reverseDigit x) d
theorem reflect_bit (x : ℕ) (i : Fin 6) (d : Fin 4) :
    bit (reflect x) i d=bit x (reverseRow i) (reversePos d) := by
  unfold bit col
  rw [reflect_digit]
  exact flip_palette ⟨_,digit_lt ..⟩ i

theorem reflect_small (x : ℕ) : reflect x<10000 :=
  band_bound (a:=flip (digit x 3)) (b:=flip (digit x 2)) (c:=flip (digit x 1)) (d:=flip (digit x 0))
    (flip_small ⟨_,digit_lt ..⟩) (flip_small ⟨_,digit_lt ..⟩) (flip_small ⟨_,digit_lt ..⟩) (flip_small ⟨_,digit_lt ..⟩)

end SixColumnCoding
