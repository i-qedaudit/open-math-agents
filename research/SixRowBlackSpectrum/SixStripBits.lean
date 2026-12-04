import SixStripData

/-! Interpret the strip bitmasks as white intervals and horizontal neighbors. -/
namespace SixStripBits
open SixStripData SixWhiteColumns

def bit (x i d : ℕ) := (col x d).testBit i
def step (x y : ℕ) := ∃ i : Fin 6, x.testBit i=true ∧ y.testBit i=true

theorem digit_lt (x j : ℕ) : digit x j<10 := Nat.mod_lt _ (by decide)
theorem palette_table : ∀ i : Fin 10, columns[(i:ℕ)]?.getD 0<64 ∧ columns[(i:ℕ)]?.getD 0 ∈ columns := by decide
theorem palette (x d : ℕ) : col x d<64 ∧ col x d ∈ columns := palette_table ⟨_,digit_lt x d⟩

theorem no_overlap_table : ∀ a b : Fin 64, disjoint a b=true ↔
    ∀ i : Fin 6, (a:ℕ).testBit i=true → (b:ℕ).testBit i=false := by decide +kernel
theorem overlap_table : ∀ a b : Fin 64, overlap a b=true ↔ step a b := by unfold step; decide +kernel
theorem overlap_iff {x y : ℕ} (hx : x<64) (hy : y<64) : overlap x y=true ↔ step x y :=
  overlap_table ⟨x,hx⟩ ⟨y,hy⟩

theorem bits_zero {v : ℕ} (bound : v<64) : v=0 ↔ ∀ i : Fin 6, v.testBit i=false := by
  exact (by decide : ∀ k : Fin 64, (k:ℕ)=0 ↔ ∀ i : Fin 6, (k:ℕ).testBit i=false) ⟨v,bound⟩

theorem complement_small {a : ℕ} (ha : a<64) : blackMask a<64 :=
  (by decide : ∀ t : Fin 64, blackMask t<64) ⟨a,ha⟩
theorem complement_bit {i : ℕ} (hi : i<6) (a : ℕ) : (blackMask a).testBit i= !a.testBit i := by
  have white := (by decide : ∀ z : Fin 6, (63:ℕ).testBit z=true) ⟨i,hi⟩
  unfold blackMask
  rw [Nat.testBit_xor,show (63:ℕ).testBit i=true from white]
  cases a.testBit i <;> decide

theorem every_black {a b c d : ℕ} (ha : a<64) : ((a &&& b &&& c &&& d)==0) = true ↔
    ∀ i : Fin 6, a.testBit i=false ∨ b.testBit i=false ∨ c.testBit i=false ∨ d.testBit i=false := by
  rw [beq_iff_eq,bits_zero (lt_of_le_of_lt (Nat.le_trans (Nat.and_le_left ..) (Nat.le_trans (Nat.and_le_left ..) (Nat.and_le_left ..))) ha)]
  apply forall_congr'
  intro i
  simp only [Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> decide

theorem no_hole {a b c : ℕ} (ha : a<64) : noHole a b c=true ↔
    ∀ i : Fin 6, a.testBit i=false → b.testBit i=true → c.testBit i=true := by
  unfold noHole
  rw [beq_iff_eq,bits_zero (lt_of_le_of_lt (Nat.le_trans (Nat.and_le_left ..) (Nat.and_le_left ..)) (complement_small ha))]
  apply forall_congr'
  intro i
  simp only [Nat.testBit_and,complement_bit i.isLt]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> decide

def HasInterval (v : Fin 4 → Bool) := ∃ l u : Fin 4, l ≤ u ∧ ∀ d : Fin 4, v d=false ↔ l ≤ d ∧ d ≤ u
instance (v : Fin 4 → Bool) : Decidable (HasInterval v) := by unfold HasInterval; infer_instance
def noSkip (a b c : Bool) := a=false → b=true → c=true
instance (a b c : Bool) : Decidable (noSkip a b c) := by unfold noSkip; infer_instance

theorem four_cells : ∀ v : Fin 4 → Bool, HasInterval v ↔
    (v 0=false ∨ v 1=false ∨ v 2=false ∨ v 3=false) ∧ noSkip (v 0) (v 1) (v 2) ∧
    noSkip (v 0) (v 1) (v 3) ∧ noSkip (v 0) (v 2) (v 3) ∧ noSkip (v 1) (v 2) (v 3) := by decide +kernel

theorem band_semantics (x : ℕ) : bandOK x=true ↔
    (step (col x 0) (col x 1) ∧ step (col x 1) (col x 2) ∧ step (col x 2) (col x 3)) ∧
    ∀ i : Fin 6, HasInterval (fun d => bit x i d) := by
  simp only [bandOK,Bool.and_eq_true,overlap_iff (palette ..).1 (palette ..).1,
    every_black (palette ..).1,no_hole (palette ..).1]
  unfold bit
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨ab,bc⟩,cd⟩,dark⟩,abc⟩,abd⟩,acd⟩,bcd⟩
    exact ⟨⟨ab,bc,cd⟩,fun i => (four_cells _).mpr ⟨dark i,abc i,abd i,acd i,bcd i⟩⟩
  · rintro ⟨⟨ab,bc,cd⟩,inside⟩
    have data (i : Fin 6) := (four_cells _).mp (inside i)
    exact ⟨⟨⟨⟨⟨⟨⟨ab,bc⟩,cd⟩,fun i => (data i).1⟩,fun i => (data i).2.1⟩,fun i => (data i).2.2.1⟩,
      fun i => (data i).2.2.2.1⟩,fun i => (data i).2.2.2.2⟩

end SixStripBits
