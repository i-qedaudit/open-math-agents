import SixFoldRead
import SixFoldColumns

/-! Six-bit column words and their geometric realization as finite pictures. -/
namespace SixFoldWords
open SixWhiteColumns SixFoldRead
open WeakGrid (Board)

def paint (m : ℕ) : Column := fun i => m.testBit i
def pack (v : Column) := (List.ofFn (fun i : Fin 6 => if v i then 2^(i:ℕ) else 0)).sum
def rotate (m : ℕ) := pack (fun i => m.testBit (5-i.val))
def row (i : ℕ) (w : List ℕ) := w.map (fun m => m.testBit i)
def readMask (w : List ℕ) (j : ℕ) := w[j]?.getD 0
def grid (w : List ℕ) : Board := fun i j => SixFoldRead.cell (row i w) j
def encode (n : ℕ) (g : Board) := List.ofFn (fun j : Fin n => pack (SixRowConnectivity.column g j))
def middle (odd : Bool) (m : ℕ) : List ℕ := if odd then [m] else []
def right (w : List ℕ) := w.reverse.map rotate
def folded (odd : Bool) (w : List ℕ) (m : ℕ) := w++middle odd m++right w

theorem encodes : ∀ v : Column, pack v<64 ∧ paint (pack v)=v := by decide +kernel
theorem decodes : ∀ m : Fin 64, pack (paint m)=m := by decide +kernel
theorem rotate_small (m : ℕ) : rotate m<64 := (encodes _).1
theorem rotate_color (m : ℕ) (i : Fin 6) : (rotate m).testBit i=m.testBit (5-i.val) :=
  congrFun (encodes _).2 i
theorem rotate_twice {m : ℕ} (h : m<64) : rotate (rotate m)=m :=
  (by decide +kernel : ∀ z : Fin 64,rotate (rotate z)=z) ⟨m,h⟩

theorem in_palette : ∀ m : Fin 64,
    (m.val=0 ∨ m.val ∈ SixFoldColumns.palette) ↔ SixRowIntervals.valid (paint m) := by decide +kernel

theorem read_cell (w : List ℕ) (i j : ℕ) : grid w i j=(readMask w j).testBit i := by
  simp only [grid,SixFoldRead.cell,row,List.getElem?_map,readMask]
  cases w[j]? <;> simp

theorem encode_length (n : ℕ) (g : Board) : (encode n g).length=n := by simp [encode]
theorem get_encoded (n : ℕ) (g : Board) (j : ℕ) (hj : j<n) :
    readMask (encode n g) j=pack (SixRowConnectivity.column g j) := by
  simp [encode,readMask,hj]

theorem encode_color (n : ℕ) (g : Board) (i j : ℕ) (hi : i<6) (hj : j<n) :
    grid (encode n g) i j=g i j := by
  rw [read_cell,get_encoded n g j hj]
  exact congrFun (encodes _).2 ⟨i,hi⟩

theorem from_masks (w : List ℕ) (bounded : ∀ m ∈ w,m<64) :
    encode w.length (grid w)=w := by
  apply List.ext_getElem
  · exact encode_length ..
  · intro j lhs rhs
    have h := get_encoded w.length (grid w) j rhs
    simp only [readMask,List.getElem?_eq_getElem lhs,Option.getD_some] at h
    rw [h]
    have eq : SixRowConnectivity.column (grid w) j=paint w[j] := by
      funext i
      change grid w i j=_
      simp [paint,read_cell,readMask,rhs]
    rw [eq]
    exact decodes ⟨w[j],bounded _ (List.getElem_mem rhs)⟩

theorem right_row (w : List ℕ) {i : ℕ} (hi : i<6) : row i (right w)=(row (5-i) w).reverse := by
  simp only [row,right,List.map_map,List.map_reverse]
  congr 1
  apply List.map_congr_left
  intro m _
  exact rotate_color m ⟨i,hi⟩

theorem folded_row (w : List ℕ) (m : ℕ) {i : ℕ} (hi : i<6) (odd : Bool) :
    row i (folded odd w m)=row i w++(if odd then [m.testBit i] else [])++(row (5-i) w).reverse := by
  simp only [folded,row,List.map_append]
  rw [show List.map (fun a : ℕ => a.testBit i) (right w)=(row (5-i) w).reverse from right_row _ hi]
  cases odd <;> rfl

end SixFoldWords
