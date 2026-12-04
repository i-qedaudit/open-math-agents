import OddGridGeometry
import OddBorders

/-! Exact reconstruction of an admissible grid from its two quadrants, two axis lengths
and center color. The grid has fixed coordinates, so no reflection is identified. -/
namespace OddGridEncoding
open OddGridLines OddGridGeometry OddDiagrams OddBorders

structure Data (m : ℕ) where
  nw : Shape m m
  ne : Shape m m
  vertical : Fin (m+1)
  horizontal : Fin (m+1)
  center : Bool

def index (x : ℤ) : ℕ := x.natAbs-1

theorem index_loc (s : Bool) (i : ℕ) : index (loc s i)=i := by
  cases s
  · change (i+1)-1=i
    omega
  · change (i+1)-1=i
    omega

theorem loc_nonzero (s : Bool) (i : ℕ) : loc s i ≠ 0 := by
  cases s <;> simp [loc] <;> omega

theorem loc_sign (s : Bool) (i : ℕ) : decide (0 < loc s i)=s := by
  cases s <;> simp [loc]

theorem loc_index {x : ℤ} (ne : x ≠ 0) : loc (decide (0 < x)) (index x)=x := by
  cases x <;> simp_all [index,loc]
  omega

def Data.quad {m : ℕ} (d : Data m) (sr sc : Bool) : Shape m m := if sr=sc then d.nw else d.ne

def Data.board {m : ℕ} (d : Data m) (i j : ℤ) : Prop :=
  if i=0 then
    if j=0 then d.center=true else index j < d.horizontal.val
  else if j=0 then index i < d.vertical.val
  else (d.quad (decide (0 < i)) (decide (0 < j))).filled (index i) (index j)

theorem at_corner {m : ℕ} (d : Data m) (sr sc : Bool) (i j : ℕ) :
    d.board (loc sr i) (loc sc j) ↔ (d.quad sr sc).filled i j := by
  simp [Data.board,loc_nonzero,index_loc,loc_sign]

theorem at_row_axis {m : ℕ} (d : Data m) (sr : Bool) (i : ℕ) :
    d.board (loc sr i) 0 ↔ i < d.vertical.val := by simp [Data.board,loc_nonzero,index_loc]

theorem at_col_axis {m : ℕ} (d : Data m) (sc : Bool) (j : ℕ) :
    d.board 0 (loc sc j) ↔ j < d.horizontal.val := by simp [Data.board,loc_nonzero,index_loc]

theorem at_center {m : ℕ} (d : Data m) : d.board 0 0 ↔ d.center=true := by simp [Data.board]

theorem coordinates (p : ℤ → Prop) (middle : p 0) (sides : ∀ s i, p (loc s i)) : ∀ x, p x := by
  intro x
  by_cases z : x=0
  · simpa [z] using middle
  · simpa only [loc_index z] using sides (decide (0 < x)) (index x)

noncomputable def record {m : ℕ} {g : Board} (hm : 0 < m) (r : Rules m g) : Data m := by
  classical
  exact {
    nw := quadrant hm r false false
    ne := quadrant hm r false true
    vertical := ⟨peak m (fun i => g (i:ℤ) 0), Nat.lt_succ_of_le (peak_le ..)⟩
    horizontal := ⟨peak m (fun j => g 0 (j:ℤ)), Nat.lt_succ_of_le (peak_le ..)⟩
    center := decide (g 0 0) }

theorem axial_peak {m : ℕ} {w : Line} (hm : 0 < m) (inside : bounded m w)
    (long : longRuns m w) (sym : ∀ z, w (-z) ↔ w z) (s : Bool) (i : ℕ) :
    w (loc s i) ↔ i < peak m (fun j => w (j:ℤ)) := by
  have down : ∀ x y : ℕ, 0 < x → x ≤ y → w y → w x := by
    intro x y xp xy wy
    exact towards_center hm inside long wy (Or.inl ⟨by omega,by omega⟩)
  have h := peak_spec (m:=m) down (i:=i+1) (by omega)
  have e : w ((i:ℤ)+1) ↔ i < peak m (fun j => w (j:ℤ)) := by
    constructor
    · intro wx
      have b := inside _ wx
      exact h.mp ⟨by omega,by simpa using wx⟩
    · intro limit
      simpa using (h.mpr limit).2
  cases s with
  | false => exact (sym _).trans e
  | true => exact e

theorem recover {m : ℕ} {g : Board} (hm : 0 < m) (r : Rules m g) : (record hm r).board=g := by
  classical
  funext i j
  apply propext
  apply coordinates (p:=fun x => ∀ y, (record hm r).board x y ↔ g x y) (x:=i) _ _ j
  · apply coordinates
    · simp [at_center,record]
    · intro sc j
      rw [at_col_axis]
      exact (axial_peak hm (row_bounded r 0) (r.rows 0) (fun z => by simpa using r.turn 0 z) sc j).symm
  · intro sr i
    apply coordinates
    · rw [at_row_axis]
      exact (axial_peak hm (col_bounded r 0) (r.cols 0) (fun z => by simpa using r.turn z 0) sr i).symm
    · intro sc j
      rw [at_corner]
      cases sr <;> cases sc
      · rfl
      · rfl
      · simpa [record, Data.quad, quadrant, loc] using (r.turn (-((i:ℤ)+1)) ((j:ℤ)+1)).symm
      · simpa [record, Data.quad, quadrant, loc] using (r.turn (-((i:ℤ)+1)) (-((j:ℤ)+1))).symm

theorem data_injective (m : ℕ) : Function.Injective (@Data.board m) := by
  rintro ⟨a,b,v,h,z⟩ ⟨a',b',v',h',z'⟩ same
  let d : Data m := ⟨a,b,v,h,z⟩
  let e : Data m := ⟨a',b',v',h',z'⟩
  have color (i j : ℤ) : d.board i j ↔ e.board i j := Iff.of_eq (congrFun (congrFun same i) j)
  have shapes (sr sc : Bool) : d.quad sr sc=e.quad sr sc := by
    apply OddDiagrams.ext
    intro i j
    exact (at_corner d sr sc i j).symm.trans ((color _ _).trans (at_corner e sr sc i j))
  have av : a=a' := shapes false false
  have bv : b=b' := shapes false true
  have vv : v=v' := by
    apply Fin.ext
    have hv (i : ℕ) : i < v.val ↔ i < v'.val :=
      (at_row_axis d false i).symm.trans ((color _ _).trans (at_row_axis e false i))
    have x := hv v.val
    have y := hv v'.val
    omega
  have hh : h=h' := by
    apply Fin.ext
    have hv (j : ℕ) : j < h.val ↔ j < h'.val :=
      (at_col_axis d false j).symm.trans ((color _ _).trans (at_col_axis e false j))
    have x := hv h.val
    have y := hv h'.val
    omega
  have zz : z=z' := by
    have c := (at_center d).symm.trans ((color _ _).trans (at_center e))
    change (z=true ↔ z'=true) at c
    cases z <;> cases z' <;> simp_all
  subst a' b' v' h' z'
  rfl

noncomputable def admissibleEquiv {m : ℕ} (hm : 0 < m) :
    {g : Board // Rules m g} ≃ {d : Data m // Rules m d.board} where
  toFun g := ⟨record hm g.prop, by rw [recover]; exact g.prop⟩
  invFun d := ⟨d.val.board,d.prop⟩
  left_inv g := Subtype.ext (recover hm g.prop)
  right_inv d := Subtype.ext (data_injective m (recover hm d.prop))

end OddGridEncoding
