import SixFoldWords
import SixFoldArcs

/-! Rotation of a column word, extraction of its left half and recovery of its centre. -/
namespace SixFoldSymmetry
open SixFoldWords SixFoldArcs
open FerlandBounds WeakGrid

def width (o : Bool) (t : ℕ) := 2*t+o.toNat
def midpoint (o : Bool) (w : List ℕ) (t : ℕ) := if o then readMask w t else 0

theorem folded_width (l : List ℕ) (m : ℕ) (o : Bool) : (folded o l m).length=width o l.length := by
  cases o <;> simp [folded,middle,right,width] <;> omega

theorem read_right (w : List ℕ) (j : ℕ) (hj : j<w.length) :
    readMask (right w) j=rotate (readMask w (w.length-1-j)) := by
  have other : w.length-1-j<w.length := by omega
  simp [right,readMask,hj,other,List.getElem_reverse]

theorem right_append (a b : List ℕ) : right (a++b)=right b++right a := by simp [right]
theorem twice (w : List ℕ) (bound : ∀ m ∈ w,m<64) : right (right w)=w := by
  simp only [right,←List.map_reverse,List.reverse_reverse,List.map_map]
  conv_rhs => rw [←List.map_id w]
  exact List.map_congr_left (fun m hm => rotate_twice (bound m hm))

theorem middle_fixed {o : Bool} {m : ℕ} (h : m ∈ options o) : right (middle o m)=middle o m := by
  cases o
  · rfl
  · simp [options] at h
    rcases h with rfl|rfl|rfl <;> decide
theorem fixed (o : Bool) (l : List ℕ) (m : ℕ) (bounds : ∀ a ∈ l,a<64) (ok : m ∈ options o) :
    right (folded o l m)=folded o l m := by
  simp only [folded,right_append,twice l bounds,middle_fixed ok,List.append_assoc]

theorem at_fixed {w : List ℕ} (h : right w=w) {j : ℕ} (hj : j<w.length) :
    readMask w j=rotate (readMask w (w.length-1-j)) := by
  conv_lhs => rw [←h]
  exact read_right w j hj

theorem grid_turn {w : List ℕ} (h : right w=w) : Symmetric 6 w.length (grid w) := by
  intro i hi j hj
  have eq := at_fixed h (j:=w.length-1-j) (by omega)
  rw [show w.length-1-(w.length-1-j)=j by omega] at eq
  simp only [read_cell,eq]
  exact (rotate_color _ ⟨5-i,by omega⟩).trans (by rw [show 5-(5-i)=i by omega])

theorem encode_turn {n : ℕ} {g : Board} (rot : Symmetric 6 n g) : right (encode n g)=encode n g := by
  let w := encode n g
  have len : w.length=n := encode_length ..
  apply List.ext_getElem
  · simp [right]
  · intro j a b
    have hj : j<n := by simpa [encode] using b
    have eq := read_right w j (by omega)
    have pair : pack (SixRowConnectivity.column g j)=rotate (pack (SixRowConnectivity.column g (n-1-j))) := by
      unfold rotate
      apply congrArg pack
      funext i
      have e := congrFun (encodes (SixRowConnectivity.column g (n-1-j))).2 ⟨5-i.val,by omega⟩
      exact (rot i i.isLt j hj).symm.trans e.symm
    rw [len] at eq
    have same : readMask (right w) j=readMask w j := eq.trans (by
      rw [show w=encode n g from rfl,get_encoded n g (n-1-j) (by omega),get_encoded n g j hj,pair])
    simpa only [w,readMask,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,Option.getD_some] using same

theorem recover {w : List ℕ} {t : ℕ} {o : Bool} (len : w.length=width o t) (turn : right w=w) :
    folded o (w.take t) (midpoint o w t)=w := by
  have tail : right (w.take t)=w.drop (w.length-t) := by
    simp only [right,List.reverse_take,List.map_drop]
    exact congrArg (List.drop (w.length-t)) turn
  unfold folded
  rw [tail]
  cases o with
  | false =>
    change w.length=2*t+0 at len
    simp [middle,show w.length-t=t by omega]
  | true =>
    change w.length=2*t+1 at len
    have ht : t<w.length := by omega
    rw [show w.length-t=t+1 by omega,List.append_assoc]
    simp only [middle,midpoint,if_true,List.singleton_append,readMask,List.getElem?_eq_getElem ht,Option.getD_some,←List.drop_eq_getElem_cons ht,List.take_append_drop]

theorem take_left (o : Bool) (l : List ℕ) (m : ℕ) : (folded o l m).take l.length=l := by
  rw [folded,List.append_assoc,List.take_append_of_le_length (Nat.le_refl _),List.take_length]

theorem mid_mask (o : Bool) (l : List ℕ) (m : ℕ) (ok : m ∈ options o) :
    midpoint o (folded o l m) l.length=m := by
  cases o with
  | false => simpa [options,midpoint] using (show 0=m by simpa [options] using (show m=0 by simpa [options] using ok).symm)
  | true =>
    simp [midpoint,folded,middle,readMask,List.append_assoc]

end SixFoldSymmetry
