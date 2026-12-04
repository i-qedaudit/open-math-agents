import SixFoldSymmetry
import SixFoldSteps
import SixFoldConnections

/-! The consecutive-column connectivity test on the left half of a symmetric picture. -/
namespace SixFoldBridge
open SixFoldWords SixFoldSteps SixFoldState SixFoldSymmetry SixFoldArcs SixFoldColumns
open SixRowIntervals SixRowConnectivity SixFoldConnections

def nextMask (l : List ℕ) (o : Bool) (m : ℕ) := if o then m else rotate (lastMask l)

theorem adjacent (p : ℕ) (l : List ℕ) : joined p l ↔
    (0<l.length → bridge p (readMask l 0)) ∧
    ∀ j,j+1<l.length → bridge (readMask l j) (readMask l (j+1)) := by
  induction l generalizing p with
  | nil => simp [joined]
  | cons m l ih =>
    rw [joined,ih]
    simp only [List.length_cons,Nat.zero_lt_succ,true_implies]
    constructor
    · rintro ⟨first,head,edges⟩
      refine ⟨first,?_⟩
      intro j bound
      cases j with
      | zero => exact head (by omega)
      | succ j => exact edges j (by omega)
    · rintro ⟨first,steps⟩
      exact ⟨first,fun h => steps 0 (by omega),fun j hj => steps (j+1) (by omega)⟩

theorem left_read (l : List ℕ) (o : Bool) (m : ℕ) {j : ℕ} (hj : j<l.length) :
    readMask (folded o l m) j=readMask l j := by
  simp only [readMask,folded,List.append_assoc,List.getElem?_append_left hj]

theorem next_read (l : List ℕ) (o : Bool) (m : ℕ) (hn : 0<l.length) :
    readMask (folded o l m) l.length=nextMask l o m := by
  cases o with
  | true => simp [nextMask,folded,middle,readMask,List.append_assoc]
  | false =>
    simp only [nextMask,Bool.false_eq_true,if_false,folded,middle,List.append_nil,readMask,
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,right,List.getElem?_map]
    rw [show l.reverse[0]?=l.getLast? from List.head?_eq_getElem?.symm.trans List.head?_reverse]
    have ex : l ≠ [] := by rintro rfl; simp at hn
    simp [lastMask,List.getLast?_eq_some_getLast ex]

theorem last_read (l : List ℕ) (hn : 0<l.length) : readMask l (l.length-1)=lastMask l := by
  have ne : l ≠ [] := by rintro rfl; simp at hn
  simp [readMask,lastMask,List.getLast?_eq_some_getLast ne,show l.length-1<l.length by omega,List.getLast_eq_getElem]

theorem left_links (l : List ℕ) (o : Bool) (m : ℕ) : (joined 0 l ∧ bridge (lastMask l) (nextMask l o m)) ↔
    ∀ j,j<l.length → bridge (readMask (folded o l m) j) (readMask (folded o l m) (j+1)) := by
  rw [adjacent]
  have head : 0<l.length → bridge 0 (readMask l 0) := fun _ => Or.inl rfl
  constructor
  · rintro ⟨⟨_,edges⟩,mid⟩ j hj
    rw [left_read l o m hj]
    by_cases inner : j+1<l.length
    · rw [left_read l o m inner]
      exact edges j inner
    · have eq : j+1=l.length := by omega
      rw [eq,next_read l o m (by omega),show j=l.length-1 by omega,last_read l (by omega)]
      exact mid
  · intro edges
    refine ⟨⟨head,?_⟩,?_⟩
    · intro j hj
      simpa only [left_read l o m (by omega : j<l.length),left_read l o m hj] using edges j (by omega)
    · by_cases small : 0<l.length
      · have h := edges (l.length-1) (by omega)
        rwa [left_read l o m (by omega),last_read l small,show l.length-1+1=l.length by omega,next_read l o m small] at h
      · have eq : l=[] := List.length_eq_zero_iff.mp (by omega)
        subst l
        exact Or.inl rfl

theorem col_eq (w : List ℕ) (j : ℕ) : column (grid w) j=paint (readMask w j) := funext (fun _ => read_cell ..)

theorem center_bridges (l : List ℕ) (o : Bool) (m : ℕ)
    (bounded : ∀ z ∈ folded o l m,z<64)
    (cols : ∀ j<(folded o l m).length, RectLines.Minimum 3 6 (WeakGrid.transpose (grid (folded o l m)) j)) :
    toMiddle (folded o l m).length (grid (folded o l m)) ↔ joined 0 l ∧ bridge (lastMask l) (nextMask l o m) := by
  let w := folded o l m
  rw [left_links]
  have len : w.length=width o l.length := folded_width ..
  have cutoff (j : ℕ) : 2*j+1<w.length ↔ j<l.length := by cases o <;> simp [width] at len <;> omega
  have alive (j : ℕ) (hj : j<w.length) : live (column (grid w) j) ↔ readMask w j ≠ 0 := by
    have legal : valid (column (grid w) j) := (minimum_iff _).mp (cols j hj)
    have h : readMask w j<64 := by simp [readMask,hj,bounded _ (List.getElem_mem hj)]
    have test : ∀ x : Fin 64,(∃ i : Fin 6, x.val.testBit i=true) ↔ x.val ≠ 0 := by decide +kernel
    rw [occupied _ legal,col_eq]
    exact test ⟨_,h⟩
  have meet (j : ℕ) : touch (readMask w j) (readMask w (j+1)) ↔
      ∃ i<6,grid w i j=true ∧ grid w i (j+1)=true := by
    simp only [read_cell,touch]
    exact ⟨fun ⟨i,a,b⟩ => ⟨i,i.isLt,a,b⟩,fun ⟨i,b,a,c⟩ => ⟨⟨i,b⟩,a,c⟩⟩
  constructor
  · intro h j hj
    by_cases z : readMask w j=0
    · exact Or.inl z
    · have cut := (cutoff j).mpr hj
      exact Or.inr ((meet j).mpr (h j cut ((alive j (by omega)).mpr z)))
  · intro h j cut active
    change 2*j+1<w.length at cut
    have iz : readMask w j ≠ 0 := (alive j (by omega)).mp active
    exact (meet j).mp ((h j ((cutoff j).mp cut)).resolve_left iz)

end SixFoldBridge
