import SixFoldTotals
import SixFoldCenter

/-! The seam score measures half the color changes across all six horizontal lines. -/
namespace SixFoldAcross
open SixFoldColumns SixFoldWords SixFoldState SixFoldTotals SixFoldArcs SixFoldCenter SixFoldSymmetry
open SixFoldLineScore Finset

def seamChanges (a : ℕ) := total (fun i => toggle (a.testBit i) (a.testBit (5-i)))

theorem even_close (l : List ℕ) (m : ℕ) : closeClues (state l) false m=seamChanges (lastMask l)/2 := by
  simp only [closeClues,Bool.false_eq_true,if_false,countP_eq,seamChanges]
  congr 1
  apply total_congr
  intro i hi
  have a := last_white l ⟨i,hi⟩
  have b := last_white l ⟨5-i,by omega⟩
  change white (state l) i=_ at a
  change white (state l) (5-i)=_ at b
  rw [a,b]
  cases (lastMask l).testBit i <;> cases (lastMask l).testBit (5-i) <;> rfl

theorem seam_even (a : ℕ) : seamChanges a=2*(seamChanges a/2) := by
  let f (i : ℕ) := toggle (a.testBit i) (a.testBit (5-i))
  have h : seamChanges a=2*(f 0+f 1+f 2) := by
    change total f=_
    simp only [total,rows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    have e0 : f 5=f 0 := toggle_comm _ _
    have e1 : f 4=f 1 := toggle_comm _ _
    have e2 : f 3=f 2 := toggle_comm _ _
    omega
  omega

theorem twice_across (w : List ℕ) : 2*RectGrid.rowScore 6 w.length (grid w)=
    total (fun i => between false (row i w) false) := by
  rw [RectGrid.rowScore,Finset.mul_sum,total_range]
  apply total_congr
  intro i _
  change 2*WeakLines.count w.length (SixFoldRead.cell (row i w))=_
  have len : (row i w).length=w.length := by simp [row]
  rw [←len]
  exact twice_count _

theorem even_across (l : List ℕ) (m : ℕ) :
    RectGrid.rowScore 6 (folded false l m).length (grid (folded false l m))=delta l+closeClues (state l) false m := by
  let a (i : ℕ) := SixFoldLineScore.changes false (row i l)
  let d (i : ℕ) := toggle ((lastMask l).testBit i) ((lastMask l).testBit (5-i))
  have eq := twice_across (folded false l m)
  have parts : total (fun i => between false (row i (folded false l m)) false)=total (fun i => (a i+a (5-i))+d i) := by
    apply total_congr
    intro i hi
    rw [folded_row _ _ hi]
    simpa [a,d,last_color] using closed_pair false false (row i l) (row (5-i) l)
  rw [parts,total_add,total_add,total_rev] at eq
  change 2*_=delta l+delta l+seamChanges (lastMask l) at eq
  rw [even_close]
  have even := seam_even (lastMask l)
  omega

theorem odd_across (l : List ℕ) (m : ℕ) (cs : m ∈ options true) :
    RectGrid.rowScore 6 (folded true l m).length (grid (folded true l m))=delta l+SixFoldColumns.changes (state l) m := by
  let a (i : ℕ) := SixFoldLineScore.changes false (row i l)
  let d (i : ℕ) := toggle ((lastMask l).testBit i) (m.testBit i)
  have symmetric (i : ℕ) (hi : i<6) : m.testBit i=m.testBit (5-i) := by
    have tab : ∀ z : Fin 64,z.val ∈ options true → ∀ j : Fin 6,z.val.testBit j=z.val.testBit (5-j.val) := by decide +kernel
    have bound : m<64 := by simp [options] at cs; omega
    exact tab ⟨m,bound⟩ cs ⟨i,hi⟩
  have eq := twice_across (folded true l m)
  have parts : total (fun i => between false (row i (folded true l m)) false)=
      total (fun i => ((a i+a (5-i))+d i)+d (5-i)) := by
    apply total_congr
    intro i hi
    rw [folded_row _ _ hi]
    have h := closed_center false false (m.testBit i) (row i l) (row (5-i) l)
    simp only [if_true,List.append_assoc,List.cons_append,List.nil_append,last_color] at h ⊢
    change _=_+toggle ((lastMask l).testBit (5-i)) (m.testBit (5-i))
    rwa [←symmetric i hi]
  rw [parts,total_add,total_add,total_add,total_rev a,total_rev d] at eq
  change 2*_=delta l+delta l+total d+total d at eq
  rw [change_weight]
  change _=delta l+total d
  omega

end SixFoldAcross
