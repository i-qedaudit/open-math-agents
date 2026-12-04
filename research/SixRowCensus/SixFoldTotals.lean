import SixFoldPaths
import SixFoldBridge
import BlackLower

/-! Sum by rows or by columns, and accumulate the prefix score without recounting a completed run. -/
namespace SixFoldTotals
open SixFoldWords SixFoldState SixFoldColumns SixFoldLineScore SixFoldPaths
open Finset
open WeakGrid (transpose)

def total (f : ℕ → ℕ) := (rows.map f).sum
def used (m : ℕ) := if m=0 then 0 else 1
def down (w : List ℕ) := (w.map used).sum
def delta (w : List ℕ) := total fun i => SixFoldLineScore.changes false (row i w)
def route (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | m::r => clueGain s m+route (successor s m) r

theorem total_add (f g : ℕ → ℕ) : total (fun i => f i+g i)=total f+total g := by
  simp [total,rows]
  omega
theorem total_rev (f : ℕ → ℕ) : total (fun i => f (5-i))=total f := by
  simp [total,rows]
  omega
theorem total_congr {f g : ℕ → ℕ} (h : ∀ i<6,f i=g i) : total f=total g := by
  exact congrArg List.sum (List.map_congr_left (fun i hi => h i ((SixFoldSteps.row_member i).mp hi)))
theorem total_range (f : ℕ → ℕ) : (∑ i ∈ range 6,f i)=total f := by
  simp [total,rows,sum_range_succ]
  omega

theorem sum_word (w : List ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range w.length,f (readMask w j))=(w.map f).sum := by
  induction w with
  | nil => simp
  | cons m w ih =>
    rw [List.length_cons,sum_range_succ']
    change (∑ i ∈ range w.length,f (readMask w i))+f m=_
    simp [ih,Nat.add_comm]

theorem countP_eq (p : ℕ → Bool) : rows.countP p=total (fun i => if p i then 1 else 0) := by
  simp only [rows,total,List.countP_cons,List.countP_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem change_weight (l : List ℕ) (m : ℕ) : SixFoldColumns.changes (state l) m=
    total (fun i => toggle ((lastMask l).testBit i) (m.testBit i)) := by
  rw [SixFoldColumns.changes,countP_eq]
  apply total_congr
  intro i hi
  rw [show white (state l) i=(lastMask l).testBit i from last_white l ⟨i,hi⟩]
  cases (lastMask l).testBit i <;> cases m.testBit i <;> rfl

theorem delta_add (l : List ℕ) (m : ℕ) : delta (l++[m])=delta l+SixFoldColumns.changes (state l) m := by
  rw [delta,delta,change_weight,←total_add]
  apply total_congr
  intro i _
  rw [show row i (l++[m])=row i l++[m.testBit i] by simp [row],changes_append,last_color]
  simp [SixFoldLineScore.changes]

theorem route_append (s : ℕ) (l r : List ℕ) : route s (l++r)=route s l+route (l.foldl successor s) r := by
  induction l generalizing s with
  | nil => simp [route]
  | cons m l ih => simp [route,ih,Nat.add_assoc]

theorem prefix_score (l : List ℕ) (ok : scans 0 l) : route 0 l=2*down l+delta l := by
  induction l using List.reverseRecOn with
  | nil => simp [route,down,delta,total,rows,row,SixFoldLineScore.changes]
  | append_singleton l m ih =>
    obtain ⟨prev,step,_⟩ := (append_scan _ _ _).mp ok
    have eq : clueGain (state l) m=2*used m+SixFoldColumns.changes (state l) m := by
      by_cases empty : m=0
      · subst m
        have zero : state l=0 := by simpa [possible,state] using step
        simp [zero,clueGain,used,SixFoldColumns.changes,rows,white,age]
      · simp [clueGain,used,empty]
    rw [route_append,ih prev,delta_add]
    change _+(clueGain (state l) m+0)=_
    rw [eq]
    simp only [down,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

theorem full_score (s : ℕ) (o : Bool) (m : ℕ) (l : List ℕ) :
    score s o m l=route s l+closeClues (l.foldl successor s) o m := by
  induction l generalizing s with
  | nil => simp [score,route]
  | cons a l ih => simp [score,route,ih,Nat.add_assoc]

end SixFoldTotals
