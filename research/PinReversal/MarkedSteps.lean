import ExactReversal

namespace PinnedReversal

open Equiv Finset TreeWronskian TreeWronskian.ParentTree
open scoped BigOperators Classical

def markedWeight (q : ℕ) : List (ℕ × Bool) → ℕ → ℕ → ℕ
  | [], h, t => if h=t then 1 else 0
  | (e,c)::w, h, t =>
      let b := h+e
      let r := b-q
      if q≤b then heightFactor q r*(if c=true ∧ r≠0 then 0 else markedWeight q w r t) else 0

def stepList {m : ℕ} (start : Fin m → Bool) (f : Fin m → ℕ) := (List.ofFn fun i => (f i,start i)).reverse

theorem pinned_steps {m : ℕ} (q : ℕ) (start : Fin m → Bool) (e : Fin (m+1) → ℕ) (h : ℕ) :
    pinnedWalk q start e h = if e 0=0 then markedWeight q (stepList start (fun i => e i.succ)) h 0 else 0 := by
  induction m generalizing h with
  | zero =>
    by_cases hz : e 0=0 <;> simp [pinnedWalk,stepList,markedWeight,hz]
  | succ m ih =>
    let f (i : Fin (m+1)) := (e i.succ,start i)
    have he : stepList start (fun i => e i.succ)=f (Fin.last m)::
        stepList (fun i : Fin m => start i.castSucc) (fun i => e i.castSucc.succ) := by
      change (List.ofFn f).reverse=_
      rw [List.ofFn_succ',List.concat_eq_append,List.reverse_concat]
      rfl
    rw [he,pinnedWalk]
    change _= if e 0=0 then markedWeight q ((e (Fin.last (m+1)),start (Fin.last m))::_) h 0 else 0
    rw [markedWeight]
    have hz : (0 : Fin (m+1)).castSucc=(0 : Fin (m+2)) := rfl
    have hc (i : Fin m) : i.castSucc.succ=i.succ.castSucc := rfl
    have hlast : (Fin.last m).succ=Fin.last (m+1) := rfl
    simp only [ih,hz,hc]
    set b := e (Fin.last (m+1))+h with hbval
    have hb : h+e (Fin.last (m+1))=b := Nat.add_comm ..
    change (b.descFactorial q * _) = _
    rw [hb]
    by_cases hs : q≤b
    · have hh : heightFactor q (b-q)=b.descFactorial q := by simp [heightFactor,Nat.sub_add_cancel hs]
      rw [if_pos hs,hh]
      cases start (Fin.last m) <;> by_cases hr : b-q=0 <;> by_cases h0 : e 0=0 <;>
        simp [hr,h0]
    · rw [if_neg hs,Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hs),zero_mul,ite_self]

def markArm : List ℕ → List (ℕ × Bool)
  | [] => []
  | e::w => (e,true)::w.map fun a => (a,false)

private theorem free_prefix (q : ℕ) (w : List ℕ) (e : ℕ) (tail : List (ℕ × Bool)) (h t : ℕ) :
    markedWeight q ((w.map (fun a => (a,false)))++(e,true)::tail) h t =
      wordWeight q (w++[e]) h 0*markedWeight q tail 0 t := by
  induction w generalizing h with
  | nil =>
    simp only [List.map_nil,List.nil_append,markedWeight,wordWeight]
    by_cases hb : q≤h+e <;> by_cases hr : h+e-q=0 <;> simp [hb,hr]
  | cons a w ih =>
    simp only [List.map_cons,List.cons_append,markedWeight,wordWeight,Bool.false_eq_true,false_and,if_false]
    by_cases hb : q≤h+a <;> simp [hb,ih,mul_assoc]

theorem arm_then (q : ℕ) (w : List ℕ) (tail : List (ℕ × Bool)) (t : ℕ) :
    markedWeight q ((markArm w).reverse++tail) 0 t =
      wordWeight q w.reverse 0 0*markedWeight q tail 0 t := by
  cases w with
  | nil => simp [markArm,wordWeight]
  | cons e w =>
    simp only [markArm,List.reverse_cons,←List.map_reverse,List.append_assoc,List.singleton_append]
    exact free_prefix ..

theorem mark_ofFn {d : ℕ} (f : Fin d → ℕ) :
    List.ofFn (fun i => (f i,decide (i.val=0)))=markArm (List.ofFn f) := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [List.ofFn_succ,List.ofFn_succ (f:=f),markArm,List.map_ofFn]
    simp [Function.comp_def]

theorem step_cons (d : ℕ) (ds : List ℕ) (f : Fin (d+ds.sum) → ℕ) :
    stepList (armStarts (d::ds)) f=stepList (armStarts ds) (fun j => f (j.natAdd d))++
      (markArm (List.ofFn (fun i : Fin d => f (i.castAdd ds.sum)))).reverse := by
  unfold stepList
  change (List.ofFn (n:=d+ds.sum) (fun i => (f i,armStarts (d::ds) i))).reverse=_
  rw [List.ofFn_add,List.reverse_append]
  simp only [start_right]
  congr 1
  apply congrArg List.reverse
  change List.ofFn (fun i : Fin d => (f (i.castAdd ds.sum),armStarts (d::ds) (i.castAdd ds.sum))) = _
  simp_rw [start_left]
  exact mark_ofFn _

theorem steps_then (ds : List ℕ) (q : ℕ) (f : Fin ds.sum → ℕ) (tail : List (ℕ × Bool)) (t : ℕ) :
    markedWeight q (stepList (armStarts ds) f++tail) 0 t=blockWeight q ds f*markedWeight q tail 0 t := by
  induction ds generalizing tail with
  | nil => simp [stepList,blockWeight]
  | cons d ds ih =>
    change Fin (d+ds.sum) → ℕ at f
    rw [step_cons,List.append_assoc,ih,arm_then]
    change _ = (wordWeight q (List.ofFn (fun i : Fin d => f (i.castAdd ds.sum))).reverse 0 0 *
      blockWeight q ds (fun i => f (i.natAdd d)))*markedWeight q tail 0 t
    ac_rfl

theorem pinned_blocks (ds : List ℕ) (q : ℕ) (e : Fin (ds.sum+1) → ℕ) :
    pinnedWalk q (armStarts ds) e 0=if e 0=0 then blockWeight q ds (fun j => e j.succ) else 0 := by
  rw [pinned_steps]
  have h := steps_then ds q (fun j => e j.succ) [] 0
  simpa only [List.append_nil,markedWeight,if_true,mul_one] using congrArg (fun v => if e 0=0 then v else 0) h

end PinnedReversal
