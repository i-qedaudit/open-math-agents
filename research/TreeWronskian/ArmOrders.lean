import OrderedBlocks
import PinnedTreeWalk

namespace TreeWronskian

open Equiv Finset ParentTree
open scoped BigOperators Classical

/-- Start a new arm at the first edge of each block in written vertex order. -/
def armStarts : (ds : List ℕ) → Fin ds.sum → Bool
  | [], i => Fin.elim0 i
  | d::ds, i => Fin.addCases (fun j : Fin d => decide (j.val=0)) (armStarts ds) i

theorem start_left (d : ℕ) (ds : List ℕ) (i : Fin d) : armStarts (d::ds) (i.castAdd ds.sum)=decide (i.val=0) := by
  change Fin.addCases (motive := fun _ : Fin (d+ds.sum) => Bool) (fun j : Fin d => decide (j.val=0)) (armStarts ds) (i.castAdd ds.sum)=_
  rw [Fin.addCases_left]

theorem start_right (d : ℕ) (ds : List ℕ) (i : Fin ds.sum) : armStarts (d::ds) (i.natAdd d)=armStarts ds i := by
  change Fin.addCases (motive := fun _ : Fin (d+ds.sum) => Bool) (fun j : Fin d => decide (j.val=0)) (armStarts ds) (i.natAdd d)=_
  rw [Fin.addCases_right]

theorem start_at_zero (ds : List ℕ) (i : Fin ds.sum) (h : i.val=0) : armStarts ds i=true := by
  induction ds with
  | nil => exact Fin.elim0 i
  | cons d ds ih =>
    revert h
    refine Fin.addCases (motive := fun v : Fin (d+ds.sum) => v.val=0 → armStarts (d::ds) v=true)
      (fun j hj => ?_) (fun j hj => ?_) i
    · rw [start_left]; exact decide_eq_true hj
    · rw [start_right]; apply ih
      change d+j.val=0 at hj
      omega

def prevSlot {n : ℕ} (j : Fin n) : Fin n := ⟨j.val-1,lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

theorem prev_left {d n : ℕ} (i : Fin d) : prevSlot (i.castAdd n)=(prevSlot i).castAdd n := Fin.ext rfl

theorem prev_right {d n : ℕ} (i : Fin n) (h : 0 < i.val) : prevSlot (i.natAdd d)=(prevSlot i).natAdd d := by
  apply Fin.ext
  change d+i.val-1=d+(i.val-1)
  omega

theorem strict_prev {n : ℕ} {A : Type*} [Preorder A] (f : Fin n → A) :
    StrictMono f ↔ ∀ i, 0 < i.val → f (prevSlot i)<f i := by
  constructor
  · intro hf i hi
    apply hf
    change i.val-1 < i.val
    omega
  · intro h
    cases n with
    | zero => exact fun {i} => Fin.elim0 i
    | succ n =>
      rw [Fin.strictMono_iff_lt_succ]
      intro j
      have he : prevSlot j.succ = j.castSucc := by apply Fin.ext; simp [prevSlot]
      simpa only [he] using h j.succ (by simp)

theorem ordered_arms {A : Type*} [Preorder A] (ds : List ℕ) (f : Fin ds.sum → A) :
    orderedBlocks ds f ↔ ∀ i, armStarts ds i=false → f (prevSlot i)<f i := by
  induction ds with
  | nil => exact ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩
  | cons d ds ih =>
    change Fin (d+ds.sum) → A at f
    change (StrictMono (fun i : Fin d => f (i.castAdd ds.sum)) ∧ orderedBlocks ds (fun i => f (i.natAdd d))) ↔
      ∀ i : Fin (d+ds.sum), armStarts (d::ds) i=false → f (@prevSlot (d+ds.sum) i)<f i
    rw [strict_prev,ih]
    constructor
    · rintro ⟨hl,hr⟩ i
      refine Fin.addCases (motive := fun v : Fin (d+ds.sum) => armStarts (d::ds) v=false → f (@prevSlot (d+ds.sum) v)<f v)
        (fun j hj => ?_) (fun j hj => ?_) i
      · rw [start_left] at hj
        rw [prev_left]
        exact hl j (Nat.pos_of_ne_zero (of_decide_eq_false hj))
      · rw [start_right] at hj
        have hp : 0<j.val := Nat.pos_of_ne_zero (fun h => by simp [start_at_zero ds j h] at hj)
        rw [prev_right j hp]
        exact hr j hj
    · intro h
      constructor
      · intro j hj
        have hz : armStarts (d::ds) (j.castAdd ds.sum)=false := by simp [start_left,hj.ne']
        simpa only [prev_left] using h _ hz
      · intro j hj
        have hp : 0<j.val := Nat.pos_of_ne_zero (fun h => by simp [start_at_zero ds j h] at hj)
        simpa only [prev_right j hp] using h (j.natAdd d) (by rw [start_right,hj])

end TreeWronskian
