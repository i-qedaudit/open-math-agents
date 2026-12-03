import Mathlib

/-! Primitive base-five Kaprekar indices of odd width.
The ordered digit counts are (1,a,b,a,c+1). -/
namespace FiveIndex

@[ext] structure Index where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Repr

def mass (x : Index) := 2*x.a+x.b+x.c

def good (x : Index) := 2≤x.a ∧ 2≤x.b ∧ x.b%2=0 ∧ x.c%2=1 ∧
  (x.a%2=0 ∨ x.c<x.a)

/-- Equations (21) and (22) of Kay and Downes-Ward, in coordinates with c=k₄-1. -/
def successor (x : Index) : Index :=
  let a := x.a
  let b := x.b
  let c := x.c
  if c<a then
    if c<b then ⟨2*c,2*(a-c),b-c⟩ else ⟨b+c,2*(a-c),c-b⟩
  else if c<b then ⟨2*a,2*(c-a),b-c⟩
  else if c<a+b then ⟨2*a+b-c,2*(c-a),c-b⟩
  else if c<2*a+b then ⟨c-b,2*b,2*a+b-c⟩
  else ⟨2*a,2*b,c-2*a-b⟩

/-- The inverse is selected by the parity of the half-counts. -/
def predecessor (x : Index) : Index :=
  let v := x.b/2
  if x.a%2=0 then
    let u := x.a/2
    if u%2=1 then ⟨u+v,x.c+u,u⟩
    else if v%2=1 then ⟨u,x.c+u+v,u+v⟩ else ⟨u,v,x.c+2*u+v⟩
  else
    let p := (x.a-x.c)/2
    let s := (x.a+x.c)/2
    if p%2=0 then ⟨s+v,p,s⟩
    else if v%2=1 then ⟨s,p+v,s+v⟩ else ⟨s,v,x.a+v⟩

theorem forward {x : Index} (h : good x) : good (successor x) ∧ mass (successor x)=mass x := by
  rcases x with ⟨a,b,c⟩
  simp only [good] at h
  unfold successor
  dsimp only
  split_ifs <;> simp only [good,mass] <;> omega

theorem inverse {x : Index} (h : good x) :
    good (predecessor x) ∧ mass (predecessor x)=mass x ∧ successor (predecessor x)=x := by
  rcases x with ⟨a,b,c⟩
  simp only [good] at h
  unfold predecessor
  dsimp only
  split_ifs <;> simp only [good,mass,successor] <;> split_ifs <;> simp only [Index.mk.injEq] <;> omega

theorem previous_next {x : Index} (h : good x) : predecessor (successor x)=x := by
  rcases x with ⟨a,b,c⟩
  simp only [good] at h
  unfold successor
  dsimp only
  split_ifs <;> simp only [predecessor] <;> split_ifs <;> simp only [Index.mk.injEq] <;> omega

theorem iter_good {x : Index} (h : good x) (k : ℕ) :
    good (successor^[k] x) ∧ mass (successor^[k] x)=mass x := by
  induction k with
  | zero => exact ⟨h,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨g,s⟩ := forward ih.1
    exact ⟨g,s.trans ih.2⟩

/-- At each fixed width, the admissible states form a finite permutation. -/
theorem periodic {x : Index} (h : good x) : ∃ k : ℕ, 0<k ∧ successor^[k] x=x := by
  let S := {y : Index // good y ∧ mass y=mass x}
  let f (y : S) : S := ⟨successor y.val,(forward y.prop.1).1,(forward y.prop.1).2.trans y.prop.2⟩
  let bound (y : S) : Fin (mass x+1) × Fin (mass x+1) × Fin (mass x+1) :=
    have sz := y.prop.2
    have : 2*y.val.a+y.val.b+y.val.c=mass x := sz
    (⟨y.val.a,by omega⟩,⟨y.val.b,by omega⟩,⟨y.val.c,by omega⟩)
  have inj : Function.Injective bound := by
    intro i j e
    apply Subtype.ext
    apply Index.ext
    · exact congrArg (fun z => z.1.val) e
    · exact congrArg (fun z => z.2.1.val) e
    · exact congrArg (fun z => z.2.2.val) e
  let : Finite S := Finite.of_injective bound inj
  have one : Function.Injective f := by
    intro i j eq
    have eq' := congrArg (fun z : S => predecessor z.val) eq
    change predecessor (successor i.val) = predecessor (successor j.val) at eq'
    rwa [previous_next i.prop.1,previous_next j.prop.1,Subtype.val_inj] at eq'
  let start : S := ⟨x,h,rfl⟩
  have mem : start ∈ Function.periodicPts f := by
    rw [Function.injective_iff_periodicPts_eq_univ.mp one]
    trivial
  obtain ⟨k,pos,ret⟩ := mem
  have link : Function.Semiconj (fun y : S => y.val) f successor := fun _ => rfl
  exact ⟨k,pos,((link.iterate_right k) start).symm.trans (congrArg Subtype.val ret)⟩

end FiveIndex
