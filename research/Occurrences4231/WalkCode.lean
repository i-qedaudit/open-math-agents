import Mathlib

/-! A reversible decomposition of any up/down walk at its last visit to
zero. Lists of letters are read from right to left so that the last step
is exposed by pattern matching. True denotes an up step. -/

namespace WalkCode

inductive Exc where
  | nil
  | snoc (previous inside : Exc)
  deriving Inhabited, DecidableEq

abbrev Bridge := List (Bool × Exc)
abbrev Word := List Bool

def treeWord (side : Bool) : Exc → Word
  | .nil => []
  | .snoc previous inside => (!side) :: (treeWord side inside ++ side :: treeWord side previous)

def stackWord (side : Bool) : List Exc → Word
  | [] => []
  | t :: ts => treeWord side t ++ side :: stackWord side ts

def bridgeWord : Bridge → Word
  | [] => []
  | (side,t) :: rest => (!side) :: (treeWord side t ++ side :: bridgeWord rest)

inductive Frame where
  | ground
  | away (side : Bool) (top : Exc) (below : List Exc)
  deriving DecidableEq

structure State where
  bridge : Bridge
  frame : Frame
  deriving DecidableEq

def initial : State := ⟨[],.ground⟩

def emit : State → Word
  | ⟨b,.ground⟩ => bridgeWord b
  | ⟨b,.away s t ts⟩ => stackWord s (t::ts) ++ bridgeWord b

def advance : State → Bool → State
  | ⟨b,.ground⟩, c => ⟨b,.away c .nil []⟩
  | ⟨b,.away s t ts⟩, c =>
    if c=s then ⟨b,.away s .nil (t::ts)⟩ else
    match ts with
    | [] => ⟨(s,t)::b,.ground⟩
    | z::zs => ⟨b,.away s (.snoc z t) zs⟩

def read : Word → State
  | [] => initial
  | c::w => advance (read w) c

theorem emit_advance (v : State) (c : Bool) : emit (advance v c) = c::emit v := by
  rcases v with ⟨b,f⟩
  cases f with
  | ground => simp [advance,emit,stackWord,treeWord]
  | away s t ts =>
    cases s <;> cases c <;> cases ts <;>
      simp [advance,emit,treeWord,bridgeWord,stackWord,List.append_assoc]

theorem emit_read (w : Word) : emit (read w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [read,emit_advance,ih]

theorem predecessor (v : State) (h : v ≠ initial) : ∃ u c, advance u c = v := by
  rcases v with ⟨b,f⟩
  cases f with
  | ground =>
    cases b with
    | nil => exact (h rfl).elim
    | cons k b =>
      rcases k with ⟨s,t⟩
      exact ⟨⟨b,.away s t []⟩,!s,by cases s <;> rfl⟩
  | away s t ts =>
    cases t with
    | nil =>
      cases ts with
      | nil => exact ⟨⟨b,.ground⟩,s,rfl⟩
      | cons z zs => exact ⟨⟨b,.away s z zs⟩,s,by simp [advance]⟩
    | snoc z t => exact ⟨⟨b,.away s t (z::ts)⟩,!s,by cases s <;> rfl⟩

theorem read_emit (v : State) : read (emit v) = v := by
  induction hlen : (emit v).length using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases h : v=initial
    · subst v; rfl
    · obtain ⟨u,c,rfl⟩ := predecessor v h
      rw [emit_advance,List.length_cons] at hlen
      rw [emit_advance,read,ih _ (by omega) u rfl]

def stateEquiv : State ≃ Word := ⟨emit,read,read_emit,emit_read⟩

def mass : Exc → ℕ
  | .nil => 0
  | .snoc y x => mass y+mass x+2

def total (ts : List Exc) := (ts.map mass).sum

theorem total_cons (x : Exc) (xs : List Exc) : total (x::xs) = mass x+total xs := rfl
theorem total_append (xs ys : List Exc) : total (xs++ys) = total xs+total ys := by
  simp [total,List.sum_append]

theorem tree_length (s : Bool) (x : Exc) : (treeWord s x).length = mass x := by
  induction x with
  | nil => rfl
  | snoc y x ihy ihx => simp [treeWord,mass,ihy,ihx]; omega

theorem stack_length (s : Bool) (ts : List Exc) :
    (stackWord s ts).length = total ts+ts.length := by
  induction ts with
  | nil => rfl
  | cons x xs ih => simp [stackWord,tree_length,total_cons,ih]; omega

theorem bridge_length (b : Bridge) :
    (bridgeWord b).length = total (b.map Prod.snd)+2*b.length := by
  induction b with
  | nil => rfl
  | cons k b ih =>
    rcases k with ⟨s,t⟩
    simp [bridgeWord,tree_length,total_cons,ih]; omega

def net (w : Word) : ℤ := (w.count true : ℤ) - w.count false
def val (b : Bool) : ℤ := if b then 1 else -1

theorem net_nil : net [] = 0 := rfl
theorem net_cons (b : Bool) (w : Word) : net (b::w) = val b + net w := by
  cases b <;> simp [net,val] <;> omega

theorem net_append (w z : Word) : net (w++z) = net w+net z := by
  simp [net,List.count_append]; ring

theorem tree_net (s : Bool) (x : Exc) : net (treeWord s x) = 0 := by
  induction x with
  | nil => rfl
  | snoc y x ihy ihx =>
    simp only [treeWord,net_cons,net_append,ihy,ihx]; cases s <;> decide

theorem bridge_net (b : Bridge) : net (bridgeWord b) = 0 := by
  induction b with
  | nil => rfl
  | cons k b ih =>
    rcases k with ⟨s,t⟩
    simp only [bridgeWord,net_cons,net_append,tree_net,ih]; cases s <;> decide

theorem stack_net (s : Bool) (ts : List Exc) : net (stackWord s ts) = val s*ts.length := by
  induction ts with
  | nil => simp [stackWord,net_nil]
  | cons t ts ih => simp only [stackWord,net_append,net_cons,tree_net,ih,List.length_cons]
                    push_cast; ring

theorem emit_net (v : State) : net (emit v) =
    match v.frame with
    | .ground => 0
    | .away s _ xs => val s*(xs.length+1) := by
  rcases v with ⟨b,f⟩
  cases f <;> simp [emit,bridge_net,net_append,stack_net]

theorem count_letters (w : Word) : w.count true+w.count false=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

end WalkCode
