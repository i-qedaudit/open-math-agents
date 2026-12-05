import WalkCode

/-! Nonnegative paths coded by the excursions between unmatched rises.
The first argument of walk is the starting height. -/

namespace Meanders
open WalkCode

structure M where
  top : Exc
  below : List Exc
  deriving DecidableEq

def base : M := ⟨.nil,[]⟩
def blocks (v : M) := v.top :: v.below
def lowerWord : List Exc → Word
  | [] => []
  | t::ts => true :: (treeWord true t ++ lowerWord ts)
def emit (v : M) := treeWord true v.top ++ lowerWord v.below

def put : Bool → M → Option M
  | true, ⟨t,ts⟩ => some ⟨.nil,t::ts⟩
  | false, ⟨_,[]⟩ => none
  | false, ⟨t,z::zs⟩ => some ⟨.snoc z t,zs⟩

def parse : Word → Option M
  | [] => some base
  | c::w => (parse w).bind (put c)

theorem put_emit {v u : M} {c : Bool} (h : put c v = some u) : emit u = c::emit v := by
  rcases v with ⟨t,ts⟩
  cases c <;> cases ts <;> simp only [put,Option.some.injEq,reduceCtorEq] at h
  all_goals subst u; simp [emit,treeWord,lowerWord,List.append_assoc]

theorem emit_parse {w : Word} {v : M} (h : parse w = some v) : emit v = w := by
  induction w generalizing v with
  | nil => simp [parse] at h; subst v; rfl
  | cons c w ih =>
    cases he : parse w with
    | none => simp [parse,he] at h
    | some u =>
      simp [parse,he] at h
      rw [put_emit h,ih he]

theorem predecessor (v : M) (h : v ≠ base) : ∃ u c, put c u = some v := by
  rcases v with ⟨t,ts⟩
  cases t with
  | nil =>
    cases ts with
    | nil => exact (h rfl).elim
    | cons z zs => exact ⟨⟨z,zs⟩,true,rfl⟩
  | snoc z t => exact ⟨⟨t,z::ts⟩,false,rfl⟩

theorem parse_emit (v : M) : parse (emit v) = some v := by
  induction hlen : (emit v).length using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases h : v=base
    · subst v; rfl
    · obtain ⟨u,c,hu⟩ := predecessor v h
      rw [put_emit hu,List.length_cons] at hlen
      rw [put_emit hu,parse,ih _ (by omega) u rfl,Option.bind_some,hu]

def move : Bool → ℕ → Option ℕ
  | true,i => some (i+1)
  | false,0 => none
  | false,i+1 => some i

def walk (i : ℕ) : Word → Option ℕ
  | [] => some i
  | c::w => (walk i w).bind (move c)

theorem walk_append (i : ℕ) (u v : Word) :
    walk i (u++v) = (walk i v).bind (fun k => walk k u) := by
  induction u with
  | nil => simp [walk]
  | cons c u ih => simp [walk,ih,Option.bind_assoc]

theorem put_height (c : Bool) (v : M) :
    (put c v).map (fun u => u.below.length) = move c v.below.length := by
  rcases v with ⟨t,ts⟩
  cases c <;> cases ts <;> rfl

theorem parse_height (w : Word) : (parse w).map (fun u => u.below.length) = walk 0 w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [parse,walk,← ih]
    cases he : parse w with
    | none => rfl
    | some u => exact put_height c u

theorem walk_emit (v : M) : walk 0 (emit v) = some v.below.length := by
  rw [← parse_height,parse_emit]; rfl

theorem walk_high (w : Word) (r : ℕ) :
    walk (r+w.count false) w = some (r+w.count true) := by
  induction w generalizing r with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | true => simp [walk,ih,move,Nat.add_assoc]
    | false =>
      have eq : r+(false::w).count false = (r+1)+w.count false := by simp; omega
      rw [eq,walk,ih]
      simp [move,Nat.add_right_comm]

def flip (w : Word) := (w.map Bool.not).reverse

theorem flip_flip (w : Word) : flip (flip w) = w := by
  simp [flip,List.map_reverse,List.map_map,Function.comp_def]

theorem move_reverse {c : Bool} {i j : ℕ} (h : move c i = some j) : move (!c) j = some i := by
  cases c <;> cases i <;> simp [move] at h <;> subst j <;> rfl

theorem walk_reverse {w : Word} {i j : ℕ} (h : walk i w = some j) : walk j (flip w) = some i := by
  induction w generalizing i j with
  | nil => simp [walk] at h; subst j; rfl
  | cons c w ih =>
    cases he : walk i w with
    | none => simp [walk,he] at h
    | some k =>
      simp [walk,he] at h
      rw [show flip (c::w) = flip w ++ [!c] by simp [flip],walk_append]
      simpa [walk,move_reverse h] using ih he

theorem walk_net {i j : ℕ} {w : Word} (h : walk i w = some j) : (j : ℤ) = i+net w := by
  induction w generalizing j with
  | nil => simp [walk] at h; subst j; simp [net_nil]
  | cons c w ih =>
    cases he : walk i w with
    | none => simp [walk,he] at h
    | some k =>
      have hh := ih he
      simp [walk,he] at h
      rw [net_cons]
      cases c <;> cases k <;> simp [move] at h <;> subst j <;> simp [val] at * <;> omega

theorem lower_length (ts : List Exc) : (lowerWord ts).length = total ts+ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [lowerWord,tree_length,ih,total_cons]; omega

theorem emit_length (v : M) : (emit v).length = total (blocks v)+v.below.length := by
  simp [emit,tree_length,lower_length,blocks,total_cons,Nat.add_assoc]

end Meanders
