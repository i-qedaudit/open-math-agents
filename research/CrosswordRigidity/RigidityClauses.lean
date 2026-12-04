import RigidityRup
import RigidityDesign
import RigidityCorners

/-! Boolean clauses for legal reduced lines, the two corner boundaries, and the list of designs. -/
namespace RigidityClauses
open RigidityRup RigidityDesign
open WeakLines (Line)

abbrev Literal := ℕ × Bool
abbrev Clause := List Literal
def Satisfies (a : ℕ → Bool) (c : Clause) := ∃ l ∈ c, a l.1=l.2
def encode : Clause → Mask
  | [] => (0,0)
  | (i,b)::cs =>
    let (p,n) := encode cs
    if b then (2^i ||| p,n) else (p,2^i ||| n)

theorem encode_bits (c : Clause) (i : ℕ) :
    ((encode c).1.testBit i=true ↔ (i,true)∈c) ∧ ((encode c).2.testBit i=true ↔ (i,false)∈c) := by
  induction c with
  | nil => simp [encode]
  | cons l c ih =>
    obtain ⟨j,b⟩ := l
    generalize en : encode c = m at ih
    obtain ⟨p,n⟩ := m
    cases b <;> simp [encode,en,Nat.testBit_two_pow,ih.1,ih.2]
    all_goals tauto

theorem encode_iff (a : ℕ → Bool) (c : Clause) : Holds a (encode c) ↔ Satisfies a c := by
  constructor
  · rintro (⟨i,h,val⟩|⟨i,h,val⟩)
    · exact ⟨(i,true),(encode_bits c i).1.mp h,val⟩
    · exact ⟨(i,false),(encode_bits c i).2.mp h,val⟩
  · rintro ⟨⟨i,b⟩,mem,val⟩
    cases b with
    | false => exact Or.inr ⟨i,(encode_bits c i).2.mpr mem,val⟩
    | true => exact Or.inl ⟨i,(encode_bits c i).1.mpr mem,val⟩

def eval (a : ℕ → Bool) (c : Clause) := c.any (fun l => a l.1==l.2)
theorem eval_iff (a : ℕ → Bool) (c : Clause) : eval a c=true ↔ Satisfies a c := by
  simp [eval,Satisfies]

def renamed (f : ℕ → ℕ) (c : Clause) := c.map (fun l => (f l.1,l.2))
theorem rename_valid {a b : ℕ → Bool} {f : ℕ → ℕ} {c : Clause} (sat : Satisfies b c)
    (agree : ∀ l ∈ c, a (f l.1)=b l.1) : Satisfies a (renamed f c) := by
  obtain ⟨l,mem,val⟩ := sat
  exact ⟨(f l.1,l.2),List.mem_map.mpr ⟨l,mem,rfl⟩,(agree l mem).trans val⟩

def shortClauses : List Clause := [
  [(0,false),(1,true)],
  [(7,true),(8,false)],
  [(1,false),(2,true)],
  [(8,true),(9,false)],
  [(3,false),(4,false),(5,false),(6,false)],
  [(3,true),(4,false),(5,true)],
  [(3,true),(4,false),(6,true)],
  [(3,true),(5,false),(6,true)],
  [(4,true),(5,false),(6,true)],
  [(0,true),(3,true)],
  [(7,true),(4,true)],
  [(7,true),(5,true)],
  [(7,true),(6,true)],
  [(1,true),(3,true)],
  [(1,true),(4,true)],
  [(8,true),(5,true)],
  [(8,true),(6,true)],
  [(2,true),(3,true)],
  [(2,true),(4,true)],
  [(2,true),(5,true)],
  [(9,true),(6,true)]
]

def longClauses : List Clause := [
  [(0,false),(1,true)],
  [(11,true),(12,false)],
  [(1,false),(2,true)],
  [(12,true),(13,false)],
  [(3,false),(4,false),(5,false),(6,false)],
  [(3,true),(4,false),(5,true)],
  [(3,true),(4,false),(6,true)],
  [(3,true),(5,false),(6,true)],
  [(4,true),(5,false),(6,true)],
  [(7,false),(8,false),(9,false),(10,false)],
  [(7,true),(8,false),(9,true)],
  [(7,true),(8,false),(10,true)],
  [(7,true),(9,false),(10,true)],
  [(8,true),(9,false),(10,true)],
  [(4,true),(7,true)],
  [(5,true),(7,true)],
  [(5,true),(8,true)],
  [(6,true),(7,true)],
  [(6,true),(8,true)],
  [(6,true),(9,true)],
  [(0,true),(3,true)],
  [(11,true),(8,true)],
  [(11,true),(9,true)],
  [(11,true),(10,true)],
  [(1,true),(3,true)],
  [(1,true),(4,true)],
  [(12,true),(9,true)],
  [(12,true),(10,true)],
  [(2,true),(3,true)],
  [(2,true),(4,true)],
  [(2,true),(5,true)],
  [(13,true),(10,true)]
]

def lineClauses (n : ℕ) := if n=10 then shortClauses else longClauses

def coordinate (h w i j : ℕ) := if i<h/2 then i*w+j else (h-1-i)*w+(w-1-j)
def rows (h w : ℕ) := (List.range (h/2)).flatMap fun i => (lineClauses w).map (renamed (coordinate h w i))
def cols (h w : ℕ) := (List.range (w/2)).flatMap fun j => (lineClauses h).map (renamed (fun i => coordinate h w i j))

def borders (large : Bool) : List (ℕ × ℕ) :=
  let t := if large then 5 else 3
  [(0,t),(1,t),(2,t),(t,0),(t,1),(t,2)] ++ (if large then [(3,4),(4,3)] else [])
def boundaryClause (h w : ℕ) (flip large : Bool) : Clause :=
  let index := fun i j => coordinate h w i (RigidityCorners.column w flip j)
  (index 2 2,false)::(borders large).map (fun p => (index p.1 p.2,true))
def corners (h w : ℕ) := [boundaryClause h w false false,boundaryClause h w false true,
  boundaryClause h w true false,boundaryClause h w true true]

def blocker (h w k : ℕ) : Clause := (List.range (h/2)).flatMap (fun i => (List.range w).map
  (fun j => (i*w+j,!(grid h w k i j))))
def blockers (h w : ℕ) := (List.range 32).map (blocker h w)
def formula (h w : ℕ) := (rows h w ++ cols h w ++ corners h w ++ blockers h w).map encode

end RigidityClauses
