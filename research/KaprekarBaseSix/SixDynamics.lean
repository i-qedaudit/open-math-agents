import SixCertificate

/-! Executable six-digit histograms for the Kaprekar map in base six.
After one subtraction, two differences of digit counts have seven possible values.
The four remaining coordinates are the counts of 0, 1, 2 and 5. -/
namespace SixDynamics
open SixCertificate

abbrev Delta := ℤ × ℤ
abbrev State := Delta × Point
structure Frame where
  q : Row
  x : Row
  y : Row
  z : Row

def vars : Frame := ⟨⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,0,0,1,0⟩,⟨0,0,0,0,1⟩⟩
def initialRows : List Row := [Row.cn 1,vars.q,vars.x,vars.y,vars.z]
def offsets : List Delta := [(0,0),(2,-1),(1,2),(-1,3),(1,-3),(-2,1),(-1,-2)]

def Frame.atPoint (f : Frame) (p : Point) : Point :=
  ⟨f.q.eval p,f.x.eval p,f.y.eval p,f.z.eval p⟩

def substitute (a : Row) (f : Frame) : Row :=
  (Row.cn a.c).plus (((Row.mul a.q f.q).plus (Row.mul a.x f.x)).plus
    ((Row.mul a.y f.y).plus (Row.mul a.z f.z)))

def compose (a f : Frame) : Frame :=
  ⟨substitute a.q f,substitute a.x f,substitute a.y f,substitute a.z f⟩

@[simp] theorem eval_substitute (a : Row) (f : Frame) (p : Point) :
    (substitute a f).eval p=a.eval (f.atPoint p) := by
  simp only [substitute,Row.eval_plus,Row.eval_cn,Row.eval_mul]
  simp only [Frame.atPoint,Row.eval]
  ring
@[simp] theorem compose_atPoint (a f : Frame) (p : Point) :
    (compose a f).atPoint p=a.atPoint (f.atPoint p) := by
  unfold Frame.atPoint compose
  simp only [eval_substitute]
  rfl
@[simp] theorem vars_atPoint (p : Point) : vars.atPoint p=p := by cases p; simp [vars,Frame.atPoint,Row.eval]
@[simp] theorem holds_substitute (p : Point) (fs : List Row) (f : Frame) :
    Holds p (fs.map (fun a => substitute a f)) ↔ Holds (f.atPoint p) fs := by
  simp [Holds]

@[simp] theorem vars_q (p : Point) : vars.q.eval p=p.q := by simp [vars,Row.eval]
@[simp] theorem vars_x (p : Point) : vars.x.eval p=p.x := by simp [vars,Row.eval]
@[simp] theorem vars_y (p : Point) : vars.y.eval p=p.y := by simp [vars,Row.eval]
@[simp] theorem vars_z (p : Point) : vars.z.eval p=p.z := by simp [vars,Row.eval]

def hist (d : Delta) (f : Frame) : List Row :=
  [f.q,f.x,f.y,f.y.shift d.2,f.x.shift d.1,f.z]
def total (l : List Row) : Row := l.foldl Row.plus (Row.cn 0)
def eqs (r : Row) : List Row := [r,Row.mul (-1) r]

/-- Each triple is an isolated cycle member, stored as its offsets and four free counts. -/
def special : List State := [
  ((0,0),⟨1,0,0,1⟩),
  ((0,0),⟨0,1,0,0⟩),
  ((0,0),⟨0,0,1,0⟩),
  ((0,0),⟨0,1,0,2⟩),
  ((2,-1),⟨1,0,1,0⟩),
  ((0,0),⟨0,1,1,0⟩),
  ((1,2),⟨1,0,0,0⟩),
  ((0,0),⟨0,0,1,2⟩),
  ((-1,3),⟨0,1,0,0⟩),
  ((-1,3),⟨0,1,0,1⟩),
  ((0,0),⟨0,0,1,3⟩),
  ((2,-1),⟨1,0,1,2⟩),
  ((-1,-2),⟨0,1,2,3⟩),
  ((1,-3),⟨0,0,4,0⟩),
  ((1,2),⟨1,2,0,0⟩),
  ((1,-3),⟨0,0,4,2⟩),
  ((1,2),⟨1,0,2,0⟩),
  ((2,-1),⟨1,1,1,2⟩),
  ((-2,1),⟨0,3,0,3⟩),
  ((2,-1),⟨1,2,1,0⟩),
  ((0,0),⟨0,1,3,0⟩)]

def families (d : Delta) : List (List Row) := Id.run do
  let ⟨q,x,y,z⟩ := vars
  let mut gs : List (List Row) := []
  if d=(0,0) then
    gs := gs ++ [[q.shift (-1),z.sub q,((x.sub z).plus q).shift (-1),((y.sub z).plus q).shift (-1)],
                 eqs q ++ eqs (y.sub z) ++ [z.shift (-1),y.sub x]]
  if d=(2,-1) then
    gs := gs ++ [eqs (q.shift (-1)) ++ eqs z ++ [y.shift (-2)],
                 eqs (q.shift (-1)) ++ eqs (z.shift (-1)) ++ eqs (y.shift (-1)) ++ [x.shift (-1)]]
  if d=(-2,1) then
    gs := gs ++ [eqs q ++ eqs (z.shift (-2)) ++ eqs (x.shift (-2)) ++ [y.shift (-1)]]
  for (mode,p) in special do
    if d=mode then
      gs := gs ++ [eqs (q.shift (-p.q)) ++ eqs (x.shift (-p.x)) ++
                   eqs (y.shift (-p.y)) ++ eqs (z.shift (-p.z))]
  return gs

def Listed (s : State) : Prop := ∃ gs ∈ families s.1, Holds s.2 gs

/-- For each possible comparison, the two subtrees consume opposite ends of
the sorted digit runs. The leaves record the corrected image histogram. -/
inductive StepTree where
  | none
  | result (d : Delta) (out : Frame)
  | test (f : Row) (yes no : Unit → StepTree)

def resolve (p : Point) : StepTree → Option State
  | .none => none
  | .result d f => some (d,f.atPoint p)
  | .test g ky kn => if 0≤g.eval p then resolve p (ky ()) else resolve p (kn ())

def applyTree (f : Frame) (k : Delta → Frame → Query) : StepTree → Query
  | .none => .stop
  | .result d out => k d (compose out f)
  | .test g ky kn => .test (substitute g f)
      (fun _ => applyTree f k (ky ())) (fun _ => applyTree f k (kn ()))

theorem possible_tree (t : StepTree) (f : Frame) (k : Delta → Frame → Query)
    (p : Point) (A : State → Prop)
    (hk : ∀ d g, Possible p (k d g) ↔ A (d,g.atPoint p)) :
    Possible p (applyTree f k t) ↔ ∃ s, resolve (f.atPoint p) t=some s ∧ A s := by
  induction t with
  | none => simp [applyTree,resolve,Possible]
  | result d out => simp [applyTree,resolve,hk]
  | test g ky kn iy ino =>
    by_cases h : 0 ≤ g.eval (f.atPoint p)
    · simpa [applyTree,resolve,Possible,h] using iy ()
    · simpa [applyTree,resolve,Possible,h] using ino ()

def corrections (b a i : ℕ) : ℤ :=
  (if i=b then -1 else 0) + (if i=b-1 then 1 else 0) +
  (if i=5-a then -1 else 0) + (if i=6-a then 1 else 0)

def imageFor (m : List Row) (width : Row) (b a : ℕ) : StepTree :=
  let s0 := m[4]!
  let s1 := m[0]!.plus m[3]!
  let s2 := m[1]!.plus m[2]!
  let c := corrections b a
  .result (c 4-c 1,c 3-c 2)
    ⟨s0.shift (c 0),s1.shift (c 1),s2.shift (c 2),
      (s0.plus (width.sub (Row.mul 2 (total m)))).shift (c 5)⟩

def findHigh (m : List Row) (width : Row) (lo : ℕ) : List ℕ → StepTree
  | [] => imageFor m width (lo+1) (lo+1)
  | j::js => if j≤lo then imageFor m width (lo+1) (lo+1) else
      .test (m[j]!.shift (-1)) (fun _ => imageFor m width (lo+1) (j+1))
        (fun _ => findHigh m width lo js)

def findLow (m : List Row) (width : Row) : List ℕ → StepTree
  | [] => .none
  | j::js => .test (m[j]!.shift (-1)) (fun _ => findHigh m width j [4,3,2,1,0])
      (fun _ => findLow m width js)

def pairRuns (h : List Row) (width : Row) : ℕ → ℕ → ℕ → Row → Row → List Row → StepTree
  | 0, _, _, _, _, m => findLow m width [0,1,2,3,4]
  | fuel+1, i, j, left, right, m =>
    let diff := right.sub left
    let pos := j-i-1
    .test diff
      (fun _ => pairRuns h width fuel (i+1) j h[i+1]! diff
        (m.set pos (m[pos]!.plus left)))
      (fun _ => pairRuns h width fuel i (j-1) (Row.mul (-1) diff) h[j-1]!
        (m.set pos (m[pos]!.plus right)))

def digitStep (d : Delta) : StepTree :=
  let h := hist d vars
  pairRuns h (total h) 5 0 5 h[0]! h[5]! (List.replicate 5 (Row.cn 0))

def next (s : State) : Option State := resolve s.2 (digitStep s.1)

def avoidAll (f : Frame) (k : Unit → Query) : List (List Row) → Query
  | [] => k ()
  | gs::remaining => .avoid (gs.map (fun a => substitute a f)) (fun _ => avoidAll f k remaining)

theorem possible_avoidAll (p : Point) (f : Frame) (gs : List (List Row)) (k : Unit → Query) :
    Possible p (avoidAll f k gs) ↔ (¬∃ g ∈ gs, Holds (f.atPoint p) g) ∧ Possible p (k ()) := by
  induction gs with
  | nil => simp [avoidAll]
  | cons g gs ih => simp [avoidAll,Possible,ih]; tauto

def restrictions (high : Bool) (f : Frame) : List Row :=
  [f.z.sub vars.z] ++ (if high then eqs (f.q.sub vars.q) else [])

def walk (high : Bool) : ℕ → Delta → Frame → Query
  | 0, d, f => avoidAll f (fun _ => .hit) (families d)
  | n+1, d, f => avoidAll f (fun _ => applyTree f
      (fun t h => .must (restrictions high h) (fun _ => walk high n t h)) (digitStep d))
      (families d)

def admissible (high : Bool) (p : Point) (s : State) : Prop :=
  p.z ≤ s.2.z ∧ (high=true → s.2.q=p.q)

theorem holds_restrictions (high : Bool) (p : Point) (d : Delta) (f : Frame) :
    Holds p (restrictions high f) ↔ admissible high p (d,f.atPoint p) := by
  cases high <;> simp [restrictions,eqs,Holds,admissible,Frame.atPoint]; omega

def BadPath (high : Bool) (p : Point) : ℕ → State → Prop
  | 0, s => ¬ Listed s
  | n+1, s => ¬ Listed s ∧ ∃ t, next s=some t ∧ admissible high p t ∧ BadPath high p n t

theorem possible_walk (p : Point) (high : Bool) (n : ℕ) (d : Delta) (f : Frame) :
    Possible p (walk high n d f) ↔ BadPath high p n (d,f.atPoint p) := by
  induction n generalizing d f with
  | zero => simp [walk,possible_avoidAll,Possible,BadPath,Listed]
  | succ n ih =>
    simp only [walk,possible_avoidAll,BadPath,Listed,next]
    apply and_congr_right'
    apply possible_tree
    intro t h
    simp only [Possible,holds_restrictions high p t h,ih]

def bound (high : Bool) : Row := if high then vars.q.shift (-2) else (Row.mul (-1) vars.q).shift 1
def task (d : Delta) (high : Bool) : Query :=
  .must (bound high::hist d vars) (fun _ => walk high 13 d vars)

theorem verified_task (d : Delta) (high : Bool) (cert : Cert)
    (valid : check cert initialRows (task d high)=true) (p : Point)
    (coordinate : Holds p initialRows) (input : Holds p (bound high::hist d vars)) :
    ¬ BadPath high p 13 (d,p) := by
  intro path
  have h := check_sound cert initialRows (task d high) valid p coordinate
  apply h
  refine ⟨input,(possible_walk p high 13 d vars).mpr ?_⟩
  simpa using path

end SixDynamics
