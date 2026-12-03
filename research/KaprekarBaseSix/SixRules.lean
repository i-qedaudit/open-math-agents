import SixDynamics

namespace SixDynamics
open SixCertificate

def constFrame (p : Point) : Frame := ⟨Row.cn p.q,Row.cn p.x,Row.cn p.y,Row.cn p.z⟩
@[simp] theorem constFrame_at (p t : Point) : (constFrame p).atPoint t=p := by cases p; simp [constFrame,Frame.atPoint]

/-- The next member after each of the isolated histograms in `special`. -/
def successors : List State := [
  ((0,0),⟨0,1,0,0⟩),
  ((0,0),⟨0,0,1,0⟩),
  ((0,0),⟨1,0,0,1⟩),
  ((2,-1),⟨1,0,1,0⟩),
  ((0,0),⟨0,1,1,0⟩),
  ((1,2),⟨1,0,0,0⟩),
  ((0,0),⟨0,0,1,2⟩),
  ((-1,3),⟨0,1,0,0⟩),
  ((0,0),⟨0,1,0,2⟩),
  ((0,0),⟨0,0,1,3⟩),
  ((-1,3),⟨0,1,0,1⟩),
  ((-1,-2),⟨0,1,2,3⟩),
  ((1,-3),⟨0,0,4,0⟩),
  ((2,-1),⟨1,0,1,2⟩),
  ((1,-3),⟨0,0,4,2⟩),
  ((1,2),⟨1,0,2,0⟩),
  ((2,-1),⟨1,1,1,2⟩),
  ((-2,1),⟨0,3,0,3⟩),
  ((2,-1),⟨1,2,1,0⟩),
  ((0,0),⟨0,1,3,0⟩),
  ((1,2),⟨1,2,0,0⟩)]

def targets (d : Delta) : List (Delta × Frame) := Id.run do
  let ⟨q,x,y,z⟩ := vars
  let mut out : List (Delta × Frame) := []
  if d=(0,0) then out := out ++ [(d,⟨q,y,x,z⟩),(d,vars)]
  if d=(2,-1) then
    out := out ++ [(d,⟨Row.cn 1,y.shift (-2),x.shift 2,Row.cn 0⟩),
                   ((-2,1),⟨Row.cn 0,Row.cn 2,x,Row.cn 2⟩)]
  if d=(-2,1) then out := out ++ [((2,-1),⟨Row.cn 1,y,Row.cn 1,Row.cn 1⟩)]
  for (a,b) in special.zip successors do
    if d=a.1 then out := out ++ [(b.1,constFrame b.2)]
  return out

def equalFrames (a b : Frame) : List Row :=
  eqs (a.q.sub b.q) ++ eqs (a.x.sub b.x) ++ eqs (a.y.sub b.y) ++ eqs (a.z.sub b.z)

theorem holds_equalFrames (a b : Frame) (p : Point) :
    Holds p (equalFrames a b) ↔ a.atPoint p=b.atPoint p := by
  have extP : ∀ u v : Point, u=v ↔ u.q=v.q ∧ u.x=v.x ∧ u.y=v.y ∧ u.z=v.z := by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
    simp
  rw [extP]
  simp [equalFrames,eqs,Holds,Frame.atPoint]
  omega

def mismatch (d : Delta) (target : Frame) : StepTree → Query
  | .none => .hit
  | .result e f => if d=e then .avoid (equalFrames f target) (fun _ => .hit) else .hit
  | .test row y n => .test row (fun _ => mismatch d target (y ())) (fun _ => mismatch d target (n ()))

theorem possible_mismatch (p : Point) (d : Delta) (target : Frame) (t : StepTree) :
    Possible p (mismatch d target t) ↔ resolve p t ≠ some (d,target.atPoint p) := by
  induction t with
  | none => simp [mismatch,resolve,Possible]
  | result e f =>
    by_cases h : d=e
    · subst e; simp [mismatch,resolve,Possible,holds_equalFrames]
    · simp [mismatch,resolve,Possible,h,Ne.symm h]
  | test r y n hy hn =>
    by_cases h : 0≤r.eval p
    · simpa [mismatch,resolve,Possible,h] using hy ()
    · simpa [mismatch,resolve,Possible,h] using hn ()

def zeroTask (d : Delta) : Query := .must (hist d vars) (fun _ => applyTree vars
  (fun _ f => .must [f.q.shift (-2),(f.q.sub vars.q).shift (-1)] (fun _ => .hit))
  (digitStep d))

theorem zeroTask_sound (d : Delta) (cert : Cert) (ok : check cert initialRows (zeroTask d)=true)
    (p : Point) (pos : Holds p initialRows) (digits : Holds p (hist d vars))
    (t : State) (nx : next (d,p)=some t) : t.2.q ≤ max 1 p.q := by
  by_contra! more
  have h := check_sound cert initialRows (zeroTask d) ok p pos
  apply h
  refine ⟨digits,?_⟩
  have eqv := possible_tree (digitStep d) vars
    (fun _ f => Query.must [f.q.shift (-2),(f.q.sub vars.q).shift (-1)] (fun _ => .hit)) p
    (fun s => s.2.q≥2 ∧ s.2.q>p.q) (by
      intro t f
      simp [Possible,Holds,Frame.atPoint]
      omega)
  apply eqv.mpr
  have h1 : (1:ℤ)<t.2.q := lt_of_le_of_lt (le_max_left 1 p.q) more
  have hq : p.q<t.2.q := lt_of_le_of_lt (le_max_right 1 p.q) more
  refine ⟨t,?_,?_,hq⟩
  · simpa [next] using nx
  · omega

def ruleTask (d : Delta) (gs : List Row) (t : Delta × Frame) : Query :=
  .must gs (fun _ => mismatch t.1 t.2 (digitStep d))

def closureTask (gs : List Row) (t : Delta × Frame) : Query :=
  .must gs (fun _ => avoidAll t.2 (fun _ => .hit) (families t.1))

theorem ruleTask_sound (d : Delta) (gs : List Row) (t : Delta × Frame)
    (r c : Cert) (rok : check r initialRows (ruleTask d gs t)=true)
    (cok : check c initialRows (closureTask gs t)=true)
    (p : Point) (pos : Holds p initialRows) (hyp : Holds p gs) :
    next (d,p)=some (t.1,t.2.atPoint p) ∧ Listed (t.1,t.2.atPoint p) := by
  constructor
  · by_contra contra
    exact check_sound r initialRows _ rok p pos ⟨hyp,(possible_mismatch p t.1 t.2 _).mpr contra⟩
  · by_contra contra
    exact check_sound c initialRows _ cok p pos ⟨hyp,(possible_avoidAll p t.2 _ _).mpr ⟨contra, trivial⟩⟩

end SixDynamics
