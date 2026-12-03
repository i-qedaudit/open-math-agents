import Mathlib

/-! A base-eight histogram update by overlapping the two sorted digit runs.
The affine evaluator certifies identities on an entire nonnegative quadrant. -/
namespace OctalHistogram

structure Form where
  b : ℤ
  x : ℤ
  y : ℤ
  deriving Inhabited, DecidableEq, Repr

namespace Form
def cn (n : ℤ) : Form := ⟨n,0,0⟩
def add (a b : Form) : Form := ⟨a.b+b.b,a.x+b.x,a.y+b.y⟩
def sub (a b : Form) : Form := ⟨a.b-b.b,a.x-b.x,a.y-b.y⟩
def val (a : Form) (r s : ℤ) := a.b+a.x*r+a.y*s
def sign (a : Form) : Option Bool :=
  if a.b ≥ 0 ∧ a.x ≥ 0 ∧ a.y ≥ 0 then some true else
  if a.b<0 ∧ a.x ≤ 0 ∧ a.y ≤ 0 then some false else none

@[simp] theorem val_cn (n r s : ℤ) : (cn n).val r s=n := by simp [cn,val]
@[simp] theorem val_add (a b : Form) (r s : ℤ) :
    (a.add b).val r s = a.val r s + b.val r s := by unfold add val; ring
@[simp] theorem val_sub (a b : Form) (r s : ℤ) :
    (a.sub b).val r s = a.val r s - b.val r s := by unfold sub val; ring

theorem sign_correct (a : Form) (r s : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) (b : Bool)
    (h : a.sign=some b) : decide (0 ≤ a.val r s)=b := by
  by_cases pos : a.b ≥ 0 ∧ a.x ≥ 0 ∧ a.y ≥ 0
  · simp [sign,pos] at h
    subst b
    have hx := mul_nonneg pos.2.1 hr
    have hy := mul_nonneg pos.2.2 hs
    have : 0 ≤ a.val r s := by unfold val; omega
    simp [this]
  · by_cases neg : a.b<0 ∧ a.x ≤ 0 ∧ a.y ≤ 0
    · simp [sign,pos,neg] at h
      subst b
      have hx := mul_nonpos_of_nonpos_of_nonneg neg.2.1 hr
      have hy := mul_nonpos_of_nonpos_of_nonneg neg.2.2 hs
      have : ¬0 ≤ a.val r s := by unfold val; omega
      simp [this]
    · simp [sign,pos,neg] at h
end Form

inductive Expr where
  | input (i : ℕ)
  | cn (n : ℤ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | test (a yes no : Expr)

def eval (h : List ℤ) : Expr → ℤ
  | .input i => h[i]?.getD 0
  | .cn n => n
  | .add a b => eval h a + eval h b
  | .sub a b => eval h a - eval h b
  | .test a yes no => if 0 ≤ eval h a then eval h yes else eval h no

def linear (h : List Form) : Expr → Option Form
  | .input i => some (h[i]?.getD (Form.cn 0))
  | .cn n => some (Form.cn n)
  | .add a b => do return (← linear h a).add (← linear h b)
  | .sub a b => do return (← linear h a).sub (← linear h b)
  | .test a yes no => do
    let f ← linear h a
    let b ← f.sign
    if b then linear h yes else linear h no

def atPoint (h : List Form) (r s : ℤ) := h.map (fun a => a.val r s)

theorem linear_correct (h : List Form) (e : Expr) (v : Form) (r s : ℤ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : linear h e=some v) : eval (atPoint h r s) e = v.val r s := by
  induction e generalizing v with
  | input i =>
    simp only [linear,Option.some.injEq] at hv
    subst v
    cases hl : h[i]? <;> simp [eval,atPoint,hl]
  | cn n =>
    simp only [linear,Option.some.injEq] at hv
    subst v
    simp [eval]
  | add a b ih jh =>
    cases ha : linear h a <;> cases hb : linear h b <;> simp [linear,ha,hb] at hv
    subst v
    simp [eval,ih _ ha,jh _ hb]
  | sub a b ih jh =>
    cases ha : linear h a <;> cases hb : linear h b <;> simp [linear,ha,hb] at hv
    subst v
    simp [eval,ih _ ha,jh _ hb]
  | test a yes no ih iy ino =>
    cases ha : linear h a with
    | none => simp [linear,ha] at hv
    | some g =>
      cases hb : g.sign with
      | none => simp [linear,ha,hb] at hv
      | some z =>
        have test := Form.sign_correct g r s hr hs z hb
        have he := ih _ ha
        cases z
        · simp only [decide_eq_false_iff_not] at test
          exact (by simpa [eval,he,test] using ino v (by simpa [linear,ha,hb] using hv))
        · simp only [decide_eq_true_eq] at test
          exact (by simpa [eval,he,test] using iy v (by simpa [linear,ha,hb] using hv))

namespace Expr
def mn (a b : Expr) : Expr := .test (.sub a b) b a
def mx (a b : Expr) : Expr := .test (.sub a b) a b
def sum (l : List Expr) := l.foldl Expr.add (.cn 0)
def prefixSum (i : ℕ) := sum ((List.range i).map input)
def mass (j : ℕ) := sum ((List.range (8-j)).map fun i =>
  let k := i+j
  let lower := mx (prefixSum i) (.sub (prefixSum 8) (prefixSum (k+1)))
  let upper := mn (prefixSum (i+1)) (.sub (prefixSum 8) (prefixSum k))
  mx (.cn 0) (.sub upper lower))
def firstPositive (f : ℕ → ℤ) : List ℕ → Expr
  | [] => .cn 0
  | d::ds => .test (.sub (mass d) (.cn 1)) (.cn (f d)) (firstPositive f ds)
def component (i : ℕ) : Expr :=
  let ds := [1,2,3,4,5,6,7]
  let k := min i (7-i)
  let positive := sum (ds.map mass)
  let center := (prefixSum 8).sub (positive.add positive)
  let base := if k=0 then mass 7 else (mass k).add (mass (7-k))
  let lo := firstPositive (fun b => (if i=b-1 then 1 else 0)-(if i=b then 1 else 0)) ds
  let hi := firstPositive (fun a => (if i=8-a then 1 else 0)-(if i=7-a then 1 else 0)) ds.reverse
  .test (.sub positive (.cn 1)) (sum [base,(if i=7 then center else .cn 0),lo,hi])
    (if i=0 then prefixSum 8 else .cn 0)
end Expr

def formula := (List.range 8).map Expr.component
def advance (h : List ℤ) := formula.map (eval h)
def check (h g : List Form) : Bool := decide (formula.mapM (linear h) = some g)

private theorem sound_list (l : List Expr) (h g : List Form) (r s : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ok : l.mapM (linear h) = some g) : l.map (eval (atPoint h r s)) = atPoint g r s := by
  induction l generalizing g with
  | nil =>
    simp at ok
    subst g
    rfl
  | cons e l ih =>
    cases hn : linear h e <;> cases ht : l.mapM (linear h) <;> simp [List.mapM_cons,hn,ht] at ok
    subst g
    simp [atPoint] at ih ⊢
    exact ⟨linear_correct h e _ r s hr hs hn,ih _ ht⟩

theorem checked_step (h g : List Form) (r s : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ok : check h g=true) : advance (atPoint h r s) = atPoint g r s :=
  sound_list formula h g r s hr hs (of_decide_eq_true ok)

end OctalHistogram
