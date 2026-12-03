import Mathlib

/-! A checker for finite integer-affine branch proofs. A rejected branch supplies a
nonnegative linear combination of its hypotheses with negative constant value. -/
namespace SixCertificate

structure Point where
  q : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr

structure Row where
  c : ℤ
  q : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr, Inhabited

namespace Row
def cn (c : ℤ) : Row := ⟨c,0,0,0,0⟩
def plus (a b : Row) : Row := ⟨a.c+b.c,a.q+b.q,a.x+b.x,a.y+b.y,a.z+b.z⟩
def sub (a b : Row) : Row := ⟨a.c-b.c,a.q-b.q,a.x-b.x,a.y-b.y,a.z-b.z⟩
def mul (k : ℤ) (a : Row) : Row := ⟨k*a.c,k*a.q,k*a.x,k*a.y,k*a.z⟩
def shift (a : Row) (n : ℤ) : Row := ⟨a.c+n,a.q,a.x,a.y,a.z⟩
def flip (a : Row) : Row := (a.mul (-1)).shift (-1)
def eval (a : Row) (p : Point) : ℤ := a.c + a.q*p.q + a.x*p.x + a.y*p.y + a.z*p.z

@[simp] theorem eval_cn (n : ℤ) (p : Point) : (cn n).eval p = n := by simp [eval,cn]
@[simp] theorem eval_plus (a b : Row) (p : Point) : (a.plus b).eval p=a.eval p+b.eval p := by
  simp only [eval,plus]; ring
@[simp] theorem eval_sub (a b : Row) (p : Point) : (a.sub b).eval p=a.eval p-b.eval p := by
  simp only [eval,sub]; ring
@[simp] theorem eval_mul (k : ℤ) (a : Row) (p : Point) : (mul k a).eval p=k*a.eval p := by
  simp only [eval,mul]; ring
@[simp] theorem eval_shift (a : Row) (n : ℤ) (p : Point) : (a.shift n).eval p=a.eval p+n := by
  simp only [eval,shift]; ring
@[simp] theorem eval_flip (a : Row) (p : Point) : a.flip.eval p= -a.eval p-1 := by
  simp [flip]; ring
end Row

def Holds (p : Point) (fs : List Row) : Prop := ∀ f ∈ fs, 0 ≤ f.eval p

theorem holds_cons {p : Point} {f : Row} {fs : List Row} :
    Holds p (f::fs) ↔ 0 ≤ f.eval p ∧ Holds p fs := by simp [Holds]

theorem holds_append {p : Point} {fs gs : List Row} :
    Holds p (fs++gs) ↔ Holds p fs ∧ Holds p gs := by simp [Holds,or_imp,forall_and]

inductive Query where
  | stop
  | hit
  | test (f : Row) (yes no : Unit → Query)
  | must (fs : List Row) (tail : Unit → Query)
  | avoid (fs : List Row) (tail : Unit → Query)

def Possible (p : Point) : Query → Prop
  | .stop => False
  | .hit => True
  | .test f yes no => if 0 ≤ f.eval p then Possible p (yes ()) else Possible p (no ())
  | .must fs tail => Holds p fs ∧ Possible p (tail ())
  | .avoid fs tail => ¬Holds p fs ∧ Possible p (tail ())

def expand : List Row → (Unit → Query) → Query
  | [], _ => .stop
  | f::fs, k => .test f (fun _ => expand fs k) k

theorem possible_expand (p : Point) (gs : List Row) (k : Unit → Query) :
    Possible p (expand gs k) ↔ ¬ Holds p gs ∧ Possible p (k ()) := by
  induction gs with
  | nil => simp [expand,Possible,Holds]
  | cons f fs ih =>
    by_cases hf : 0 ≤ f.eval p
    · simp [expand,Possible,hf,holds_cons,ih]
    · simp [expand,Possible,hf,holds_cons]

def combination (fs : List Row) : List (ℕ × ℕ) → Row
  | [] => Row.cn 0
  | (i,n)::ws => ((fs[i]?.getD (Row.cn 0)).mul n).plus (combination fs ws)

theorem combination_nonnegative (p : Point) (fs : List Row) (w : List (ℕ × ℕ))
    (h : Holds p fs) : 0 ≤ (combination fs w).eval p := by
  induction w with
  | nil => simp [combination]
  | cons v w ih =>
    rcases v with ⟨i,n⟩
    have hx : 0 ≤ (fs[i]?.getD (Row.cn 0)).eval p := by
      cases e : fs[i]? with
      | none => simp
      | some a => exact h a (List.mem_of_getElem? e)
    simp only [combination,Row.eval_plus,Row.eval_mul]
    exact add_nonneg (mul_nonneg (by positivity) hx) ih

def negativeConstant (f : Row) : Bool :=
  decide (f.c < 0 ∧ f.q=0 ∧ f.x=0 ∧ f.y=0 ∧ f.z=0)

theorem negativeConstant_eval {f : Row} (hf : negativeConstant f=true) (p : Point) : f.eval p<0 := by
  have h : f.c<0 ∧ f.q=0 ∧ f.x=0 ∧ f.y=0 ∧ f.z=0 := of_decide_eq_true hf
  simpa [Row.eval,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2] using h.1

inductive Cert where
  | dead (weights : List (ℕ × ℕ))
  | stop
  | pass (proof : Cert)
  | expand (proof : Cert)
  | fork (yes no : Cert)
  deriving Inhabited

def check : Cert → List Row → Query → Bool
  | .dead w, fs, _ => negativeConstant (combination fs w)
  | .stop, _, .stop => true
  | .pass proof, fs, .must gs k => check proof (gs++fs) (k ())
  | .pass proof, fs, .avoid _ k => check proof fs (k ())
  | .expand proof, fs, .avoid gs k => check proof fs (expand gs k)
  | .fork yes no, fs, .test f ky kn =>
    check yes (f::fs) (ky ()) && check no (f.flip::fs) (kn ())
  | _, _, _ => false

theorem check_sound (cert : Cert) (fs : List Row) (g : Query) (h : check cert fs g=true)
    (p : Point) (hp : Holds p fs) : ¬ Possible p g := by
  induction cert generalizing fs g with
  | dead w =>
    have hn := negativeConstant_eval h p
    exact fun _ => (not_lt_of_ge (combination_nonnegative p fs w hp)) hn
  | stop => cases g <;> simp_all [check,Possible]
  | pass cert ih =>
    cases g with
    | must gs k => exact fun a => ih (gs++fs) (k ()) h (holds_append.mpr ⟨a.1,hp⟩) a.2
    | avoid gs k => exact fun a => ih fs (k ()) h hp a.2
    | _ => simp [check] at h
  | expand cert ih =>
    cases g with
    | avoid gs k => exact fun a => ih fs (expand gs k) h hp ((possible_expand p gs k).mpr a)
    | _ => simp [check] at h
  | fork y n iy ino =>
    cases g with
    | test f ky kn =>
      have ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      by_cases ok : 0 ≤ f.eval p
      · simpa [Possible,ok] using iy (f::fs) (ky ()) a (holds_cons.mpr ⟨ok,hp⟩)
      · have hn : 0 ≤ f.flip.eval p := by rw [Row.eval_flip]; omega
        simpa [Possible,ok] using ino (f.flip::fs) (kn ()) b (holds_cons.mpr ⟨hn,hp⟩)
    | _ => simp [check] at h

end SixCertificate
