import RationalBox

/-! Simultaneous value and derivative bounds for every real tail obeying the
analytic estimates at row 16. All checked intermediate inverses exclude zero. -/

namespace GreenBounds

open RationalBox

structure Ops (A : Type) where
  c : ℕ → A
  add : A → A → A
  sub : A → A → A
  mul : A → A → A
  neg : A → A
  pow : A → ℕ → A
  inv : A → A

noncomputable def realOps : Ops ℝ := ⟨Nat.cast, (·+·), (·-·), (·*·), (-·), (·^·), (·⁻¹)⟩
def boxOps : Ops Box := ⟨fun n => point n, plus, minus, times, neg, power, reciprocal⟩

def d (o : Ops A) (s : A) := o.pow (o.sub (o.c 1) (o.pow s 2)) 2
def diag (o : Ops A) (j : ℕ) (s : A) :=
  o.sub (d o s) (o.mul (o.pow s (2*j+1)) (o.add (o.c 1) (o.pow s 2)))
def ddiag (o : Ops A) (j : ℕ) (s : A) :=
  let dd := o.neg (o.mul (o.mul (o.c 4) s) (o.sub (o.c 1) (o.pow s 2)))
  let mid := o.mul (o.mul (o.c (2*j+1)) (o.pow s (2*j))) (o.add (o.c 1) (o.pow s 2))
  o.sub (o.sub dd mid) (o.mul (o.c 2) (o.pow s (2*j+2)))
def den (o : Ops A) (j : ℕ) (s k : A) :=
  o.sub (diag o j s) (o.mul (o.pow s (4*j+6)) k)
def dslope (o : Ops A) (j : ℕ) (s k dk v : A) :=
  let dw := o.mul (o.c (4*j+6)) (o.pow s (4*j+5))
  let da := o.sub (o.sub (ddiag o j s) (o.mul dw k)) (o.mul (o.pow s (4*j+6)) dk)
  o.mul (o.neg da) (o.pow v 2)

def outer (o : Ops A) (s k : A) :=
  o.sub (o.sub (o.sub (o.c 1) s) (o.pow s 2)) (o.mul (o.pow s 6) k)
def douter (o : Ops A) (s k dk : A) :=
  o.sub (o.sub (o.sub (o.neg (o.c 1)) (o.mul (o.c 2) s))
    (o.mul (o.mul (o.c 6) (o.pow s 5)) k)) (o.mul (o.pow s 6) dk)

structure Jet (A B : Type*) where
  value : A
  slope : A
  regular : B

noncomputable def realJet (s t dt : ℝ) : ℕ → Jet ℝ Prop
  | 0 => ⟨t, dt, True⟩
  | n+1 =>
    let p := realJet s t dt n
    let j := 15-n
    let a := den realOps j s p.value
    let v := a⁻¹
    ⟨v, dslope realOps j s p.value p.slope v, p.regular ∧ a ≠ 0⟩

def boxJet (s : Box) : ℕ → Jet Box Bool
  | 0 => ⟨⟨-16,16⟩, ⟨-600,600⟩, true⟩
  | n+1 =>
    let p := boxJet s n
    let j := 15-n
    let a := den boxOps j s p.value
    let v := reciprocal a
    ⟨v, dslope boxOps j s p.value p.slope v, p.regular && excludesZero a⟩

theorem nat_spec (n : ℕ) : Contains (point (n : ℚ)) (n : ℝ) := by simpa using point_spec (n : ℚ)


theorem den_spec {s k : Box} {x y : ℝ} (j : ℕ) (hs : Contains s x) (hk : Contains k y) :
    Contains (den boxOps j s k) (den realOps j x y) := by
  exact minus_spec
    (minus_spec (power_spec (minus_spec (nat_spec 1) (power_spec hs 2)) 2)
      (times_spec (power_spec hs (2*j+1)) (plus_spec (nat_spec 1) (power_spec hs 2))))
    (times_spec (power_spec hs (4*j+6)) hk)

theorem dslope_spec {s k dk v : Box} {x y dy z : ℝ} (j : ℕ)
    (hs : Contains s x) (hk : Contains k y) (hd : Contains dk dy) (hv : Contains v z) :
    Contains (dslope boxOps j s k dk v) (dslope realOps j x y dy z) := by
  have hdd := neg_spec (times_spec (times_spec (nat_spec 4) hs)
    (minus_spec (nat_spec 1) (power_spec hs 2)))
  have hmid := times_spec (times_spec (nat_spec (2*j+1)) (power_spec hs (2*j)))
    (plus_spec (nat_spec 1) (power_spec hs 2))
  have hdiag := minus_spec (minus_spec hdd hmid) (times_spec (nat_spec 2) (power_spec hs (2*j+2)))
  have hdw := times_spec (nat_spec (4*j+6)) (power_spec hs (4*j+5))
  exact times_spec (neg_spec (minus_spec (minus_spec hdiag (times_spec hdw hk))
    (times_spec (power_spec hs (4*j+6)) hd))) (power_spec hv 2)

theorem outer_spec {s k : Box} {x y : ℝ} (hs : Contains s x) (hk : Contains k y) :
    Contains (outer boxOps s k) (outer realOps x y) := by
  exact minus_spec (minus_spec (minus_spec (nat_spec 1) hs) (power_spec hs 2))
    (times_spec (power_spec hs 6) hk)

theorem douter_spec {s k dk : Box} {x y dy : ℝ}
    (hs : Contains s x) (hk : Contains k y) (hd : Contains dk dy) :
    Contains (douter boxOps s k dk) (douter realOps x y dy) := by
  exact minus_spec (minus_spec (minus_spec (neg_spec (nat_spec 1)) (times_spec (nat_spec 2) hs))
    (times_spec (times_spec (nat_spec 6) (power_spec hs 5)) hk)) (times_spec (power_spec hs 6) hd)

def Rel (b : Jet Box Bool) (v : Jet ℝ Prop) :=
  b.regular = true → v.regular ∧ Contains b.value v.value ∧ Contains b.slope v.slope

theorem jet_spec {s : Box} {x t dt : ℝ} (hs : Contains s x)
    (ht : Contains ⟨-16,16⟩ t) (hd : Contains ⟨-600,600⟩ dt) (n : ℕ) :
    Rel (boxJet s n) (realJet x t dt n) := by
  induction n with
  | zero => exact fun _ => ⟨True.intro, ht, hd⟩
  | succ n ih =>
    intro h
    obtain ⟨hp, hz⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hprev, hk, hdk⟩ := ih hp
    obtain ⟨hnz, hv⟩ := reciprocal_spec (den_spec (15-n) hs hk) hz
    exact ⟨⟨hprev,hnz⟩, hv, dslope_spec (15-n) hs hk hdk hv⟩

noncomputable def realOuter (s t dt : ℝ) : Jet ℝ Prop :=
  let p := realJet s t dt 15
  ⟨outer realOps s p.value, douter realOps s p.value p.slope, p.regular⟩

def boxOuter (s : Box) : Jet Box Bool :=
  let p := boxJet s 15
  ⟨outer boxOps s p.value, douter boxOps s p.value p.slope, p.regular⟩

theorem real_outer_spec {s : Box} {x t dt : ℝ} (hs : Contains s x)
    (ht : Contains ⟨-16,16⟩ t) (hd : Contains ⟨-600,600⟩ dt) :
    Rel (boxOuter s) (realOuter x t dt) := by
  intro h
  obtain ⟨hr,hk,hdk⟩ := jet_spec hs ht hd 15 h
  exact ⟨hr, outer_spec hs hk, douter_spec hs hk hdk⟩

def rate (o : Ops A) (s : A) := o.add s (o.inv s)
def amp (o : Ops A) (s slope : A) := o.mul (o.neg (d o s)) (o.inv (o.mul s slope))

theorem rate_spec {s : Box} {x : ℝ} (hs : Contains s x) (hn : excludesZero s = true) :
    Contains (rate boxOps s) (rate realOps x) := plus_spec hs (reciprocal_spec hs hn).2

theorem amp_spec {s v : Box} {x y : ℝ} (hs : Contains s x) (hv : Contains v y)
    (hn : excludesZero (times s v) = true) :
    Contains (amp boxOps s v) (amp realOps x y) := by
  have hi := (reciprocal_spec (times_spec hs hv) hn).2
  exact times_spec (neg_spec (power_spec (minus_spec (nat_spec 1) (power_spec hs 2)) 2)) hi

end GreenBounds
