import DecimalColumns

namespace DecimalCarry

open DecimalColumns

inductive Mode | start | z | ok | bad deriving DecidableEq, Repr

def change : Mode → Col → Mode
  | .start, p => if p = zero then .z else if p = first then .ok else .bad
  | .z, p => if p = zero then .z else .bad
  | .ok, p => if p = rest then .ok else .bad
  | .bad, _ => .bad

def pure (p : Col) (w : List Col) : Prop := ∀ c ∈ w, c = p

def permits (m : Mode) (w : List Col) : Prop :=
  match m with
  | .start => pure zero w ∨ ∃ t, w=first::t ∧ pure rest t
  | .z => pure zero w
  | .ok => pure rest w
  | .bad => False

theorem permits_cons (m : Mode) (p : Col) (w : List Col) :
    permits (change m p) w → permits m (p::w) := by
  cases m <;> by_cases hz : p=zero <;> by_cases hf : p=first <;>
    by_cases hr : p=rest <;> simp_all [change,permits,pure]
  aesop

structure State where
  q : ℤ
  carry : ℤ
  mode : Mode
  deriving DecidableEq, Repr

def states (z : ℤ) : List State :=
  if z=3 then [
    ⟨0,0,.start⟩, ⟨0,0,.z⟩, ⟨0,1,.bad⟩, ⟨0,3,.bad⟩, ⟨0,4,.bad⟩,
    ⟨1,3,.bad⟩, ⟨1,3,.start⟩, ⟨1,4,.bad⟩,
    ⟨2,1,.bad⟩, ⟨2,4,.bad⟩, ⟨2,6,.start⟩,
    ⟨3,1,.bad⟩, ⟨3,4,.bad⟩, ⟨3,9,.start⟩,
    ⟨4,4,.ok⟩, ⟨4,12,.start⟩,
    ⟨5,15,.start⟩]
  else [
    ⟨-3,-2,.bad⟩, ⟨-3,1,.bad⟩, ⟨-3,9,.start⟩,
    ⟨-2,-2,.ok⟩, ⟨-2,6,.start⟩,
    ⟨-1,-3,.bad⟩, ⟨-1,-2,.bad⟩, ⟨-1,0,.bad⟩, ⟨-1,1,.bad⟩, ⟨-1,3,.start⟩,
    ⟨0,-3,.bad⟩, ⟨0,-2,.bad⟩, ⟨0,0,.start⟩, ⟨0,0,.z⟩, ⟨0,1,.bad⟩,
    ⟨1,-3,.bad⟩, ⟨1,-3,.start⟩, ⟨1,-2,.bad⟩]

def weight (z : ℤ) (p : Col) : ℤ :=
  p.a.toNat + z*(p.b.toNat + z*(p.c.toNat + z*p.d.toNat))

def next (z : ℤ) (s : State) (p : Col) : State :=
  ⟨s.q,(s.carry + weight z p)/10,change s.mode p⟩

theorem closed : ∀ z ∈ ([3,-3] : List ℤ), ∀ s ∈ states z, ∀ p : Col,
    (s.carry + weight z p) % 10 = 0 → next z s p ∈ states z := by
  decide

theorem terminal : ∀ z ∈ ([3,-3] : List ℤ), ∀ s ∈ states z,
    s.carry = s.q → s.mode ≠ .bad := by decide

theorem initial {z q : ℤ} (hz : z=3 ∨ z= -3)
    (hq : if z=3 then 0 ≤ q ∧ q ≤ 5 else -3 ≤ q ∧ q ≤ 1) :
    (⟨q,z*q,.start⟩ : State) ∈ states z := by
  rcases hz with rfl | rfl <;> norm_num at hq <;> obtain ⟨lo,hi⟩ := hq <;>
    interval_cases q <;> decide

def folded (z : ℤ) : List Col → ℤ
  | [] => 0
  | p::w => weight z p + 10 * folded z w

theorem decode (z : ℤ) (hz : z ∈ ([3,-3] : List ℤ)) (w : List Col)
    (s : State) (hs : s ∈ states z)
    (he : s.carry + folded z w = 10^w.length * s.q) : permits s.mode w := by
  induction w generalizing s with
  | nil =>
    have hq : s.carry = s.q := by simpa [folded] using he
    have hn := terminal z hz s hs hq
    cases hm : s.mode <;> simp_all [permits,pure]
  | cons p w ih =>
    simp only [folded,List.length_cons,pow_succ] at he
    have hstep : s.carry + weight z p =
        10 * (10^w.length * s.q - folded z w) := by linear_combination he
    have hdiv : (s.carry + weight z p)%10=0 := by simp [hstep]
    have hquot : (s.carry + weight z p)/10 = 10^w.length * s.q - folded z w := by
      simp [hstep]
    have ht : (next z s p).carry + folded z w = 10^w.length*(next z s p).q := by
      simp [next,hquot]
    exact permits_cons s.mode p w (ih (next z s p) (closed z hz s hs p hdiv) ht)

theorem folded_rows (z : ℤ) (w : List Col) :
    folded z w = row Col.a w + z*(row Col.b w + z*(row Col.c w + z*row Col.d w)) := by
  induction w with
  | nil => simp [folded,row]
  | cons p w ih =>
    simp only [folded, weight, row, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih]
    ring

end DecimalCarry
