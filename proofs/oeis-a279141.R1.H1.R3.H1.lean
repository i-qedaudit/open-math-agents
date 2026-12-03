import OMAReductions.R_oeis_a279141_R1_H1_R3

/-! At each depth and height, one bit carries all the dependence on the previous
state at that depth. The remaining inputs already repeat. A unary Boolean map
satisfies f³=f, so at most one input period is transient and two input periods
suffice for repetition. Induction starts with the alternating exterior. The
moving coordinates were used for an arbitrary finite strip in @braklouis's
note #559082; the unary recurrence gives explicit bounds here. -/
-- uses note #559082
namespace Rule137Clock

theorem unary_cube (f : Bool → Bool) (a : Bool) : f (f (f a)) = f a := by
  cases a <;> cases z : f false <;> cases o : f true <;> simp [z,o]

theorem forced_double (a : ℕ → Bool) (U : ℕ → Bool → Bool)
    (step : ∀ t, a (t+1)=U t (a t)) (s p : ℕ)
    (period : ∀ t, s≤t → U (t+p)=U t) (t : ℕ) (ht : s+p≤t) :
    a (t+p+p)=a t := by
  obtain ⟨v,rfl⟩ : ∃ v, t=v+p := ⟨t-p,by omega⟩
  have hv : s≤v := by omega
  let evol : ℕ → Bool → Bool := Nat.rec (fun b => b) (fun j g b => U (v+j) (g b))
  have shift (x q : ℕ) (hx : s≤x) : U (x+q*p)=U x := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,←Nat.add_assoc,period _ (by omega),ih]
  have track (n q : ℕ) : a (v+q*p+n)=evol n (a (v+q*p)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change a (v+q*p+n+1) = U (v+n) (evol n (a (v+q*p)))
      rw [step,ih,show v+q*p+n=v+n+q*p by omega,shift _ _ (by omega)]
  have h0 : a (v+p)=evol p (a v) := by simpa using track p 0
  have h1 : a (v+p+p)=evol p (a (v+p)) := by simpa using track p 1
  have h2 : a (v+p+p+p)=evol p (a (v+p+p)) := by
    simpa only [two_mul,←Nat.add_assoc] using track p 2
  rw [h2,h1,h0]
  exact unary_cube _ _


open OMA.S_oeis_a279141 OMA.R_oeis_a279141_R1

def front (t : ℕ) (u y : ℤ) := cell 137 t ((t:ℤ)-u) y

def driver (t : ℕ) (u y : ℤ) (b : Bool) : Bool :=
  (137:ℕ).testBit ((front t (u-1) y).toNat + 2*((front t (u-2) y).toNat + b.toNat +
    (front t (u-1) (y+1)).toNat + (front t (u-1) (y-1)).toNat))

theorem move (t : ℕ) (u y : ℤ) : front (t+1) u y = driver t u y (front t u y) := by
  simp only [front,driver,cell,Nat.cast_add,Nat.cast_one]
  congr 1
  ring_nf

theorem below (k : ℕ) (u y : ℤ) (hu : u < k) (t : ℕ) (ht : 2^(k+1) ≤ t+2) :
    front (t+2^(k+1)) u y=front t u y := by
  induction k generalizing u y t with
  | zero =>
    have hu' : u < 0 := by exact_mod_cast hu
    have outside' (v : ℕ) : front v u y=decide (v%2=1) := by
      apply outside
      have hx : (v:ℤ)≤(v:ℤ)-u-1 := by omega
      have hy := abs_nonneg y
      have h := le_abs_self ((v:ℤ)-u)
      omega
    rw [outside',outside']
    change decide ((t+2)%2=1)=decide (t%2=1)
    rw [show (t+2)%2=t%2 by omega]
  | succ k ih =>
    let p := 2^(k+1)
    have hp : 2≤p := by
      dsimp [p]
      rw [pow_succ]
      have h : 0 < 2^k := pow_pos (by decide) _
      omega
    have hp2 : 2^(k+1+1)=p+p := by simp [p,pow_succ,Nat.mul_two]
    have hmin : (p-2)+p≤t := by rw [hp2] at ht; omega
    have dep (v : ℕ) (hv : p-2≤v) : driver (v+p) u y = driver v u y := by
      have h1 (z : ℤ) := ih (u-1) z (by omega) v (by change p≤v+2; omega)
      have h2 := ih (u-2) y (by omega) v (by change p≤v+2; omega)
      funext b
      simp only [driver,p,h1,h2]
    rw [hp2,←Nat.add_assoc]
    exact forced_double (fun n => front n u y) (fun n => driver n u y) (fun n => move n u y)
      (p-2) p dep t hmin

end Rule137Clock

theorem OMA.solution : OMA.R_oeis_a279141_R1_H1_R3.H1 := by
  intro u t y ht
  exact Rule137Clock.below (u+1) (u:ℤ) y (by omega) t ht
