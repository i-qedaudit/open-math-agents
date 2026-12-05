import Mathlib

/-! Two-step contraction of a weighted half-line walk. Down steps starting
at height j have weight c j. Up steps have weight one. -/

namespace DyckContraction

variable {R : Type*} [CommSemiring R]

def spike (i : ℕ) : R := if i = 0 then 1 else 0

def step (c : ℕ → R) (f : ℕ → R) : ℕ → R
  | 0 => f 1
  | i+1 => f (i+2) + c (i+1)*f i

def jac (a b : ℕ → R) (f : ℕ → R) : ℕ → R
  | 0 => f 1 + a 0*f 0
  | i+1 => f (i+2) + a (i+1)*f (i+1) + b (i+1)*f i

def sym (a r : ℕ → R) (f : ℕ → R) : ℕ → R
  | 0 => r 1*f 1+a 0*f 0
  | i+1 => r (i+2)*f (i+2)+a (i+1)*f (i+1)+r (i+1)*f i

def evenA (c : ℕ → R) : ℕ → R
  | 0 => c 1
  | i+1 => c (2*i+2)+c (2*i+3)
def evenB (c : ℕ → R) (i : ℕ) := c (2*i)*c (2*i-1)
def oddA (c : ℕ → R) (i : ℕ) := c (2*i+1)+c (2*i+2)
def oddB (c : ℕ → R) (i : ℕ) := c (2*i)*c (2*i+1)

theorem even_step (c f : ℕ → R) (i : ℕ) :
    step c (step c f) (2*i) = jac (evenA c) (evenB c) (fun k => f (2*k)) i := by
  cases i with
  | zero => simp [step,jac,evenA]
  | succ i => simp [Nat.mul_succ, step, jac, evenA, evenB]; ring

theorem odd_step (c f : ℕ → R) (i : ℕ) :
    step c (step c f) (2*i+1) = jac (oddA c) (oddB c) (fun k => f (2*k+1)) i := by
  cases i with
  | zero => simp [step,jac,oddA]; ring
  | succ i => simp [Nat.mul_succ, step, jac, oddA, oddB]; ring

def run {V : Type*} (L : V → V) (v : V) : ℕ → V
  | 0 => v
  | n+1 => L (run L v n)

theorem run_add {V : Type*} (L : V → V) (v : V) (n m : ℕ) :
    run L v (n+m) = run L (run L v n) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [run, ih]

theorem even_run (c f : ℕ → R) (n i : ℕ) :
    run (step c) f (2*n) (2*i) =
      run (jac (evenA c) (evenB c)) (fun k => f (2*k)) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, run_add]
    change step c (step c _) _ = _
    rw [even_step]; simp only [ih, run]

theorem odd_run (c f : ℕ → R) (n i : ℕ) :
    run (step c) f (2*n) (2*i+1) =
      run (jac (oddA c) (oddB c)) (fun k => f (2*k+1)) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, run_add]
    change step c (step c _) _ = _
    rw [odd_step]; simp only [ih, run]

theorem jac_mul (a b f : ℕ → R) (v : R) (i : ℕ) :
    jac a b (fun k => v*f k) i = v * jac a b f i := by
  cases i <;> simp [jac] <;> ring

theorem run_jac_mul (a b f : ℕ → R) (v : R) (n i : ℕ) :
    run (jac a b) (fun k => v*f k) n i = v * run (jac a b) f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    rw [funext ih, jac_mul]

theorem shifted_moment (c : ℕ → R) (n : ℕ) :
    run (step c) spike (2*(n+1)) 0 =
      c 1 * run (jac (oddA c) (oddB c)) spike n 0 := by
  have hsp (k : ℕ) : step c spike (2*k+1) = c 1*spike k := by
    cases k <;> simp [Nat.mul_succ,step,spike]
  change run (step c) spike (2*n+1) 1 = _
  rw [show 2*n+1 = 1+2*n by omega, run_add]
  change run (step c) (step c spike) (2*n) (2*0+1) = _
  rw [odd_run, funext hsp, run_jac_mul]

def gauge (r : ℕ → R) : ℕ → R
  | 0 => 1
  | i+1 => gauge r i*r (i+1)

theorem gauge_step (a r f : ℕ → R) (i : ℕ) :
    gauge r i * sym a r f i =
      jac a (fun k => r k^2) (fun k => gauge r k*f k) i := by
  cases i <;> simp [sym,jac,gauge]; ring

theorem gauge_run (a r : ℕ → R) (n i : ℕ) :
    gauge r i * run (sym a r) spike n i =
      run (jac a (fun k => r k^2)) spike n i := by
  induction n generalizing i with
  | zero => cases i <;> simp [gauge,run,spike]
  | succ n ih =>
    simp only [run, gauge_step]
    rw [funext ih]

theorem symmetric_return (a r : ℕ → R) (n : ℕ) :
    run (sym a r) spike n 0 = run (jac a (fun k => r k^2)) spike n 0 := by
  simpa [gauge] using gauge_run a r n 0

end DyckContraction
