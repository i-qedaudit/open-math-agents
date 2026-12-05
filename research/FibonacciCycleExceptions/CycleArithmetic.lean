import Mathlib

namespace CycleExceptions

abbrev Vector2 := ℚ × ℚ

@[ext] structure Matrix2 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq

namespace Matrix2

def unit : Matrix2 := ⟨1, 0, 0, 1⟩

def mul (p q : Matrix2) : Matrix2 :=
  ⟨p.a*q.a+p.b*q.c, p.a*q.b+p.b*q.d, p.c*q.a+p.d*q.c, p.c*q.b+p.d*q.d⟩

def act (p : Matrix2) (v : Vector2) : Vector2 := (p.a*v.1+p.b*v.2, p.c*v.1+p.d*v.2)

def det (p : Matrix2) := p.a*p.d-p.b*p.c

def adj (p : Matrix2) : Matrix2 := ⟨p.d, -p.b, -p.c, p.a⟩

def scale (s : ℚ) (p : Matrix2) : Matrix2 := ⟨s*p.a, s*p.b, s*p.c, s*p.d⟩

def inv (p : Matrix2) : Matrix2 := (adj p).scale p.det⁻¹

@[simp] theorem unit_mul (p : Matrix2) : unit.mul p = p := by cases p; simp [unit, mul]
@[simp] theorem mul_unit (p : Matrix2) : p.mul unit = p := by cases p; simp [unit, mul]
@[simp] theorem unit_act (v : Vector2) : unit.act v = v := by simp [act, unit]
theorem mul_assoc (p q r : Matrix2) : (p.mul q).mul r = p.mul (q.mul r) := by
  ext <;> dsimp [mul] <;> ring
theorem act_mul (p q : Matrix2) (v : Vector2) : (p.mul q).act v = p.act (q.act v) := by
  apply Prod.ext <;> dsimp [mul, act] <;> ring
theorem det_mul (p q : Matrix2) : (p.mul q).det = p.det*q.det := by dsimp [det, mul]; ring
theorem inv_mul {p : Matrix2} (h : p.det ≠ 0) : p.inv.mul p = unit := by
  have e : p.det⁻¹*(p.a*p.d-p.b*p.c) = 1 := inv_mul_cancel₀ h
  apply Matrix2.ext <;> dsimp [inv, scale, adj, mul, unit]
  · calc _ = p.det⁻¹*(p.a*p.d-p.b*p.c) := by ring
         _ = 1 := e
  · ring
  · ring
  · calc _ = p.det⁻¹*(p.a*p.d-p.b*p.c) := by ring
         _ = 1 := e
theorem mul_inv {p : Matrix2} (h : p.det ≠ 0) : p.mul p.inv = unit := by
  have e : p.det⁻¹*(p.a*p.d-p.b*p.c) = 1 := inv_mul_cancel₀ h
  apply Matrix2.ext <;> dsimp [inv, scale, adj, mul, unit]
  · calc _ = p.det⁻¹*(p.a*p.d-p.b*p.c) := by ring
         _ = 1 := e
  · ring
  · ring
  · calc _ = p.det⁻¹*(p.a*p.d-p.b*p.c) := by ring
         _ = 1 := e

end Matrix2

def step (e : ℚ) (c : ℕ) : Matrix2 :=
  let s : ℚ := if c = 0 then 1 else 1/2
  ⟨1-s*e, s, -e, 1⟩

/-- In reading order the last edge acts on the left of the transfer product. -/
def tour (e : ℚ) : List ℕ → Matrix2
  | [] => Matrix2.unit
  | c::w => (tour e w).mul (step e c)

theorem tour_append (e : ℚ) (u w : List ℕ) :
    tour e (u++w) = (tour e w).mul (tour e u) := by
  induction u with
  | nil => simp [tour]
  | cons c t ih => simp [tour, ih, Matrix2.mul_assoc]

theorem det_tour (e : ℚ) (w : List ℕ) : (tour e w).det = 1 := by
  induction w with
  | nil => norm_num [tour, Matrix2.unit, Matrix2.det]
  | cons c t ih => rw [tour, Matrix2.det_mul, ih, one_mul]; simp [step, Matrix2.det]

end CycleExceptions
