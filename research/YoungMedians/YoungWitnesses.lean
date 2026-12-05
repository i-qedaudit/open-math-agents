import Mathlib

/-! Index conditions for an exceptional triple of polygon medians. -/

namespace YoungWitnesses

variable {A : Type*} [AddCommGroup A]

def axis (s x y : A) : A := (x+x) - (y+y+s)

def mirror (s a b x y u v : A) : Prop :=
  axis s a b = 0 ∧ x+u = a+a ∧ y+v+s = a+a

def equilateral (a b c u v w : A) : Prop :=
  (3:ℕ) • (b-a) = 0 ∧ (3:ℕ) • (c-a) = 0 ∧ b+v = a+u ∧ c+w = a+u

def admissible (s a b c u v w : A) : Prop :=
  (axis s a u = 0 ∧ axis s b v = 0 ∧ axis s c w = 0) ∨
  mirror s a u b v c w ∨ mirror s b v a u c w ∨ mirror s c w a u b v ∨
  equilateral a b c u v w

def legal (s x y : A) : Prop := x ≠ y ∧ x ≠ y+s

def distinct (a b c : A) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

def witnesses (s a b c u v w : A) : List (List A) :=
  [[s], [a-u], [a-(u+s)], [b-v], [b-(v+s)], [c-w], [c-(w+s)],
   [a-b], [a-c], [b-c], [u-v], [u-w], [v-w],
   [axis s a u, axis s b v, axis s c w],
   [axis s a u, (b+c)-(a+a), (v+w+s)-(a+a)],
   [axis s b v, (a+c)-(b+b), (u+w+s)-(b+b)],
   [axis s c w, (a+b)-(c+c), (u+v+s)-(c+c)],
   [(3:ℕ) • (b-a), (3:ℕ) • (c-a), (b+v)-(a+u), (c+w)-(a+u)]]

theorem witnesses_length (s a b c u v w : A) :
    (witnesses s a b c u v w).length = 18 := rfl

set_option maxHeartbeats 2000000 in
theorem witnesses_iff (s a b c u v w : A) :
    (∀ group ∈ witnesses s a b c u v w, ∃ x ∈ group, x ≠ 0) ↔
      s ≠ 0 ∧ legal s a u ∧ legal s b v ∧ legal s c w ∧
      distinct a b c ∧ distinct u v w ∧ ¬admissible s a b c u v w := by
  classical
  simp [witnesses, legal, distinct, admissible, mirror, equilateral, sub_eq_zero, and_assoc]
  repeat intro
  simp only [imp_iff_not_or]

theorem witnesses_map {B : Type*} [AddCommGroup B] (f : A →+ B) (s a b c u v w : A) :
    (witnesses s a b c u v w).map (List.map f) =
      witnesses (f s) (f a) (f b) (f c) (f u) (f v) (f w) := by
  simp [witnesses, axis]

def coordinate (i : Fin 6) : Fin 6 → ℤ := fun j => if i=j then 1 else 0

def integerWitnesses : List (List (Fin 6 → ℤ)) :=
  witnesses (coordinate 5) 0 (coordinate 0) (coordinate 1)
    (coordinate 2) (coordinate 3) (coordinate 4)

def squaredNorm (v : Fin 6 → ℤ) : ℤ := ∑ i, v i ^ 2

set_option maxRecDepth 12000 in
theorem witness_norm_bound :
    integerWitnesses.flatten.all (fun v => decide (squaredNorm v ≤ 32)) = true := by decide

end YoungWitnesses
