import Mathlib

/-! Projective identities for the vertex-to-midpoint lines in OEIS A320422. -/

namespace YoungIncidence

@[ext] structure Coordinates (R : Type*) where
  x : R
  y : R
  z : R

variable {R : Type*} [CommRing R]

def join (u v : Coordinates R) : Coordinates R :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

def value (l u : Coordinates R) : R := l.x * u.x + l.y * u.y + l.z * u.z

def det (a b c : Coordinates R) : R := value a (join b c)

theorem value_join_left (u v : Coordinates R) : value (join u v) u = 0 := by
  simp only [value, join]
  ring

theorem value_join_right (u v : Coordinates R) : value (join u v) v = 0 := by
  simp only [value, join]
  ring

theorem restriction_minor (u v l m : Coordinates R) :
    det (join u v) l m = value l u * value m v - value l v * value m u := by
  simp only [det, value, join]
  ring

theorem concurrent_det (l m n : Coordinates R) (x y : R)
    (hl : value l ⟨x, y, 1⟩ = 0) (hm : value m ⟨x, y, 1⟩ = 0)
    (hn : value n ⟨x, y, 1⟩ = 0) : det l m n = 0 := by
  have h : det l m n = (m.x * n.y - m.y * n.x) * value l ⟨x, y, 1⟩ +
      (n.x * l.y - n.y * l.x) * value m ⟨x, y, 1⟩ +
      (l.x * m.y - l.y * m.x) * value n ⟨x, y, 1⟩ := by
    simp only [det, value, join]
    ring
  simp [h, hl, hm, hn]

theorem normalized_incidence {K : Type*} [Field K] (u v l m : Coordinates K)
    (hl : value l u ≠ 0) (hm : value m u ≠ 0) :
    det (join u v) l m = 0 ↔ value l v / value l u = value m v / value m u := by
  rw [restriction_minor, sub_eq_zero, div_eq_div_iff hl hm]
  constructor <;> intro h <;> linear_combination -h

def vertex (x x' : R) : Coordinates R := ⟨x, x', 1⟩

def midpoint (y y' t t' : R) : Coordinates R :=
  ⟨y + y * t, y' + y' * t', 2⟩

theorem median_coordinates (x x' y y' t t' : R) :
    join (vertex x x') (midpoint y y' t t') =
      ⟨2 * x' - y' - y' * t', y + y * t - 2 * x,
        x * y' + x * y' * t' - x' * y - x' * y * t⟩ := by
  ext <;> simp only [join, vertex, midpoint] <;> ring

/-- Three homogeneous rows adding to zero have zero determinant. -/
theorem det_row_sum (l m n : Coordinates R)
    (hx : l.x + m.x + n.x = 0) (hy : l.y + m.y + n.y = 0)
    (hz : l.z + m.z + n.z = 0) : det l m n = 0 := by
  simp only [det, value, join]
  linear_combination (l.y*m.z-l.z*m.y)*hx +
    (l.z*m.x-l.x*m.z)*hy + (l.x*m.y-l.y*m.x)*hz

/-- Reverse pairings of equilateral triples of endpoints always form a pencil
of projective lines. The two triangles may have different circumradii. -/
theorem reversed_equilateral_det (x y u v s w : R) (hw : w ^ 2 + w + 1 = 0) :
    det (join ⟨x,y,1⟩ ⟨u,v,s⟩)
      (join ⟨x*w,y*w^2,1⟩ ⟨u*w^2,v*w,s⟩)
      (join ⟨x*w^2,y*w,1⟩ ⟨u*w,v*w^2,s⟩) = 0 := by
  apply det_row_sum <;> simp only [join]
  · linear_combination (y*s-v)*hw
  · linear_combination (u-x*s)*hw
  · linear_combination (x*v-y*u)*(w^2-w+1)*hw

/-- Opposite-sign reflections in boundary-index coordinates fix one axis and two chords. -/
def radial {A : Type*} [AddCommGroup A] (step u v : A) : Prop := u + u = v + v + step

def mirrorTriple {A : Type*} [AddCommGroup A] (step u v x y w z : A) : Prop :=
  radial step u v ∧ x + w = u + u ∧ y + z + step = u + u

theorem mirrorTriple_iff {A : Type*} [AddCommGroup A] (step u v x y w z : A) :
    mirrorTriple step u v x y w z ↔
      radial step u v ∧ w = u + u - x ∧ z = u + u - y - step := by
  unfold mirrorTriple
  constructor
  · rintro ⟨h, h₁, h₂⟩
    exact ⟨h, by abel_nf at h₁ ⊢; grind, by abel_nf at h₂ ⊢; grind⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨h, by abel, by abel⟩

/-- Euler's crossing-pair count after subtracting the central and axial losses. -/
theorem tile_polynomial (k : ℤ) :
    let n := 2 * k + 1
    6 * (1 + n * (n - 2)) + n ^ 2 * (n - 1) * (n - 2) -
        3 * (n - 1) * (n - 2) - 6 * n * k * (k - 1) =
      2 * k * n * (4 * k ^ 2 - 3 * k + 5) := by
  dsimp
  ring

end YoungIncidence
