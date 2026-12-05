import YoungIncidence

/-! Factoring the three-line determinant in characteristic two. -/

namespace YoungBinaryLines

open YoungIncidence

variable {R A : Type*} [CommRing R] [CharP R 2] [AddCommGroup A]

def scaleColumns (u v w : R) (l : Coordinates R) : Coordinates R :=
  ⟨u*l.x, v*l.y, w*l.z⟩

omit [CharP R 2] in
theorem determinant_columns (u v w : R) (l m n : Coordinates R) :
    det (scaleColumns u v w l) (scaleColumns u v w m) (scaleColumns u v w n) =
      (u*v*w) * det l m n := by
  simp only [det, value, join, scaleColumns]
  ring

def fullLine (e : A → R) (s x y : A) : Coordinates R :=
  ⟨2*e (-x) - e (-y) - e (-y-s), e y + e (y+s) - 2*e x,
    e (x-y)+e (x-y-s)-e (y-x)-e (y+s-x)⟩

def reducedLine (e : A → R) (s x y : A) : Coordinates R :=
  ⟨e (-y), e y, e (x-y)+e (y+s-x)⟩

theorem line_factor (e : A → R) (he : ∀ a b, e (a+b) = e a * e b) (s x y : A) :
    fullLine e s x y = scaleColumns (1+e (-s)) (1+e s) (1+e (-s)) (reducedLine e s x y) := by
  have h₁ : -s + -y = -y-s := by abel
  have h₂ : s+y = y+s := add_comm _ _
  have h₃ : -s+(x-y) = x-y-s := by abel
  have h₄ : -s+(y+s-x) = y-x := by abel
  ext <;> simp only [fullLine, reducedLine, scaleColumns, CharTwo.two_eq_zero,
    zero_mul, CharTwo.sub_eq_add, zero_add, add_zero, add_mul, mul_add, one_mul,
    ← he, h₁, h₂, h₃, h₄]
  abel

theorem determinant_factor (e : A → R) (he : ∀ a b, e (a+b) = e a * e b)
    (s a b c u v w : A) :
    det (fullLine e s a u) (fullLine e s b v) (fullLine e s c w) =
      ((1+e (-s))*(1+e s)*(1+e (-s))) *
      det (reducedLine e s a u) (reducedLine e s b v) (reducedLine e s c w) := by
  simp only [line_factor e he, determinant_columns]

def offDiagonal (total x y : A) : A := x + (y+y) - total

omit [CharP R 2] in
theorem reduced_product (e : A → R) (he : ∀ a b, e (a+b) = e a * e b)
    (s u v x w total : A) (ht : u+v+w=total) :
    e (-u)*e v*(e (x-w)+e (w+s-x)) =
      e (offDiagonal total x v) + e (s-offDiagonal total x u) := by
  rw [mul_add, ← he, ← he, ← he]
  unfold offDiagonal
  subst total
  congr 2 <;> abel

def mirrorTerm (e : A → R) (s x : A) := e x + e (s-x)

theorem reduced_determinant (e : A → R) (he : ∀ a b, e (a+b) = e a * e b)
    (s a b c u v w : A) :
    let t := u+v+w
    det (reducedLine e s a u) (reducedLine e s b v) (reducedLine e s c w) =
      mirrorTerm e s (offDiagonal t a v) + mirrorTerm e s (offDiagonal t a w) +
      mirrorTerm e s (offDiagonal t b u) + mirrorTerm e s (offDiagonal t b w) +
      mirrorTerm e s (offDiagonal t c u) + mirrorTerm e s (offDiagonal t c v) := by
  dsimp only
  have expand : det (reducedLine e s a u) (reducedLine e s b v) (reducedLine e s c w) =
      e (-u)*e v*(e (c-w)+e (w+s-c)) + e (-u)*e w*(e (b-v)+e (v+s-b)) +
      e (-v)*e u*(e (c-w)+e (w+s-c)) + e (-v)*e w*(e (a-u)+e (u+s-a)) +
      e (-w)*e u*(e (b-v)+e (v+s-b)) + e (-w)*e v*(e (a-u)+e (u+s-a)) := by
    simp only [det, value, join, reducedLine, CharTwo.sub_eq_add]
    ring
  rw [expand]
  simp only [reduced_product e he s u v c w (u+v+w) (by abel),
    reduced_product e he s u w b v (u+v+w) (by abel),
    reduced_product e he s v u c w (u+v+w) (by abel),
    reduced_product e he s v w a u (u+v+w) (by abel),
    reduced_product e he s w u b v (u+v+w) (by abel),
    reduced_product e he s w v a u (u+v+w) (by abel), mirrorTerm]
  abel

end YoungBinaryLines
