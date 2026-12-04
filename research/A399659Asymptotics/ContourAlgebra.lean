import Mathlib

/-! Integer Horner polynomials, a squared modulus on the unit circle, and a
positivity certificate for transformed real intervals. Coefficients ascend. -/

namespace ContourAlgebra

abbrev Poly := List ℤ

def ev {R : Type*} [CommRing R] (p : Poly) (x : R) : R :=
  match p with
  | [] => 0
  | c :: t => c + x * ev t x

def add : Poly → Poly → Poly
  | [], q => q
  | c :: p, [] => c :: p
  | c :: p, d :: q => (c+d) :: add p q

def scale (a : ℤ) (p : Poly) : Poly := p.map (a * ·)

def mul : Poly → Poly → Poly
  | [], _ => []
  | c :: p, q => add (scale c q) (0 :: mul p q)

@[simp] theorem ev_add {R : Type*} [CommRing R] (p q : Poly) (x : R) :
    ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [ev, add]
  | cons c p ih => cases q <;> simp [ev, add, ih]; ring

@[simp] theorem ev_scale {R : Type*} [CommRing R] (c : ℤ) (p : Poly) (x : R) :
    ev (scale c p) x = (c : R) * ev p x := by
  induction p with
  | nil => simp [ev, scale]
  | cons a p ih =>
    change ((c*a : ℤ) : R) + x * ev (scale c p) x = (c : R) * (a + x * ev p x)
    rw [ih, Int.cast_mul]; ring

@[simp] theorem ev_mul {R : Type*} [CommRing R] (p q : Poly) (x : R) :
    ev (mul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [ev, mul]
  | cons a p ih => simp [mul, ev, ih]; ring

@[simp] theorem real_eval (p : Poly) (x : ℝ) :
    ev p (x : ℂ) = (ev p x : ℝ) := by
  induction p with
  | nil => simp [ev]
  | cons c p ih => simp [ev, ih]

def clean : Poly → Poly
  | [] => []
  | c :: p => let q := clean p; if c = 0 ∧ q = [] then [] else c :: q

@[simp] theorem ev_clean {R : Type*} [CommRing R] (p : Poly) (x : R) :
    ev (clean p) x = ev p x := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [clean]; split
    · rename_i h; obtain ⟨rfl, he⟩ := h; rw [he] at ih; simp [ev, ← ih]
    · simp [ev, ih]

/-- Remainder A(t)+B(t)z upon using z²=2tz-1. -/
def reduceQuadratic : Poly → Poly × Poly
  | [] => ([], [])
  | c :: p =>
    let (a, b) := reduceQuadratic p
    (add [c] (scale (-1) b), add a (0 :: scale 2 b))

theorem reduce_spec {R : Type*} [CommRing R] (p : Poly) (t z : R)
    (hz : z*z = 2*t*z-1) :
    ev p z = ev (reduceQuadratic p).1 t + ev (reduceQuadratic p).2 t * z := by
  induction p with
  | nil => simp [reduceQuadratic, ev]
  | cons c p ih =>
    simp only [reduceQuadratic, ev, ev_add, ev_scale, Int.cast_zero, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, mul_zero, add_zero, zero_add, neg_mul, one_mul]
    rw [ih]
    linear_combination ev (reduceQuadratic p).2 t * hz

def normPoly (p : Poly) : Poly :=
  let (a, b) := reduceQuadratic p
  add (add (mul a a) (mul b b)) (0 :: scale 2 (mul a b))

theorem norm_spec (p : Poly) (z : ℂ) (hz : Complex.normSq z = 1) :
    ev (normPoly p) z.re = Complex.normSq (ev p z) := by
  have hxy : z.re*z.re + z.im*z.im = 1 := by simpa [Complex.normSq_apply] using hz
  have hquad : z*z = 2*(z.re : ℂ)*z-1 := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> linarith
  rw [reduce_spec p (z.re : ℂ) z hquad]
  simp only [normPoly, ev_add, ev_mul, ev, ev_scale, Int.cast_zero, Int.cast_ofNat,
    zero_add, real_eval]
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  linear_combination -(ev (reduceQuadratic p).2 z.re)^2 * hxy

/-- Homogenized substitution t=(a+bu)/(h+hu). The second polynomial
records the denominator to the power of the number of input coefficients. -/
def transform (a b h : ℤ) : Poly → Poly × Poly
  | [] => ([], [1])
  | c :: p =>
    let (v, d) := transform a b h p
    (add (scale c d) (mul [a,b] v), mul [h,h] d)

theorem transform_spec (a b h : ℤ) (p : Poly) (u t : ℝ)
    (ht : (a : ℝ) + b*u = (h+h*u)*t) :
    ev (transform a b h p).2 u = ((h : ℝ)+h*u)^p.length ∧
    ev (transform a b h p).2 u * ev p t = ((h : ℝ)+h*u)*ev (transform a b h p).1 u := by
  induction p with
  | nil => simp [transform, ev]
  | cons c p ih =>
    obtain ⟨hden, hval⟩ := ih
    simp only [transform, ev_add, ev_mul, ev_scale, ev, mul_zero, add_zero,
      List.length_cons, pow_succ]
    constructor
    · rw [hden]; ring
    · linear_combination (u*(h:ℝ)+(h:ℝ))*t*hval - ((h:ℝ)+h*u)*ev (transform a b h p).1 u*ht

def positive (p : Poly) : Bool :=
  match p with
  | [] => false
  | c :: q => decide (0 < c) && q.all (fun d => decide (0 ≤ d))

theorem ev_nonneg (p : Poly) (u : ℝ) (hu : 0 ≤ u)
    (hp : p.all (fun d => decide (0 ≤ d)) = true) : 0 ≤ ev p u := by
  induction p with
  | nil => simp [ev]
  | cons c q ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact add_nonneg (by exact_mod_cast hp.1) (mul_nonneg hu (ih hp.2))

theorem ev_pos (p : Poly) (u : ℝ) (hu : 0 ≤ u) (hp : positive p = true) :
    0 < ev p u := by
  cases p with
  | nil => simp [positive] at hp
  | cons c q =>
    simp only [positive, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hp.1) (mul_nonneg hu (ev_nonneg q u hu hp.2))

theorem interval_pos (p : Poly) (a b h : ℤ) (t : ℝ) (hh : (0 : ℝ) < h)
    (hl : (a : ℝ) ≤ h*t) (hr : h*t < (b : ℝ))
    (hp : positive (transform a b h p).1 = true) : 0 < ev p t := by
  let u := ((h : ℝ)*t-a)/(b-h*t)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)
  have ht : (a : ℝ)+b*u = (h+h*u)*t := by
    dsimp [u]; field_simp [ne_of_gt (sub_pos.mpr hr)]; ring
  obtain ⟨hd, hv⟩ := transform_spec a b h p u t ht
  have hpos : 0 < (h : ℝ)+h*u := add_pos_of_pos_of_nonneg hh (mul_nonneg hh.le hu)
  rw [hd] at hv
  exact pos_of_mul_pos_right (hv.trans_gt (mul_pos hpos (ev_pos _ u hu hp))) (pow_nonneg hpos.le _)

end ContourAlgebra
