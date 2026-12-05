import DyckContraction

/-! The fractional-linear coordinates for the good-gap kernel and the two
contractions of the fixed-point Stieltjes weights. -/

namespace GapCoordinates

section Field
variable {R : Type*} [Field R] {x y s q : R}

def sigma (x y s : R) := 1-(1-y)*x*s
def phi (s t : R) := (s+t)/(1+s*t)
def omegaMap (x y u : R) := x*(1-(1-y)*x*u)/(1-x*u)
def lambdaMap (x y s u : R) := x*(1-(1-y)*x*u)/(1-x*s)
def kernel (x y u : R) := u-x-x*u^2+(1-y)*x^2*u

theorem derivative_parameter (hf : x*sigma x y s = s*(1-x*s)) (hn : 1-x*s ≠ 0) :
    (y*x^2/(1-x*s)^2)*(1-x*s) = x*(s-(1-y)*x) := by
  have h : (s-(1-y)*x)*(1-x*s) = y*x := by
    unfold sigma at hf; linear_combination -hf
  have hy : y*x^2 = (x*(s-(1-y)*x))*(1-x*s) := by linear_combination -x*h
  rw [hy,pow_two (1-x*s)]
  field_simp [hn]

theorem kernel_factor (hf : x*sigma x y s = s*(1-x*s)) (u : R) :
    s*kernel x y u = x*(u-s)*(1-s*u) := by
  unfold sigma at hf; unfold kernel
  linear_combination -u*hf

theorem transformed_pair (hf : x*sigma x y s = s*(1-x*s))
    (hq : q*(1-x*s) = x*(s-(1-y)*x)) (t : R) :
    x*(1+s*t)-(1-y)*x^2*(s+t) = (1-x*s)*(s+q*t) ∧
    (1+s*t)-x*(s+t) = (1-x*s)*(1+s*(q*t)) := by
  unfold sigma at hf
  constructor
  · linear_combination hf-t*hq
  · linear_combination -t*hf-s*t*hq

theorem transformed_num (hf : x*sigma x y s = s*(1-x*s))
    (hq : q*(1-x*s) = x*(s-(1-y)*x)) (t : R) (h : 1+s*t ≠ 0) :
    x*(1-(1-y)*x*phi s t) = ((1-x*s)*(s+q*t))/(1+s*t) := by
  apply (eq_div_iff h).mpr
  rw [← (transformed_pair hf hq t).1]; unfold phi
  field_simp [h]

theorem mobius (hf : x*sigma x y s = s*(1-x*s)) (hq : q*(1-x*s) = x*(s-(1-y)*x))
    (t : R) (h₁ : 1+s*t ≠ 0) (h₂ : 1-x*s ≠ 0) :
    omegaMap x y (phi s t) = phi s (q*t) := by
  have hden : 1-x*phi s t = ((1-x*s)*(1+s*(q*t)))/(1+s*t) := by
    apply (eq_div_iff h₁).mpr
    rw [← (transformed_pair hf hq t).2]; unfold phi
    field_simp [h₁]
  rw [omegaMap, transformed_num hf hq t h₁, hden, phi]
  field_simp [h₁,h₂]

theorem lambda_transform (hf : x*sigma x y s = s*(1-x*s))
    (hq : q*(1-x*s) = x*(s-(1-y)*x)) (t : R) (h₁ : 1+s*t ≠ 0) (h₂ : 1-x*s ≠ 0) :
    (1+s*t)*lambdaMap x y s (phi s t) = s+q*t := by
  rw [lambdaMap,transformed_num hf hq t h₁]
  field_simp [h₁,h₂]
  rw [mul_comm s x] at *
  exact mul_div_cancel_left₀ _ h₂

theorem kernel_transform (hf : x*sigma x y s = s*(1-x*s)) (t : R) (h : 1+s*t ≠ 0) :
    s*kernel x y (phi s t)*(1+s*t)^2 = x*t*(1-s^2)^2 := by
  rw [kernel_factor hf]; unfold phi; field_simp [h]; ring

theorem first_weight (hf : x*sigma x y s = s*(1-x*s)) (hq : q*(1-x*s) = x*(s-(1-y)*x))
    (h₂ : 1-x*s ≠ 0) (h₃ : 1-s^2 ≠ 0) :
    x*(y/(1-x*s))/(1-s^2) = (y*s/(1-s^2)^2)*(1-q) := by
  have h : s*(1-q)*(1-x*s) = x*(1-s^2) := by
    unfold sigma at hf; linear_combination -hf-s*hq
  field_simp [h₂,h₃]; linear_combination -y*h
end Field

section Weights
open DyckContraction
variable {R : Type*} [CommRing R]

def c (L s q : R) (i : ℕ) : R :=
  if i = 0 then 0 else if i = 1 then L*(1-q)
  else if i%2 = 0 then L*s^2*q^(i/2) else L*q^(i/2)
def edge (L s q : R) (i : ℕ) : R := if i = 0 then 0 else L*s*q^i
def diagonal (L s q : R) (i : ℕ) : R :=
  if i = 0 then L*(1+s^2*q-q) else L*(1+s^2*q)*q^i

theorem c_even (L s q : R) {j : ℕ} (h : 0 < j) : c L s q (2*j) = L*s^2*q^j := by
  simp [c, show 2*j ≠ 0 by omega, show 2*j ≠ 1 by omega]

theorem c_odd (L s q : R) {j : ℕ} (h : 0 < j) : c L s q (2*j+1) = L*q^j := by
  simp [c, h.ne', show (2*j+1)%2 = 1 by omega, show (2*j+1)/2 = j by omega]

theorem odd_diagonal (L s q : R) (i : ℕ) : oddA (c L s q) i = diagonal L s q i := by
  cases i with
  | zero => simp [oddA,diagonal,c]; ring
  | succ j =>
    rw [oddA,c_odd _ _ _ (by omega),show 2*(j+1)+2 = 2*(j+2) by omega,
      c_even _ _ _ (by omega)]
    simp [diagonal,pow_succ]; ring

theorem odd_edge (L s q : R) (i : ℕ) : oddB (c L s q) i = (edge L s q i)^2 := by
  cases i with
  | zero => simp [oddB,edge,c]
  | succ j =>
    rw [oddB,c_even _ _ _ (by omega),c_odd _ _ _ (by omega)]
    simp [edge]; ring

theorem original_bulk (L s q : R) (j : ℕ) : evenA (c L s q) (j+1) = L*(1+s^2)*q^(j+1) := by
  rw [evenA,show 2*j+2=2*(j+1) by omega,show 2*j+3=2*(j+1)+1 by omega,
    c_even _ _ _ (by omega),c_odd _ _ _ (by omega)]
  ring

theorem fixed_point_moment (L s q : R) (n : ℕ) :
    run (step (c L s q)) spike (2*(n+1)) 0 =
      L*(1-q)*run (sym (diagonal L s q) (edge L s q)) spike n 0 := by
  rw [shifted_moment, symmetric_return,funext (odd_diagonal L s q),funext (odd_edge L s q)]
  rfl

end Weights
end GapCoordinates
