import Mathlib

/-!
# Integral constraints on equal shifted-square ratios

A gap starts at `p` and has length `h`, so the next endpoint is `p+h`.
The common shift in the squares is `k`.
-/

namespace PrimeRatios

def Cross (p h q H k : ℤ) : Prop :=
  (k+(p+h)^2)*(k+q^2) = (k+(q+H)^2)*(k+p^2)

structure Collision where
  p : ℤ
  h : ℤ
  q : ℤ
  H : ℤ
  k : ℤ
  hp : 2 ≤ p
  hh : 0 < h
  hq : p+h ≤ q
  hH : 0 < H
  lower : -2*p < k
  upper : k ≤ 2*p
  cross : Cross p h q H k

namespace Collision

variable (z : Collision)

def det : ℤ := z.H*z.p-z.h*z.q
def denom : ℤ := z.H*(2*z.q+z.H)-z.h*(2*z.p+z.h)
def total : ℤ := 2*z.p*z.q+z.h*z.q+z.H*z.p

theorem q_gt : z.p < z.q := by have := z.hq; have := z.hh; omega

theorem denom_pos : 0 < z.denom := by
  have ep := z.cross
  unfold Cross at ep
  have he : (z.k+z.p^2)*z.denom = z.h*(2*z.p+z.h)*(z.q^2-z.p^2) := by
    unfold denom
    linear_combination -ep
  have hp := z.hp
  have hh := z.hh
  have hq := z.q_gt
  have hd : 0 < z.k+z.p^2 := by nlinarith [z.lower, mul_nonneg (by omega : 0 ≤ z.p) (by omega : 0 ≤ z.p-2)]
  have hs : 0 < z.q^2-z.p^2 := by nlinarith [mul_pos (sub_pos.mpr hq) (by omega : 0 < z.q+z.p)]
  exact pos_of_mul_pos_right (he ▸ (by positivity : 0 < z.h*(2*z.p+z.h)*(z.q^2-z.p^2))) hd.le

theorem total_pos : 0 < z.total := by
  have hp : 0 < z.p := by have := z.hp; omega
  have hq := hp.trans z.q_gt
  have := z.hh; have := z.hH
  unfold total
  positivity

theorem cross_det : z.k*z.denom = -z.det*z.total := by
  have he := z.cross
  unfold Cross at he
  unfold denom det total
  linear_combination -he

private theorem slight (z : Collision) : z.p*z.denom < z.H*z.total := by
  have h : z.H*z.total-z.p*z.denom = z.h*(z.H*z.q+2*z.p^2+z.h*z.p) := by
    unfold denom total; ring
  have hp : 0 < z.p := by have := z.hp; omega
  have hq := hp.trans z.q_gt
  have := z.hh; have := z.hH
  have : 0 < z.h*(z.H*z.q+2*z.p^2+z.h*z.p) := by positivity
  omega

theorem det_bound : |z.det| < 2*z.H := by
  have ha := congrArg abs z.cross_det
  simp only [abs_mul, abs_neg, abs_of_pos z.denom_pos, abs_of_pos z.total_pos] at ha
  have hk : |z.k| ≤ 2*z.p := abs_le.mpr ⟨by have := z.lower; omega, z.upper⟩
  have hb : |z.det| * z.total < (2*z.H)*z.total := by
    calc |z.det| * z.total = |z.k| * z.denom := ha.symm
      _ ≤ (2*z.p)*z.denom := mul_le_mul_of_nonneg_right hk z.denom_pos.le
      _ < (2*z.H)*z.total := by nlinarith only [z.slight]
  exact lt_of_mul_lt_mul_right hb z.total_pos.le

theorem det_shift_bound (hk : z.k ≠ 0) : |z.det| * z.p < |z.k| * z.H := by
  have ha := congrArg abs z.cross_det
  simp only [abs_mul, abs_neg, abs_of_pos z.denom_pos, abs_of_pos z.total_pos] at ha
  have hb : (|z.det| * z.p)*z.total < (|z.k| * z.H)*z.total := by
    calc (|z.det| * z.p)*z.total = |z.k| * (z.p*z.denom) := by
           calc _ = (|z.det| * z.total)*z.p := by ring
             _ = _ := by rw [← ha]; ring
      _ < |z.k| * (z.H*z.total) := mul_lt_mul_of_pos_left z.slight (abs_pos.mpr hk)
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right hb z.total_pos.le

theorem gap_increases (hH : 2 ≤ z.H) : z.h < z.H := by
  by_contra! h
  have hp := z.hp
  have hh := z.hh
  have hq := z.hq
  have ha := (abs_lt.mp z.det_bound).1
  unfold det at ha
  nlinarith [mul_nonneg (by omega : 0 ≤ z.h-z.H) (by omega : 0 ≤ z.p),
    mul_nonneg hh.le (by omega : 0 ≤ z.q-z.p-z.h),
    mul_nonneg hh.le (by omega : 0 ≤ z.h-2)]

end Collision

/-- Half gaps are `g*u` and `g*v`. Any positive common divisor can be used. -/
structure OddGaps (z : Collision) where
  g : ℤ
  u : ℤ
  v : ℤ
  hg : 0 < g
  hu : 0 < u
  hv : 0 < v
  first : z.h = 2*g*u
  second : z.H = 2*g*v

namespace OddGaps

variable {z : Collision} (f : OddGaps z)

def a := z.p+f.g*f.u
def b := z.q+f.g*f.v
def d := f.v*z.p-f.u*z.q
def s := f.v*f.b-f.u*f.a
def C := f.v^2-f.u^2

theorem order : f.u < f.v := by
  have hH : 2 ≤ z.H := by rw [f.second]; have := f.hg; have := f.hv; nlinarith [Int.add_one_le_of_lt (mul_pos f.hg f.hv)]
  have h := z.gap_increases hH
  rw [f.first, f.second] at h
  exact lt_of_mul_lt_mul_left h (by have := f.hg; positivity)

theorem s_pos : 0 < f.s := by
  have h : z.denom = 4*f.g*f.s := by unfold Collision.denom s a b; rw [f.first, f.second]; ring
  have hpos := z.denom_pos
  rw [h] at hpos
  exact pos_of_mul_pos_right hpos (by have := f.hg; positivity)

theorem C_pos : 0 < f.C := by
  have h := f.order; have := f.hu
  unfold C
  nlinarith [mul_pos (sub_pos.mpr h) (by omega : 0 < f.v+f.u)]

theorem d_bound : |f.d| < 2*f.v := by
  have h : z.det = 2*f.g*f.d := by unfold Collision.det d; rw [f.first,f.second]; ring
  have hd := z.det_bound
  rw [h, f.second, abs_mul, abs_of_pos (by have := f.hg; positivity : 0 < 2*f.g)] at hd
  apply lt_of_mul_lt_mul_left (a := 2*f.g)
  · nlinarith only [hd]
  · have := f.hg; positivity

theorem d_ne (h : z.det ≠ 0) : f.d ≠ 0 := by
  intro he
  apply h
  calc z.det = 2*f.g*f.d := by unfold Collision.det d; rw [f.first, f.second]; ring
    _ = 0 := by rw [he,mul_zero]

theorem linear_a : f.C*f.a = f.v*f.d+f.u*f.s := by simp only [C, s, a, b, d]; ring
theorem linear_b : f.C*f.b = f.u*f.d+f.v*f.s := by simp only [C, s, a, b, d]; ring

theorem shift_eq : z.k*f.s = -f.d*(f.a*f.b-f.g^2*f.u*f.v) := by
  have he := z.cross_det
  unfold Collision.denom Collision.det Collision.total at he
  rw [f.first, f.second] at he
  have hr : (4*f.g)*(z.k*f.s + f.d*(f.a*f.b-f.g^2*f.u*f.v)) = 0 := by
    unfold s d a b
    linear_combination he
  have hg : 4*f.g ≠ 0 := by have := f.hg; positivity
  have := (mul_eq_zero.mp hr).resolve_left hg
  linarith

/-- Clearing the linear denominator provides a divisor of a quantity
depending only on the gap parameters and the small determinant. -/
theorem resultant :
    f.s*(f.C^2*z.k+f.u*f.v*f.d*f.s+(f.u^2+f.v^2)*f.d^2) =
      f.u*f.v*f.d*(f.g^2*f.C^2-f.d^2) := by
  have he := f.shift_eq
  unfold C s d a b at *
  linear_combination (f.v^2-f.u^2)^2 * he

theorem divides : f.s ∣ f.u*f.v*f.d*(f.g^2*f.C^2-f.d^2) :=
  ⟨_, f.resultant.symm⟩

private theorem resonant_plus (he : f.d = f.g*f.C) :
    z.k = -f.g*f.v*z.p-f.g^2*f.u*(f.u+f.v) := by
  have hr := f.resultant
  rw [he] at hr
  have hzero : f.s*(f.C^2*z.k+f.u*f.v*(f.g*f.C)*f.s+
      (f.u^2+f.v^2)*(f.g*f.C)^2) = 0 := by
    rw [hr]; ring
  have hz := (mul_eq_zero.mp hzero).resolve_left f.s_pos.ne'
  have ha := f.linear_a
  rw [he] at ha
  have hz' : f.C^2*(z.k-(-f.g*f.v*z.p-f.g^2*f.u*(f.u+f.v))) = 0 := by
    unfold a at ha
    linear_combination hz + f.g*f.v*f.C*ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left (pow_ne_zero 2 f.C_pos.ne'))

private theorem resonant_minus (he : f.d = -(f.g*f.C)) :
    z.k = f.g*f.v*z.p+f.g^2*f.u*(f.v-f.u) := by
  have hr := f.resultant
  rw [he] at hr
  have hzero : f.s*(f.C^2*z.k+f.u*f.v*(-(f.g*f.C))*f.s+
      (f.u^2+f.v^2)*(-(f.g*f.C))^2) = 0 := by
    rw [hr]; ring
  have hz := (mul_eq_zero.mp hzero).resolve_left f.s_pos.ne'
  have ha := f.linear_a
  rw [he] at ha
  have hz' : f.C^2*(z.k-(f.g*f.v*z.p+f.g^2*f.u*(f.v-f.u))) = 0 := by
    unfold a at ha
    linear_combination hz - f.g*f.v*f.C*ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left (pow_ne_zero 2 f.C_pos.ne'))

theorem strict_d : |f.d| < f.g*f.C := by
  have hu := f.hu; have hv := f.hv; have hg := f.hg; have hc := f.C_pos
  have huv := f.order
  have hb := f.d_bound
  have hsize : 2*f.v-1 ≤ f.C := by
    unfold C
    nlinarith [mul_nonneg (by omega : 0 ≤ f.v-1-f.u) (by omega : 0 ≤ f.v-1+f.u)]
  have hgC : f.C ≤ f.g*f.C := by nlinarith [mul_nonneg (by omega : 0 ≤ f.g-1) hc.le]
  have hgV : 2 ≤ f.g*f.v := by nlinarith [mul_nonneg (by omega : 0 ≤ f.g-1) hv.le]
  have hP := z.hp
  have hbP : 2*z.p ≤ f.g*f.v*z.p := by nlinarith [mul_nonneg (by omega : 0 ≤ f.g*f.v-2) (by omega : 0 ≤ z.p)]
  by_contra! hn
  have he : |f.d| = f.g*f.C := by omega
  rcases (abs_eq (mul_pos hg hc).le).mp he with hx | hx
  · have hk := f.resonant_plus hx
    have htail : 0 < f.g^2*f.u*(f.u+f.v) := by positivity
    nlinarith only [hk, z.lower, htail, hbP]
  · have hk := f.resonant_minus hx
    have htail : 0 < f.g^2*f.u*(f.v-f.u) := mul_pos (by positivity) (sub_pos.mpr huv)
    nlinarith only [hk, z.upper, htail, hbP]

end OddGaps
end PrimeRatios
