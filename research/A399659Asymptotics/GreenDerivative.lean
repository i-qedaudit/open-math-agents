import GreenBounds

/-! The real derivative formulas for the analytic tail, outer denominator, and
change of variable appearing in the two-pole asymptotic. -/

namespace GreenDerivative

open GreenBounds

set_option maxHeartbeats 600000

theorem diag_hasDerivAt (j : ℕ) (x : ℝ) :
    HasDerivAt (diag realOps j) (ddiag realOps j x) x := by
  have hx := hasDerivAt_id x
  have h1 := (hasDerivAt_const x (1 : ℝ)).sub (hx.pow 2)
  have h2 := (hx.pow (2*j+1)).mul ((hasDerivAt_const x (1 : ℝ)).add (hx.pow 2))
  convert (h1.pow 2).sub h2 using 1
  all_goals first | rfl | (funext y; simp [diag, d, realOps]) | (simp [ddiag, realOps, pow_add]; ring)

theorem tail_hasDerivAt (j : ℕ) {f : ℝ → ℝ} {v x : ℝ} (hf : HasDerivAt f v x)
    (ha : den realOps j x (f x) ≠ 0) :
    HasDerivAt (fun s => (den realOps j s (f s))⁻¹)
      (dslope realOps j x (f x) v (den realOps j x (f x))⁻¹) x := by
  have h := (diag_hasDerivAt j x).sub (((hasDerivAt_id x).pow (4*j+6)).mul hf)
  have hn : (diag realOps j x - x^(4*j+6)*f x) ≠ 0 := ha
  apply (h.inv hn).congr_deriv
  simp [den, GreenBounds.dslope, realOps, div_eq_mul_inv, inv_pow]; ring_nf; simp

theorem outer_hasDerivAt {f : ℝ → ℝ} {v x : ℝ} (hf : HasDerivAt f v x) :
    HasDerivAt (fun s => outer realOps s (f s)) (douter realOps x (f x) v) x := by
  have hx := hasDerivAt_id x
  have h := (((hasDerivAt_const x (1:ℝ)).sub hx).sub (hx.pow 2)).sub ((hx.pow 6).mul hf)
  convert h using 1
  all_goals first | rfl | (funext y; simp [outer, realOps]) | (simp [douter, realOps]; ring)

theorem value_indep (s t a b : ℝ) (n : ℕ) :
    (realJet s t a n).value = (realJet s t b n).value := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [realJet, ih]

theorem jet_hasDerivAt {f : ℝ → ℝ} {v x : ℝ} (hf : HasDerivAt f v x) (n : ℕ)
    (hreg : (realJet x (f x) v n).regular) :
    HasDerivAt (fun s => (realJet s (f s) 0 n).value) (realJet x (f x) v n).slope x := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    have h := ih hreg.1
    have hz : den realOps (15-n) x (realJet x (f x) 0 n).value ≠ 0 := by
      rw [value_indep x (f x) 0 v n]; exact hreg.2
    have hnew := tail_hasDerivAt (15-n) h hz
    rw [value_indep x (f x) 0 v n] at hnew
    exact hnew

theorem denominator_hasDerivAt {f : ℝ → ℝ} {v x : ℝ} (hf : HasDerivAt f v x)
    (hreg : (realOuter x (f x) v).regular) :
    HasDerivAt (fun s => (realOuter s (f s) 0).value) (realOuter x (f x) v).slope x := by
  apply outer_hasDerivAt (jet_hasDerivAt hf 15 hreg) |>.congr_deriv
  rw [value_indep x (f x) 0 v 15]; rfl

theorem change_coordinate (s v : ℝ) (hs : 0 < s) (hv : v ≠ 0) :
    -(((1-s^2)/(1+s^2)^2)*(1-s^4))/((s/(1+s^2))*v) = amp realOps s v := by
  dsimp [amp, d, realOps]
  have hp : 0 < 1+s^2 := by positivity
  field_simp [hs.ne', hv, hp.ne']; ring

end GreenDerivative
