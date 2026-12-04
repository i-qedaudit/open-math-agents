import EndpointJacobi

/-! Symmetric boundary normalization and explicit hyperbolic Taylor estimates. -/
namespace EndpointParameters
open Real Finset EndpointJacobi
noncomputable section

def size (h : ℝ) := exp (-h/2)
def location (r : ℝ) := -r/(1+r^2)
def chord (h : ℝ) := 1-(cosh (h/2))⁻¹
def sinc (h : ℝ) := sinh h/h
def sigma (h : ℝ) := (sinc (h/2))^2
def numerator (h : ℝ) := 2*sinc h
def outer (h : ℝ) := sinc h+sinc (h/2)
def green (h E : ℝ) := numerator h/(outer h+E)

theorem physical (h : ℝ) : 1+2*location (size h) = chord h := by
  have pos := exp_pos (h/2)
  simp only [size,location,chord,cosh_eq,neg_div,exp_neg]
  field_simp
  ring

theorem edge_normalized (h : ℝ) (j : ℕ) :
    exp h*edge (size h) j = exp (-(j*h+h/2)) := by
  simp only [edge,size,← exp_nat_mul,← exp_add]
  congr 1
  push_cast
  ring

theorem normalization {h : ℝ} (hh : 0 < h) :
    exp h*(1-(size h)^4)/h=numerator h ∧
    exp h*mass (size h)/h^2=sigma h ∧
    exp h*boundary (size h)/h-sigma h*h/2=outer h := by
  let z := exp (h/2)
  have a : 0 < z := exp_pos _
  have pos : exp h = z^2 := by rw [← exp_nat_mul]; congr 1; norm_num; ring
  have inv : size h=z⁻¹ := by rw [size,neg_div,exp_neg]
  have minus : exp (-h)=(z^2)⁻¹ := by rw [exp_neg,pos]
  simp only [mass,boundary,numerator,sigma,outer,sinc,sinh_eq,pos,inv,minus,exp_neg (h/2)]
  change _ = 2*((z^2-(z^2)⁻¹)/2/h) ∧ _ = ((z-z⁻¹)/2/(h/2))^2 ∧
    _-((z-z⁻¹)/2/(h/2))^2*h/2 = (z^2-(z^2)⁻¹)/2/h+(z-z⁻¹)/2/(h/2)
  constructor
  · field_simp
  constructor <;> field_simp
  ring

private def poly (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24

private theorem exp_bound {x : ℝ} (hx : |x| ≤ 1) : |exp x-poly x| ≤ |x|^5/100 := by
  have h := Real.exp_bound (n:=5) hx (by decide)
  have eq : (∑ m∈range 5,x^m/(m.factorial:ℝ))=poly x := by
    norm_num [sum_range_succ,Nat.factorial,poly]
  rw [eq] at h
  exact h.trans_eq (by norm_num [Nat.factorial]; ring)

private theorem functions {t : ℝ} (ht : 0 ≤ t) (cap : t ≤ 1) :
    |sinh t-(t+t^3/6)| ≤ t^5/100 ∧
    |cosh t-(1+t^2/2+t^4/24)| ≤ t^5/100 := by
  have a := exp_bound (x:=t) (by simpa [abs_of_nonneg ht] using cap)
  have b := exp_bound (x:=-t) (by simpa [abs_of_nonneg ht] using cap)
  rw [abs_of_nonneg ht,abs_le] at a
  rw [abs_neg,abs_of_nonneg ht,abs_le] at b
  simp only [sinh_eq,cosh_eq,poly,abs_le] at *
  constructor <;> constructor <;> linarith

theorem sinc_error {t : ℝ} (ht : 0 < t) (cap : t ≤ 1) :
    |sinc t-(1+t^2/6)| ≤ t^4/100 := by
  have e := (functions ht.le cap).1
  have eq : sinc t-(1+t^2/6)=(sinh t-(t+t^3/6))/t := by unfold sinc; field_simp
  rw [eq,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  exact e.trans_eq (by ring)

theorem sinc_pos {t : ℝ} (ht : 0 < t) : 1 ≤ sinc t := by
  apply (le_div_iff₀ ht).mpr
  simpa using Real.self_le_sinh_iff.mpr ht.le

theorem uniform_bounds {h : ℝ} (hh : 0 < h) (cap : h ≤ 1) :
    |numerator h-(2+h^2/3)| ≤ h^4 ∧
    |outer h-(2+5*h^2/24)| ≤ h^4 ∧ 2 ≤ outer h := by
  have a := abs_le.mp (sinc_error hh cap)
  have b := abs_le.mp (sinc_error (half_pos hh) (by linarith))
  simp only [numerator,outer,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> nlinarith [sq_nonneg (h^2),sinc_pos hh,sinc_pos (half_pos hh)]

theorem mass_error {h : ℝ} (hh : 0 < h) (cap : h ≤ 1) :
    1 ≤ sigma h ∧ |sigma h-1| ≤ h^2 ∧ |2*cosh (h/2)-2-h^2/4| ≤ h^4 := by
  let t := h/2
  have hp : 0 < t := half_pos hh
  have ht : t ≤ 1 := by dsimp [t]; linarith
  have c := sinc_pos hp
  have e := abs_le.mp (sinc_error hp ht)
  have t4 : t^4 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (pow_le_one₀ hp.le ht (n:=2)))]
  have t5 : t^5 ≤ t^4 := by nlinarith [mul_nonneg (pow_nonneg hp.le 4) (sub_nonneg.mpr ht)]
  have upper : sinc t-1 ≤ t^2 := by linarith [e.2]
  have top : sinc t ≤ 2 := by linarith [pow_le_one₀ hp.le ht (n:=2)]
  have coss := abs_le.mp (functions hp.le ht).2
  change 1 ≤ (sinc t)^2 ∧ |(sinc t)^2-1| ≤ h^2 ∧ |2*cosh t-2-h^2/4| ≤ h^4
  have rel : h=2*t := by dsimp [t]; ring
  rw [rel]
  have lo : 1 ≤ (sinc t)^2 := by nlinarith [sq_nonneg (sinc t-1)]
  rw [abs_of_nonneg (sub_nonneg.mpr lo),abs_le]
  exact ⟨lo,by nlinarith [mul_le_mul upper (show sinc t+1 ≤ 3 by linarith) (by linarith) (sq_nonneg t)],by constructor <;> nlinarith [pow_nonneg hp.le 4]⟩

theorem sigma_correction {h : ℝ} (hh : 0 < h) (cap : h ≤ 1) : |sigma h-1-h^2/12| ≤ h^4 := by
  let t := h/2
  have hp : 0 < t := half_pos hh
  have ht : t ≤ 1 := by dsimp [t]; linarith
  have t2 := pow_le_one₀ hp.le ht (n:=2)
  have t4 := pow_le_one₀ hp.le ht (n:=4)
  have e := sinc_error hp ht
  have u := abs_le.mp e
  have bound : |sinc t+(1+t^2/6)| ≤ 4 := by
    rw [abs_of_nonneg (by linarith [sinc_pos hp,sq_nonneg t])]
    linarith [u.2]
  have idn : sigma h-1-h^2/12 = (sinc t-(1+t^2/6))*(sinc t+(1+t^2/6))+t^4/36 := by
    change (sinc t)^2-1-h^2/12=_
    rw [show h=2*t by dsimp [t]; ring]
    ring
  rw [idn]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^4/36)]
  have err := mul_le_mul e bound (abs_nonneg _) (by positivity)
  rw [show h=2*t by dsimp [t]; ring]
  nlinarith [pow_nonneg hp.le 4]

theorem chord_bounds {h : ℝ} (hh : 0 < h) (cap : h ≤ 1) :
    0 < chord h ∧ h^2 ≤ 16*chord h ∧ |chord h-h^2/8| ≤ h^4 := by
  let t := h/2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have t1 : t ≤ 1 := by dsimp [t]; linarith
  have e := abs_le.mp (functions ht t1).2
  have p2 : t^2 ≤ 1 := pow_le_one₀ ht t1
  have p4 : t^4 ≤ 1 := pow_le_one₀ ht t1
  have p5 : t^5 ≤ t^4 := by nlinarith [mul_nonneg (pow_nonneg ht 4) (sub_nonneg.mpr t1)]
  have c1 : 1+t^2/2 ≤ cosh t := by nlinarith [pow_nonneg ht 4]
  have c2 : cosh t ≤ 2 := by nlinarith
  have tail : cosh t-(1+t^2/2) ≤ t^4 := by nlinarith [pow_nonneg ht 4]
  have c3 : cosh t-1 ≤ 2*t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr p2)]
  have cp := cosh_pos t
  have ct : chord h*cosh t = cosh t-1 := by change (1-(cosh t)⁻¹)*cosh t = _; field_simp
  have ch : 0 < chord h := by
    apply pos_of_mul_pos_left (b:=cosh t) _ cp.le
    rw [ct]
    have pt : 0 < t := half_pos hh
    nlinarith [sq_pos_of_pos pt]
  have hc : h=2*t := by dsimp [t]; ring
  refine ⟨ch,?_,?_⟩
  · nlinarith [mul_nonneg ch.le (sub_nonneg.mpr c2)]
  · rw [abs_le,show h^2=4*t^2 by rw [hc]; ring,show h^4=16*t^4 by rw [hc]; ring]
    constructor
    · apply le_of_mul_le_mul_right (a:=cosh t) _ cp
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 2*t^2-(cosh t-1) by linarith),
        mul_nonneg (pow_nonneg ht 4) (show 0 ≤ cosh t-1 by linarith)]
    · apply le_of_mul_le_mul_right (a:=cosh t) _ cp
      nlinarith [mul_nonneg (pow_nonneg ht 4) (show 0 ≤ cosh t-1 by linarith),
        mul_nonneg (sq_nonneg t) (show 0 ≤ cosh t-1 by linarith)]

end
end EndpointParameters
