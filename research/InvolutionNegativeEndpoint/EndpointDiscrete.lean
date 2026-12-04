import EndpointGreen
import EndpointExpansion

/-! Exact equality between the continued-fraction value and the normalized infinite Dirichlet minimum. -/
namespace EndpointDiscrete
open EndpointNetwork EndpointAdmittance EndpointJacobi EndpointParameters EndpointGreen
open EndpointExpansion EndpointVariational Filter Real
open scoped Topology
noncomputable section

private theorem series_scale {k : ℝ} (hk : 0 < k) (b y : ℝ) :
    series (k*b) (k*y) = k*series b y := by
  unfold series
  rw [← mul_add,show k*b*(k*y)=k*(k*(b*y)) by ring,mul_div_mul_left _ _ hk.ne',mul_div_assoc]

theorem shunt_scale {k : ℝ} (hk : 0 < k) (b : ℕ → ℝ) (d : ℝ) (i n : ℕ) (y : ℝ) :
    shunt (fun j => k*b j) (k*d) i n (k*y) = k*shunt b d i n y := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [shunt,shunt,ih,series_scale hk,mul_add]

theorem lead_scale {k d : ℝ} {b : ℕ → ℝ} (hk : 0 < k) (hd : 0 < d) (hb : ∀ j, 0 < b j)
    (dec : Tendsto b atTop (𝓝 0)) (i : ℕ) :
    lead (fun j => k*b j) (k*d) i = k*lead b d i := by
  have lim := (converges b hb hd dec i).const_mul k
  apply tendsto_nhds_unique (converges _ (fun j => mul_pos hk (hb j)) (mul_pos hk hd)
    (by simpa using dec.const_mul k) i)
  simpa only [shunt_scale hk] using lim

def scale (h : ℝ) := exp h/h
def weight (h : ℝ) (j : ℕ) := scale h*edge (size h) j
def interior (h : ℝ) := scale h*mass (size h)
def capacity (h : ℝ) := minimum (weight h) (interior h) (interior h/2)

theorem mesh_parameters {h : ℝ} (hh : 0 < h) :
    0 < size h ∧ size h < 1 ∧ 0 < scale h := by
  exact ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith),div_pos (exp_pos _) hh⟩

theorem coefficients {h : ℝ} (hh : 0 < h) (j : ℕ) :
    weight h j = exp (-(j*h+h/2))/h ∧ interior h = sigma h*h := by
  have key := (normalization hh).2.1
  constructor
  · rw [weight,scale,← edge_normalized]
    ring
  · rw [interior,scale,← key]
    field_simp

theorem weight_bounds {h : ℝ} (hh : 0 < h) :
    (∀ j, 0 < weight h j) ∧ (∀ j, weight h j ≤ 1/h) ∧ Tendsto (weight h) atTop (𝓝 0) := by
  obtain ⟨r0,r1,k0⟩ := mesh_parameters hh
  refine ⟨fun j => mul_pos k0 (edge_pos r0 j),?_,?_⟩
  · intro j
    rw [(coefficients hh j).1]
    have z : 0 ≤ (j:ℝ)*h := by positivity
    exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by linarith)) hh.le
  · change Tendsto (fun j => scale h*edge (size h) j) atTop (𝓝 0)
    simpa using (EndpointJacobi.decay r0 r1).const_mul (scale h)

theorem capacity_eq {h : ℝ} (hh : 0 < h) :
    capacity h = interior h/2+scale h*outgoing (edge (size h)) (mass (size h)) 0 := by
  obtain ⟨r0,r1,k0⟩ := mesh_parameters hh
  obtain ⟨bp,cap,dec⟩ := weight_bounds hh
  have d0 := mass_pos r0 r1
  have ip : 0 < interior h := mul_pos k0 d0
  rw [capacity,minimum_eq bp ip cap dec]
  unfold outgoing
  change _+series (scale h*edge (size h) 0) (lead (fun j => scale h*edge (size h) j) (scale h*mass (size h)) 1)=_
  rw [lead_scale k0 d0 (edge_pos r0) (EndpointJacobi.decay r0 r1),series_scale k0]

theorem capacity_pos {h : ℝ} (hh : 0 < h) : 0 < capacity h := by
  obtain ⟨r0,r1,k0⟩ := mesh_parameters hh
  have m := mass_pos r0 r1
  have lower := (enclose (edge (size h)) (edge_pos r0) m 1 0).1
  rw [capacity_eq hh]
  exact add_pos (half_pos (mul_pos k0 m)) (mul_pos k0 (positive (edge_pos r0 0) (m.trans_le lower)))

theorem fraction_eq {h : ℝ} (hh : 0 < h) : value (size h)=green h (capacity h) := by
  obtain ⟨_,_,k0⟩ := mesh_parameters hh
  rcases normalization hh with ⟨n,_,base⟩
  have top : numerator h=scale h*(1-(size h)^4) := by rw [← n,scale]; ring
  have bottom : outer h+capacity h=scale h*root (size h) := by
    rw [capacity_eq hh,← base,(coefficients hh 0).2]
    unfold root outgoing scale
    ring
  rw [value,green,top,bottom,mul_div_mul_left _ _ k0.ne']

theorem normalized_bound {h K : ℝ} (hh : 0 < h) (cap : h ≤ 1) (cost : 0 ≤ K)
    (estimate : |capacity h-(EndpointProfile.constant+energyCoefficient*h^2)| ≤ K*h^4) :
    |value (size h)-limitValue-linearCoefficient*(1+2*location (size h))| ≤
       256*(2*K+12)*(1+2*location (size h))^2 := by
  rw [fraction_eq hh,physical]
  exact endpoint_bound hh cap (capacity_pos hh).le cost estimate

end
end EndpointDiscrete
