import EndpointAdmittance

/-! Exact energy and positive infinite continued fraction at the negative real argument. -/
namespace EndpointJacobi
open Finset Filter Real EndpointAdmittance EndpointNetwork
open scoped Topology

def mass (r : ℝ) := (1-r^2)^2
def boundary (r : ℝ) := (1-r^2)*(1+r)
def edge (r : ℝ) (i : ℕ) := r*(r^2)^(i+1)
def gauge (u : ℕ → ℝ) (i : ℕ) := (-1:ℝ)^i*u i

theorem diagonals (r : ℝ) (i : ℕ) :
    boundary r + edge r 0 = 1-r^2+r ∧
      mass r+edge r i+edge r (i+1) = (1-r^2)^2+r*(1+r^2)*(r^2)^(i+1) := by
  simp only [boundary,edge,mass,pow_succ]
  constructor <;> ring

theorem gauge_square (u : ℕ → ℝ) (i : ℕ) : (gauge u i)^2=(u i)^2 := by
  rw [gauge,mul_pow,← pow_mul,show i*2=2*i by omega,pow_mul]
  norm_num

theorem gauge_edge (u : ℕ → ℝ) (i : ℕ) : gauge u i*gauge u (i+1) = -(u i*u (i+1)) := by
  have sign : ((-1:ℝ)^i)^2 = 1 := by rw [← pow_mul,show i*2=2*i by omega,pow_mul]; norm_num
  simp only [gauge,pow_succ]
  linear_combination -(u i*u (i+1))*sign

/-- A finite leading section with its last outward edge grounded. -/
def raw (r : ℝ) (n : ℕ) (u : ℕ → ℝ) := (1-r^2+r)*(u 0)^2+
  (∑ i∈range n,((1-r^2)^2+r*(1+r^2)*(r^2)^(i+1))*(u (i+1))^2)+
  2*∑ i∈range n,edge r i*(u i*u (i+1))

theorem energy (r : ℝ) (n : ℕ) (u : ℕ → ℝ) :
    raw r n (gauge u) = boundary r*(u 0)^2 + mass r*(∑ i∈range n,(u (i+1))^2) +
      (∑ i∈range n,edge r i*(u (i+1)-u i)^2) + edge r n*(u n)^2 := by
  unfold raw
  simp only [gauge_square,gauge_edge,← (diagonals r 0).1,← (diagonals r _).2]
  induction n with
  | zero => simp; ring
  | succ n ih => simp only [sum_range_succ]; linear_combination ih

theorem mass_pos {r : ℝ} (hr : 0 < r) (lt : r < 1) : 0 < mass r := by
  apply sq_pos_of_pos
  nlinarith [mul_pos hr (sub_pos.mpr lt)]

theorem boundary_pos {r : ℝ} (hr : 0 < r) (lt : r < 1) : 0 < boundary r := by
  unfold boundary
  exact mul_pos (by nlinarith [mul_pos hr (sub_pos.mpr lt)]) (by linarith)

theorem edge_pos {r : ℝ} (hr : 0 < r) (i : ℕ) : 0 < edge r i := by unfold edge; positivity

theorem coercive {r : ℝ} (hr : 0 < r) (n : ℕ) (u : ℕ → ℝ) :
    min (boundary r) (mass r)*((u 0)^2+∑ i∈range n,(u (i+1))^2) ≤ raw r n (gauge u) := by
  rw [energy]
  have sqsum : 0 ≤ ∑ i∈range n,(u (i+1))^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have links : 0 ≤ ∑ i∈range n,edge r i*(u (i+1)-u i)^2 :=
    sum_nonneg (fun i _ => mul_nonneg (edge_pos hr i).le (sq_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left (boundary r) (mass r)) (sq_nonneg (u 0)),
    mul_le_mul_of_nonneg_right (min_le_right (boundary r) (mass r)) sqsum,
    mul_nonneg (edge_pos hr n).le (sq_nonneg (u n))]

theorem decay {r : ℝ} (hr : 0 < r) (lt : r < 1) : Tendsto (edge r) atTop (𝓝 0) := by
  have small : r^2 < 1 := by nlinarith [mul_pos hr (sub_pos.mpr lt)]
  have limit := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) small
  have eq : edge r = fun i => r*((r^2)^i*r^2) := by funext i; exact congrArg (r*·) (pow_succ _ i)
  rw [eq]
  simpa only [mul_zero,zero_mul] using (tendsto_const_nhds (x:=r)).mul (limit.mul_const (r^2))

noncomputable def root (r : ℝ) := boundary r+series (edge r 0) (lead (edge r) (mass r) 1)
noncomputable def value (r : ℝ) := (1-r^4)/root r

theorem regular {r : ℝ} (hr : 0 < r) (lt : r < 1) : 0 < root r ∧ 0 < value r := by
  have h := (enclose (edge r) (edge_pos hr) (mass_pos hr lt) 1 0).1
  change mass r ≤ lead (edge r) (mass r) 1 at h
  have p : 0 < root r := add_pos (boundary_pos hr lt) (positive (edge_pos hr 0) ((mass_pos hr lt).trans_le h))
  exact ⟨p,div_pos (sub_pos.mpr (pow_lt_one₀ hr.le lt (by decide))) p⟩

theorem exact_tail {r : ℝ} (hr : 0 < r) (lt : r < 1) (i : ℕ) :
    lead (edge r) (mass r) i = mass r+series (edge r i) (lead (edge r) (mass r) (i+1)) :=
  recursion (edge r) (edge_pos hr) (mass_pos hr lt) (decay hr lt) i

end EndpointJacobi
