import EndpointDiscrete
import EndpointSampling

/-! The boundary current of any decaying trial solution, with an absolute residual bound. -/
namespace EdgeWronskian
open EndpointGreen EndpointAdmittance EndpointNetwork EndpointVariational Filter Finset Real
open scoped Topology
noncomputable section

private theorem tail {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {m : ℝ} (hm : 0 < m) (i : ℕ) :
    0 < lead a m i := hm.trans_le (enclose a ha hm i 0).1

theorem ground_range {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {m : ℝ} (hm : 0 < m) (i : ℕ) :
    0 ≤ ground a m i ∧ ground a m i ≤ 1 := by
  induction i with
  | zero => simp [ground]
  | succ i ih =>
    have p := tail ha hm (i+1)
    have den := add_pos (ha i) p
    have hi : a i/(a i+lead a m (i+1)) ≤ 1 := (div_le_one den).mpr (by linarith)
    rw [ground]
    exact ⟨mul_nonneg (div_pos (ha i) den).le ih.1,(mul_le_mul hi ih.2 ih.1 zero_le_one).trans_eq (one_mul _)⟩

theorem currents {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {m : ℝ} (hm : 0 < m) (i : ℕ) :
    a i*(ground a m i-ground a m (i+1))=lead a m (i+1)*ground a m (i+1) ∧
    a i*(ground a m i-ground a m (i+1))=outgoing a m i*ground a m i := by
  have den := (add_pos (ha i) (tail ha hm (i+1))).ne'
  rw [ground]
  unfold outgoing series
  constructor <;> field_simp <;> ring

theorem harmonic {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {m : ℝ} (hm : 0 < m)
    (dec : Tendsto a atTop (𝓝 0)) (i : ℕ) : EndpointVariational.residual a m (ground a m) i=0 := by
  have h : lead a m (i+1)=m+outgoing a m (i+1) := recursion a ha hm dec _
  unfold EndpointVariational.residual EndpointVariational.diff
  linear_combination -(currents ha hm i).1+(currents ha hm (i+1)).2-(ground a m (i+1))*h

def cross (a u g : ℕ → ℝ) (i : ℕ) := a i*(u (i+1)*g i-u i*g (i+1))

theorem summation (a u g : ℕ → ℝ) (m : ℝ) (n : ℕ) :
    (∑ j∈range n,(g (j+1)*EndpointVariational.residual a m u j-u (j+1)*EndpointVariational.residual a m g j)) =
      cross a u g 0-cross a u g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold cross EndpointVariational.residual EndpointVariational.diff
    ring

theorem current_error {a u : ℕ → ℝ} {m c A S : ℝ} (ha : ∀ i, 0 < a i) (hm : 0 < m)
    (cap : ∀ i, a i ≤ A) (dec : Tendsto a atTop (𝓝 0)) (small : Tendsto u atTop (𝓝 0))
    (estimate : ∀ n, (∑ j∈range n,|EndpointVariational.residual a m u j|) ≤ S) :
    |minimum a m c*u 0-(c*u 0-a 0*(u 1-u 0))| ≤ S := by
  let g := ground a m
  have bound (n : ℕ) : |cross a u g 0-cross a u g n| ≤ S := by
    rw [← summation a u g m n]
    simp only [g,harmonic ha hm dec,mul_zero,sub_zero]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun j _ => ?_)).trans (estimate n)
    rw [abs_mul,abs_of_nonneg (ground_range ha hm (j+1)).1]
    exact (mul_le_mul_of_nonneg_right (ground_range ha hm (j+1)).2 (abs_nonneg _)).trans_eq (one_mul _)
  have gs := EndpointVariational.vanishes (ground_summable ha hm cap)
  have shift : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have lim : Tendsto (cross a u g) atTop (𝓝 0) := by
    change Tendsto (fun j => a j*(u (j+1)*ground a m j-u j*ground a m (j+1))) atTop (𝓝 0)
    simpa only [mul_zero,sub_zero,Function.comp_apply] using dec.mul (((small.comp shift).mul gs).sub (small.mul (gs.comp shift)))
  have ans := le_of_tendsto' ((lim.const_sub (cross a u g 0)).abs) bound
  rw [sub_zero] at ans
  rw [minimum_eq ha hm cap dec]
  have h := (currents ha hm 0).2
  change a 0*(1-g 1)=outgoing a m 0*1 at h
  have idn : (c+outgoing a m 0)*u 0-(c*u 0-a 0*(u 1-u 0))=cross a u g 0 := by
    change _=a 0*(u 1*1-u 0*g 1)
    linear_combination -(u 0)*h
  rwa [idn]

end
end EdgeWronskian
