import EndpointVariational
import EndpointAdmittance

/-! Exact factorization and attainment of the infinite-network Dirichlet minimum. -/
namespace EndpointGreen
open EndpointNetwork EndpointAdmittance EndpointVariational Finset Filter Real
open scoped Topology
noncomputable section

def outgoing (a : ℕ → ℝ) (d : ℝ) (i : ℕ) := series (a i) (lead a d (i+1))
def ground (a : ℕ → ℝ) (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => a n/(a n+lead a d (n+1))*ground a d n

private theorem tail_lead {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {d : ℝ} (hd : 0 < d) (i : ℕ) :
    d ≤ lead a d i := (enclose a ha hd i 0).1

theorem factorization {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {d : ℝ} (hd : 0 < d)
    (dec : Tendsto a atTop (𝓝 0)) (u : ℕ → ℝ) (n : ℕ) :
    (∑ j∈range n,cell a d u j)+outgoing a d n*(u n)^2 =
      outgoing a d 0*(u 0)^2+
        ∑ j∈range n,(a j+lead a d (j+1))*(u (j+1)-a j*u j/(a j+lead a d (j+1)))^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    have pos := hd.trans_le (tail_lead ha hd (n+1))
    have h := split (ha n) pos (u n) (u (n+1))
    change _ = outgoing a d n*(u n)^2+_ at h
    have tailEq : lead a d (n+1) = d+outgoing a d (n+1) := recursion a ha hd dec _
    rw [show cell a d u n=a n*(u (n+1)-u n)^2+d*(u (n+1))^2 by rfl]
    linear_combination ih+h-(u (n+1))^2*tailEq

theorem ground_summable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {d A : ℝ} (hd : 0 < d)
    (cap : ∀ i, a i ≤ A) : SquareSummable (ground a d) := by
  have Ap := (ha 0).trans_le (cap 0)
  let r := A/(A+d)
  have rp : 0 < r := div_pos Ap (add_pos Ap hd)
  have r1 : r < 1 := (div_lt_one (add_pos Ap hd)).mpr (by linarith)
  have control (n : ℕ) : 0 ≤ ground a d n ∧ ground a d n ≤ r^n := by
    induction n with
    | zero => simp [ground]
    | succ n ih =>
      have Y := tail_lead ha hd (n+1)
      have den := add_pos (ha n) (hd.trans_le Y)
      have pos := div_pos (ha n) den
      have ratio : a n/(a n+lead a d (n+1)) ≤ r := by
        apply (div_le_div_iff₀ den (add_pos Ap hd)).mpr
        nlinarith [mul_le_mul_of_nonneg_right (cap n) hd.le,mul_le_mul_of_nonneg_left Y Ap.le]
      rw [ground,pow_succ,mul_comm (r^n)]
      exact ⟨mul_nonneg pos.le ih.1,mul_le_mul ratio ih.2 ih.1 rp.le⟩
  have small : r^2 < 1 := pow_lt_one₀ rp.le r1 (by decide)
  apply Summable.of_nonneg_of_le (fun j => sq_nonneg (ground a d j))
    (fun j => show (ground a d j)^2 ≤ (r^2)^j from
      (pow_le_pow_left₀ (control j).1 (control j).2 2).trans_eq (by rw [← pow_mul,← pow_mul,Nat.mul_comm]))
    (summable_geometric_of_lt_one (sq_nonneg r) small)

private theorem section_limit {a u : ℕ → ℝ} (ha : ∀ i, 0 < a i) {d A : ℝ} (hd : 0 < d)
    (cap : ∀ i, a i ≤ A) (dec : Tendsto a atTop (𝓝 0)) (hu : SquareSummable u) :
    Tendsto (fun n => (∑ j∈range n,cell a d u j)+outgoing a d n*(u n)^2) atTop (𝓝 (∑' j,cell a d u j)) := by
  have small : Tendsto (outgoing a d) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds dec
    · intro i; exact (positive (ha i) (hd.trans_le (tail_lead ha hd (i+1)))).le
    · intro i; exact (bounded (ha i) (hd.trans_le (tail_lead ha hd (i+1)))).le
  simpa only [zero_mul,add_zero] using ((cell_summable (fun i => (ha i).le) cap hu).hasSum.tendsto_sum_nat).add
    (small.mul ((vanishes hu).pow 2))

theorem minimum_eq {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {d c A : ℝ} (hd : 0 < d)
    (cap : ∀ i, a i ≤ A) (dec : Tendsto a atTop (𝓝 0)) :
    minimum a d c = c+outgoing a d 0 := by
  let values := {v : ℝ | ∃ y : ℕ → ℝ, SquareSummable y ∧ y 0=1 ∧ energy a d c y=v}
  have attained : c+outgoing a d 0 ∈ values := by
    let g := ground a d
    refine ⟨g,ground_summable ha hd cap,rfl,?_⟩
    have eq (n : ℕ) : (∑ j∈range n,cell a d g j)+outgoing a d n*(g n)^2 = outgoing a d 0 := by
      rw [factorization ha hd dec]
      have ez (j : ℕ) : g (j+1)-a j*g j/(a j+lead a d (j+1))=0 := by
        change a j/(a j+lead a d (j+1))*g j-_ = 0
        ring
      simp only [ez,zero_pow (by decide : 2 ≠ 0),mul_zero,sum_const_zero,add_zero]
      change outgoing a d 0*1^2=_
      ring
    have h := tendsto_nhds_unique (section_limit ha hd cap dec (ground_summable ha hd cap))
      (tendsto_const_nhds.congr (fun n => (eq n).symm))
    simp only [energy,g,ground,one_pow,mul_one]
    exact congrArg (c+·) h
  have lower : ∀ z∈values, c+outgoing a d 0 ≤ z := by
    rintro _ ⟨u,hu,zero,rfl⟩
    have ineq (n : ℕ) : outgoing a d 0 ≤ (∑ j∈range n,cell a d u j)+outgoing a d n*(u n)^2 := by
      rw [factorization ha hd dec,zero,one_pow,mul_one]
      exact le_add_of_nonneg_right (sum_nonneg (fun j _ => mul_nonneg
        (add_pos (ha j) (hd.trans_le (tail_lead ha hd (j+1)))).le (sq_nonneg _)))
    have h := ge_of_tendsto' (section_limit ha hd cap dec hu) ineq
    simpa [energy,zero] using add_le_add_right h c
  exact le_antisymm (csInf_le ⟨_,lower⟩ attained) (le_csInf ⟨_,attained⟩ lower)

end
end EndpointGreen
