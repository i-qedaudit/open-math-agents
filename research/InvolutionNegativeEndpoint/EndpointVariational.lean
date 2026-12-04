import Mathlib

/-! An infinite discrete Dirichlet energy and a residual bound for its constrained minimum. -/
namespace EndpointVariational
open Finset Real Filter
open scoped Topology

def SquareSummable (u : ℕ → ℝ) := Summable (fun j => (u j)^2)
def diff (u : ℕ → ℝ) (j : ℕ) := u (j+1)-u j
def residual (a : ℕ → ℝ) (m : ℝ) (u : ℕ → ℝ) (j : ℕ) :=
  m*u (j+1) + a j*diff u j - a (j+1)*diff u (j+1)
def cell (a : ℕ → ℝ) (m : ℝ) (u : ℕ → ℝ) (j : ℕ) :=
  a j*(diff u j)^2+m*(u (j+1))^2
noncomputable def energy (a : ℕ → ℝ) (m c : ℝ) (u : ℕ → ℝ) :=
  c*(u 0)^2+∑' j, cell a m u j
noncomputable def minimum (a : ℕ → ℝ) (m c : ℝ) :=
  sInf {v : ℝ | ∃ u : ℕ → ℝ, SquareSummable u ∧ u 0=1 ∧ energy a m c u=v}

theorem sub {u v : ℕ → ℝ} (hu : SquareSummable u) (hv : SquareSummable v) :
    SquareSummable (fun j => u j-v j) := by
  change Summable (fun j => (u j-v j)^2)
  exact Summable.of_nonneg_of_le (fun j => sq_nonneg _)
    (fun j => show (u j-v j)^2 ≤ 2*((u j)^2+(v j)^2) by nlinarith [sq_nonneg (u j+v j)])
    ((hu.add hv).mul_left 2)

theorem shift {u : ℕ → ℝ} (hu : SquareSummable u) : SquareSummable (fun j => u (j+1)) :=
  (summable_nat_add_iff 1).mpr hu

theorem vanishes {u : ℕ → ℝ} (hu : SquareSummable u) : Tendsto u atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hu.tendsto_atTop_zero

theorem cell_summable {a u : ℕ → ℝ} {m A : ℝ} (nonneg : ∀ i, 0 ≤ a i) (cap : ∀ i, a i ≤ A)
    (hu : SquareSummable u) : Summable (cell a m u) := by
  have ds := sub (shift hu) hu
  have e : Summable (fun j => a j*(diff u j)^2) := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (nonneg j) (sq_nonneg _))
      (fun j => mul_le_mul_of_nonneg_right (cap j) (sq_nonneg _))
    exact ds.mul_left A
  exact e.add ((shift hu).mul_left m)

theorem parts (n : ℕ) (a u v : ℕ → ℝ) :
    (∑ j∈range n, a j*diff u j*diff v j) =
      (∑ j∈range n, (a j*diff u j-a (j+1)*diff u (j+1))*v (j+1))+
      a n*diff u n*v n-a 0*diff u 0*v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    rw [ih]
    change _ + a n*diff u n*(v (n+1)-v n) = _
    ring

theorem finite_defect (n : ℕ) (a u v : ℕ → ℝ) {m : ℝ} (hm : 0 < m)
    (nonneg : ∀ i, 0 ≤ a i) (zero : v 0=0) :
    -(∑ j∈range n,(residual a m u j)^2)/m+2*a n*diff u n*v n ≤
      (∑ j∈range n,cell a m (fun i => u i+v i) j)-(∑ j∈range n,cell a m u j) := by
  have identity : (∑ j∈range n,cell a m (fun i => u i+v i) j)-(∑ j∈range n,cell a m u j) =
      (∑ j∈range n,(cell a m v j+2*residual a m u j*v (j+1)))+2*a n*diff u n*v n := by
    have split (j : ℕ) : cell a m (fun i => u i+v i) j - cell a m u j =
        cell a m v j+2*(a j*diff u j*diff v j)+2*(m*u (j+1)*v (j+1)) := by unfold cell diff; ring
    rw [← sum_sub_distrib]
    simp_rw [split]
    have r := parts n a u v
    rw [zero,mul_zero,sub_zero] at r
    have unroll (j : ℕ) : 2*residual a m u j*v (j+1) =
        2*(m*u (j+1)*v (j+1))+2*((a j*diff u j-a (j+1)*diff u (j+1))*v (j+1)) := by unfold residual; ring
    simp_rw [unroll]
    simp only [sum_add_distrib,← mul_sum]
    linarith
  rw [identity]
  apply add_le_add_left
  rw [neg_div,sum_div,← sum_neg_distrib]
  apply sum_le_sum
  intro j _
  have p := sq_nonneg (m*v (j+1)+residual a m u j)
  unfold cell
  rw [← neg_div]
  apply (div_le_iff₀ hm).mpr
  nlinarith [mul_nonneg (mul_nonneg hm.le (nonneg j)) (sq_nonneg (diff v j))]

theorem stability {a u : ℕ → ℝ} {m c A S : ℝ}
    (hm : 0 < m) (ha : ∀ i, 0 ≤ a i) (cap : ∀ i, a i ≤ A) (dec : Tendsto a atTop (𝓝 0))
    (hu : SquareSummable u) (trace : u 0=1)
    (defect : ∀ n, (∑ j∈range n,(residual a m u j)^2) ≤ S) :
    energy a m c u-S/m ≤ minimum a m c ∧ minimum a m c ≤ energy a m c u := by
  let values := {v : ℝ | ∃ y : ℕ → ℝ, SquareSummable y ∧ y 0=1 ∧ energy a m c y=v}
  have member : energy a m c u ∈ values := ⟨u,hu,trace,rfl⟩
  have low : ∀ v∈values, energy a m c u-S/m ≤ v := by
    rintro _ ⟨y,hy,yt,rfl⟩
    let v (j : ℕ) := y j-u j
    have vz : v 0=0 := by simp [v,trace,yt]
    have vs := vanishes (sub hy hu)
    have ds := vanishes (sub (shift hu) hu)
    have endterm : Tendsto (fun n => 2*a n*diff u n*v n) atTop (𝓝 0) := by
      simpa only [mul_zero,diff,v] using ((dec.const_mul 2).mul ds).mul vs
    have pe (n : ℕ) : -S/m+2*a n*diff u n*v n ≤
        (∑ j∈range n,cell a m y j)-(∑ j∈range n,cell a m u j) := by
      have h := finite_defect n a u v hm ha vz
      have ev : (fun i => u i+v i)=y := by funext i; simp [v]
      rw [ev] at h
      simp only [neg_div] at h ⊢
      linarith only [h,div_le_div_of_nonneg_right (defect n) hm.le]
    have limit := le_of_tendsto_of_tendsto' (endterm.const_add (-S/m))
      ((cell_summable ha cap hy).hasSum.tendsto_sum_nat.sub (cell_summable ha cap hu).hasSum.tendsto_sum_nat) pe
    simp only [add_zero] at limit
    unfold energy
    rw [trace,yt]
    simp only [neg_div] at limit
    linarith only [limit]
  exact ⟨le_csInf ⟨_,member⟩ low,csInf_le ⟨_,low⟩ member⟩

end EndpointVariational
