import OperatorPermanent
import ExactCapacity

/-! The exact permanent representation of the original Wronskian constant. -/

noncomputable section
namespace WronskianGrowth
open Finset Real

def scaledEntry (n : ℕ) (p : Row n) (k : Col n) : ℝ :=
  rowWeight (2*n+1) p.val (k.1.val+1) / n

def scaledMatrix (n : ℕ) (hn : 0<n) : Matrix (Row n) (Row n) ℝ :=
  Matrix.of (fun i j => scaledEntry n i (rowEquiv n hn j))

theorem fin_mem_positions (n : ℕ) (j : Pos n) : j.val+1 ∈ positions (2*n+1) := by
  have := j.isLt
  exact mem_Ico.mpr ⟨by omega,by omega⟩

theorem scaled_nonneg (n : ℕ) (hn : 0<n) (i j : Row n) : 0 ≤ scaledMatrix n hn i j :=
  div_nonneg (rowWeight_nonneg i.property _) (Nat.cast_nonneg _)

theorem scaled_row_sum (n : ℕ) (hn : 0<n) (i : Row n) :
    ∑ j, scaledMatrix n hn i j = 1 := by
  change (∑ j, scaledEntry n i (rowEquiv n hn j)) = _
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  simp only [scaledEntry, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he (j : Pos n) : (n : ℝ) * (rowWeight (2*n+1) i.val (j.val+1) / n) =
      rowWeight (2*n+1) i.val (j.val+1) := by
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  rw [sum_congr rfl (fun j _ => he j), fin_sum_positions, rowWeight_sum i.property]

theorem scaled_column_sum (n : ℕ) (hn : 0<n) (j : Row n) :
    ∑ i, scaledMatrix n hn i j = 1 := by
  let k := (rowEquiv n hn j).1
  change ∑ i : Row n, rowWeight (2*n+1) i.val (k.val+1) / n = 1
  rw [← sum_subtype (rows (2*n+1)) (fun _ => Iff.rfl)
    (fun p => rowWeight (2*n+1) p (k.val+1) / n)]
  exact cloned_column_sum n hn (fin_mem_positions n k)

theorem scale_bijection {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : I → J → ℝ) (v : I → ℝ) (w : J → ℝ) :
    bijectionSum (fun i j => a i j * v i * w j) =
      bijectionSum a * (∏ i, v i) * ∏ j, w j := by
  simp only [bijectionSum, prod_mul_distrib, Equiv.prod_comp, sum_mul]

theorem entry_scaling (n : ℕ) (hn : 0<n) (p : Row n) (k : Col n) :
    scaledEntry n p k * ((n : ℝ)*intervalSum (gap (2*n+1)) p.val) =
      (incidence n p k.1 : ℝ) * gap (2*n+1) (k.1.val+1) := by
  obtain ⟨hi,hij,hj⟩ := mem_rows.mp p.property
  rw [scaledEntry, intervalSum, sum_gaps _ _ _ hij.le, rowWeight, incidence]
  split_ifs with he
  · push_cast
    rw [flow_inv_diff hi hij hj]
    field_simp [(node_diff_pos hi hij hj).ne', show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  · simp

def rowProduct (n : ℕ) : ℝ := ∏ p : Row n, intervalSum (gap (2*n+1)) p.val

def gapProduct (n : ℕ) : ℝ := ∏ r ∈ positions (2*n+1), gap (2*n+1) r

theorem gapProduct_pos (n : ℕ) : 0 < gapProduct n := prod_pos (fun _ hr => gap_pos_at hr)

theorem exponential_capacity (n : ℕ) (hn : 0 < n) :
    exp (capacityLog n) * gapProduct n ^ n = rowProduct n := by
  rw [← exact_capacity_value n hn, logRatio, exp_sub, exp_nat_mul, exp_sum, exp_sum]
  have hr (p : ℕ × ℕ) (hp : p ∈ rows (2*n+1)) := intervalSum_pos hp (gap (2*n+1)) (fun _ h => gap_pos_at h)
  rw [prod_congr rfl (fun p hp => exp_log (hr p hp)),
    prod_congr rfl (fun r hr => exp_log (gap_pos_at hr))]
  change _ / gapProduct n ^ n * gapProduct n ^ n = _
  rw [div_mul_cancel₀ _ (pow_ne_zero n (gapProduct_pos n).ne')]
  exact prod_subtype (rows _) (fun _ => Iff.rfl) _

theorem cleared_scaling (n : ℕ) (hn : 0 < n) :
    bijectionSum (scaledEntry n) * ((n : ℝ) ^ (n*(2*n-1)) * rowProduct n) =
      (bijectionSum (fun p (k : Col n) => incidence n p k.1) : ℕ) * gapProduct n ^ n := by
  let a := fun (p : Row n) (k : Col n) => (incidence n p k.1 : ℝ)
  let v := fun (p : Row n) => (n : ℝ)*intervalSum (gap (2*n+1)) p.val
  let w := fun (k : Col n) => gap (2*n+1) (k.1.val+1)
  have hl := scale_bijection (scaledEntry n) v (fun _ => 1)
  simp only [mul_one, prod_const_one] at hl
  have hr := scale_bijection a (fun _ => 1) w
  simp only [mul_one, prod_const_one] at hr
  have ht : (fun p k => scaledEntry n p k * v p) = fun p k => a p k * w k := by
    funext p k
    exact entry_scaling n hn p k
  rw [ht, hr] at hl
  have hv : ∏ p, v p = (n : ℝ) ^ (n*(2*n-1)) * rowProduct n := by
    simp only [v, prod_mul_distrib, prod_const, card_univ, card_rows n hn, rowProduct]
  have hw : ∏ k, w k = gapProduct n ^ n := by
    rw [Fintype.prod_prod_type]
    change (∏ j : Pos n, ∏ _k : Fin n, gap (2*n+1) (j.val+1)) = _
    rw [gapProduct, ← fin_prod_positions n (gap (2*n+1))]
    simp only [prod_const, card_univ, Fintype.card_fin, prod_pow]
  rw [hv, hw] at hl
  simpa only [a, bijectionSum, Nat.cast_sum, Nat.cast_prod] using hl.symm

theorem scaled_operator_identity (n : ℕ) (hn : 0 < n) :
    (Wronskian.superfactorial (2*n) : ℝ) * (Wronskian.operatorConstant n : ℝ) =
      (n : ℝ) ^ (n*(2*n-1)) * exp (capacityLog n) * (scaledMatrix n hn).permanent := by
  have hb := cleared_scaling n hn
  rw [← exponential_capacity n hn] at hb
  have he : bijectionSum (scaledEntry n) = (scaledMatrix n hn).permanent :=
    square_reindex (rowEquiv n hn) _
  rw [he] at hb
  have ho := original_operator_permanent n hn
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) ho
  push_cast at hcast
  rw [hcast]
  apply mul_right_cancel₀ (pow_ne_zero n (gapProduct_pos n).ne')
  convert hb.symm using 1
  ring

end WronskianGrowth
