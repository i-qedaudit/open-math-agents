import CycleTiles

namespace CycleExceptions

open Matrix Polynomial OMA.S_oeis_a401899

def toRealMatrix (p : Matrix2) : Matrix (Fin 2) (Fin 2) ℝ := !![p.a, p.b;p.c, p.d]

theorem toRealMatrix_unit : toRealMatrix Matrix2.unit = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [toRealMatrix, Matrix2.unit, Matrix.one_apply]

theorem toRealMatrix_mul (p q : Matrix2) : toRealMatrix (p.mul q) = toRealMatrix p*toRealMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toRealMatrix, Matrix2.mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem toRealMatrix_injective : Function.Injective toRealMatrix := by
  intro p q h
  have eqij (i j : Fin 2) := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m i j) h
  apply Matrix2.ext
  · exact Rat.cast_injective (α:=ℝ) (show (p.a:ℝ) = (q.a:ℝ) from eqij 0 0)
  · exact Rat.cast_injective (α:=ℝ) (show (p.b:ℝ) = (q.b:ℝ) from eqij 0 1)
  · exact Rat.cast_injective (α:=ℝ) (show (p.c:ℝ) = (q.c:ℝ) from eqij 1 0)
  · exact Rat.cast_injective (α:=ℝ) (show (p.d:ℝ) = (q.d:ℝ) from eqij 1 1)

theorem toRealMatrix_step (e : ℚ) (c : ℕ) : toRealMatrix (step e c) = FibcycleRawBridge.edge (e:ℝ) c := by
  ext i j; fin_cases i <;> fin_cases j <;> by_cases hc : c = 0 <;>
    simp [toRealMatrix, step, FibcycleRawBridge.edge, hc]

theorem matrix_product (e : ℚ) (w : List ℕ) :
    toRealMatrix (tour e w) = FibcycleRawBridge.product (e:ℝ) w.reverse := by
  induction w with
  | nil => simpa [tour, FibcycleRawBridge.product] using toRealMatrix_unit
  | cons c w ih =>
    simp [tour, toRealMatrix_mul, ih, toRealMatrix_step, FibcycleRawBridge.product, List.prod_append]

theorem raw_word (n : ℕ) (r : ℝ) :
    FibcycleSpectrum.raw n r = FibcycleRawBridge.product r (fibPrefix n).reverse := by
  unfold FibcycleSpectrum.raw FibcycleRawBridge.product fibPrefix
  rw [List.map_reverse, List.map_map]
  rfl

theorem rational_loop (n : ℕ) (e : ℚ) :
    FibcycleSpectrum.raw n (e:ℝ) = 1 ↔ tour e (fibPrefix n) = Matrix2.unit := by
  rw [raw_word,←matrix_product,←toRealMatrix_unit]
  exact toRealMatrix_injective.eq_iff

def lapInt (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  ∑ j : Fin n, ((1+fibWord j.val:ℕ):ℤ) •
    Matrix.vecMulVec ((Pi.single j 1 : Fin n → ℤ)-Pi.single (finRotate n j) 1)
      ((Pi.single j 1 : Fin n → ℤ)-Pi.single (finRotate n j) 1)

theorem lap_cast (n : ℕ) : (lapInt n).map (algebraMap ℤ ℝ) = lap n := by
  classical
  ext i k
  simp only [lapInt, lap, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> norm_num

theorem char_integral (n : ℕ) : (lapInt n).charpoly.map (algebraMap ℤ ℝ) = (lap n).charpoly := by
  rw [←Matrix.charpoly_map, lap_cast]

theorem char_splits (n : ℕ) : (lap n).charpoly.Splits := by
  have h : (lap n).IsHermitian := by
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ N => rw [←FibcycleSpectrum.operator_one]; apply FibcycleOperator.hermitian
  exact h.splits_charpoly

theorem loop_char_root {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (h : FibcycleSpectrum.raw n r = 1) :
    (lap n).charpoly.IsRoot r := by
  cases n with
  | zero => omega
  | succ N =>
    have d := (FibcycleSpectrum.real_mult N r).trans
      ((FibcycleFixedRank.dim_two _ (1:ℝ)).mpr (by simpa using h))
    have dz := (FibcycleFixedRank.det_zero (lap (N+1)) r).mpr (show 0 < _ by omega)
    change (lap (N+1)).charpoly.eval r = 0
    rw [Matrix.eval_charpoly, show Matrix.scalar _ r = r • (1:Matrix (Fin (N+1)) (Fin (N+1)) ℝ) by
      simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal],←neg_sub, Matrix.det_neg, dz, mul_zero]

theorem loop_integral {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (h : FibcycleSpectrum.raw n r = 1) :
    IsIntegral ℤ r := by
  refine ⟨(lapInt n).charpoly, Matrix.charpoly_monic _,?_⟩
  change aeval r (lapInt n).charpoly = 0
  rw [←Polynomial.eval_map_algebraMap, char_integral]
  exact loop_char_root hn h

end CycleExceptions
