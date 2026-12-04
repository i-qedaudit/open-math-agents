import PoleDirichletSpectrum
import PoleInertiaBounds

/-! Inertia of the finite Jacobi matrix, in coordinates and in its sine basis. -/
namespace PoleBlockInertia
open Matrix Finset Module PoleDirichletWaves PoleDirichletSpectrum

def jacobi {n : ℕ} (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if j.val+1=i.val then 1 else 0) + (if i=j then d i else 0) +
    (if i.val+1=j.val then 1 else 0)

theorem symmetric {n : ℕ} (d : Fin n → ℝ) : (jacobi d).IsSymm := by
  ext i j
  change jacobi d j i = jacobi d i j
  by_cases h : i=j
  · subst j; rfl
  · simp only [jacobi,if_neg h,if_neg (Ne.symm h),add_zero]
    exact add_comm _ _

private theorem neighbor {n : ℕ} (u : Fin n → ℝ) (m : ℕ) :
    (∑ j : Fin n, if j.val+1=m then u j else 0) = padded u m := by
  classical
  by_cases h : 0 < m ∧ m ≤ n
  · let i : Fin n := ⟨m-1,by omega⟩
    have test (j : Fin n) : (j.val+1=m) ↔ j=i := by
      change _ ↔ j=⟨m-1,_⟩
      rw [Fin.ext_iff]
      dsimp
      omega
    simp [test,padded,h,i]
  · have test (j : Fin n) : j.val+1 ≠ m := by have := j.isLt; omega
    simp [test,padded,h]

theorem action {n : ℕ} (d u : Fin n → ℝ) (i : Fin n) :
    ((jacobi d) *ᵥ u) i = row (d i) u i := by
  classical
  have shift (j : Fin n) : i.val+1=j.val ↔ j.val+1=i.val+2 := by omega
  simp only [mulVec,dotProduct,jacobi,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,shift]
  rw [neighbor,neighbor]
  simp [PoleDirichletWaves.row]

noncomputable def form {n : ℕ} (d : Fin n → ℝ) : QuadraticForm ℝ (Fin n → ℝ) :=
  (jacobi d).toBilin'.toQuadraticMap

theorem form_value {n : ℕ} (d u : Fin n → ℝ) :
    form d u = ∑ i, u i * row (d i) u i := by
  rw [form,LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toBilin'_apply']
  simp only [dotProduct,action]

theorem order {n : ℕ} {d e : Fin n → ℝ} (le : ∀ i, d i ≤ e i) : sigNeg (form e) ≤ sigNeg (form d) := by
  apply PoleInertiaBounds.monotone
  intro u
  simp only [form_value,PoleDirichletWaves.row]
  apply sum_le_sum
  intro i _
  nlinarith [mul_nonneg (sub_nonneg.mpr (le i)) (sq_nonneg (u i))]

private theorem eigen_action {n : ℕ} [NeZero n] (v : ℝ) (k : Fin n) :
    (jacobi (fun _ : Fin n => v)) *ᵥ (basis n k) = eigenvalue n k.val v • basis n k := by
  ext i
  rw [action,basis_apply]
  exact eigenfunction k.val v i

private theorem eigen_pair {n : ℕ} [NeZero n] (v : ℝ) (i j : Fin n) :
    (jacobi (fun _ : Fin n => v)).toBilin' (basis n i) (basis n j) =
    eigenvalue n j.val v * ((basis n i) ⬝ᵥ (basis n j)) := by
  rw [Matrix.toBilin'_apply',eigen_action,dotProduct_smul,smul_eq_mul]

private theorem ortho {n : ℕ} [NeZero n] (v : ℝ) :
    (QuadraticMap.associated (R:=ℝ) (form (fun _ : Fin n => v))).IsOrthoᵢ (basis n) := by
  let A := jacobi (fun _ : Fin n => v)
  have sym : A.toBilin'.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (symmetric _)
  change (QuadraticMap.associatedHom ℝ A.toBilin'.toQuadraticMap).IsOrthoᵢ (basis n)
  rw [QuadraticMap.associated_left_inverse ℝ sym.eq]
  intro i j ne
  change A.toBilin' (basis n i) (basis n j) = 0
  have eq := sym.eq (basis n i) (basis n j)
  change (jacobi _).toBilin' _ _ = (jacobi _).toBilin' _ _ at eq
  rw [eigen_pair,eigen_pair,dotProduct_comm (basis n j)] at eq
  have nz : eigenvalue n i.val v ≠ eigenvalue n j.val v := fun h => ne (eigenvalues_injective n v h)
  have zero : (basis n i) ⬝ᵥ (basis n j) = 0 := by
    apply (mul_eq_zero.mp (show (eigenvalue n i.val v-eigenvalue n j.val v) *
        ((basis n i) ⬝ᵥ (basis n j)) = 0 by linarith only [eq])).resolve_left (sub_ne_zero.mpr nz)
  change (jacobi _).toBilin' _ _ = 0
  rw [eigen_pair,zero,mul_zero]

theorem inertia {n : ℕ} [NeZero n] (v : ℝ) :
    sigNeg (form (fun _ : Fin n => v)) = {k : Fin n | eigenvalue n k.val v < 0}.ncard := by
  let Q := form (fun _ : Fin n => v)
  have eq := Q.isometryEquivBasisRepr (basis n)
  have rep := QuadraticMap.basisRepr_eq_of_iIsOrtho Q (basis n) (ortho v)
  have equivalence : Q.Equivalent (QuadraticMap.weightedSumSquares ℝ (fun i => Q (basis n i))) := by
    rw [← rep]
    exact ⟨eq⟩
  rw [show form (fun _ : Fin n => v) = Q from rfl,QuadraticForm.sigNeg_of_equiv_weightedSumSquares equivalence]
  congr 1
  ext k
  have pos : 0 < (basis n k) ⬝ᵥ (basis n k) := by
    have nonneg : 0 ≤ (basis n k) ⬝ᵥ (basis n k) := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    exact lt_of_le_of_ne nonneg (Ne.symm (fun h => (basis n).ne_zero k (dotProduct_self_eq_zero.mp h)))
  change (jacobi (fun _ : Fin n => v)).toBilin' (basis n k) (basis n k) < 0 ↔ _
  rw [eigen_pair]
  change _ ↔ eigenvalue n k.val v < 0
  constructor
  · intro h
    by_contra! nonneg
    exact h.not_ge (mul_nonneg nonneg pos.le)
  · exact fun h => mul_neg_of_neg_of_pos h pos

end PoleBlockInertia
