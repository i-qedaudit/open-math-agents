import PoleDirichletWaves

/-! A basis of eigenvectors for the constant finite block. -/
namespace PoleDirichletSpectrum
open PoleDirichletWaves Module

private theorem pad_add {n : ℕ} (x y : Fin n → ℝ) (j : ℕ) :
    padded (x+y) j = padded x j + padded y j := by
  by_cases ok : 0 < j ∧ j ≤ n <;> simp [padded,ok]

private theorem pad_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (j : ℕ) :
    padded (a • x) j = a*padded x j := by
  by_cases ok : 0 < j ∧ j ≤ n <;> simp [padded,ok]

def operator (n : ℕ) (v : ℝ) : Module.End ℝ (Fin n → ℝ) where
  toFun u := row v u
  map_add' x y := by ext i; simp only [row,pad_add,Pi.add_apply]; ring
  map_smul' a x := by ext i; simp only [row,pad_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem is_eigenvector (n : ℕ) (v : ℝ) (k : Fin n) :
    (operator n v).HasEigenvector (eigenvalue n k.val v) (wave n k.val) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,nonzero k.isLt⟩
  funext i
  exact eigenfunction k.val v i

theorem eigenvalues_injective (n : ℕ) (v : ℝ) : Function.Injective (fun k : Fin n => eigenvalue n k.val v) := by
  intro i j eq
  rcases lt_trichotomy i.val j.val with l|same|g
  · exact False.elim ((strict l j.isLt v).ne eq.symm)
  · exact Fin.ext same
  · exact False.elim ((strict g i.isLt v).ne eq)

theorem independent (n : ℕ) (v : ℝ) : LinearIndependent ℝ (fun k : Fin n => wave n k.val) :=
  (operator n v).eigenvectors_linearIndependent' _ (eigenvalues_injective n v) _ (is_eigenvector n v)

noncomputable def basis (n : ℕ) [NeZero n] : Basis (Fin n) ℝ (Fin n → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank (independent n 0) (by simp)

theorem basis_apply (n : ℕ) [NeZero n] (k : Fin n) : basis n k = wave n k.val := by
  simp [basis]

end PoleDirichletSpectrum
