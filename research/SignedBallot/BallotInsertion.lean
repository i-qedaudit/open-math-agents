import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace SignedBallot

open Equiv
open scoped BigOperators

/-! A permutation with prescribed last entry, with the other labels kept in order. -/

def insertLast {n : ℕ} (j : Fin (n+1)) (π : Perm (Fin n)) : Perm (Fin (n+1)) :=
  Fin.cycleIcc j (Fin.last n) * π.viaFintypeEmbedding Fin.castSuccEmb

theorem insertLast_last {n : ℕ} (j : Fin (n+1)) (π : Perm (Fin n)) :
    insertLast j π (Fin.last n) = j := by
  have h : Fin.last n ∉ Set.range (Fin.castSuccEmb : Fin n ↪ Fin (n+1)) := by
    rintro ⟨a, ha⟩
    exact (Fin.castSucc_lt_last a).ne ha
  rw [insertLast, Perm.mul_apply, Perm.viaFintypeEmbedding_apply_notMem_range _ _ h,
    Fin.cycleIcc_of_last (Fin.le_last j)]

theorem insertLast_castSucc {n : ℕ} (j : Fin (n+1)) (π : Perm (Fin n)) (i : Fin n) :
    insertLast j π i.castSucc = j.succAbove (π i) := by
  change (Fin.cycleIcc j (Fin.last n)) (π.viaFintypeEmbedding Fin.castSuccEmb (Fin.castSuccEmb i)) = _
  rw [Perm.viaFintypeEmbedding_apply_image]
  simpa [Function.comp_def] using congrFun (Fin.cycleIcc_comp_succAbove j (Fin.last n) (Fin.le_last j)) (π i)

theorem sign_insertLast {n : ℕ} (j : Fin (n+1)) (π : Perm (Fin n)) :
    (Perm.sign (insertLast j π) : ℤ) = (-1) ^ (n-j.val) * (Perm.sign π : ℤ) := by
  simp only [insertLast, map_mul, Fin.sign_cycleIcc_of_le (Fin.le_last j),
    Perm.viaFintypeEmbedding, Perm.sign_extendDomain, Fin.val_last, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

theorem insertLast_bijective (n : ℕ) :
    Function.Bijective (fun z : Fin (n+1) × Perm (Fin n) => insertLast z.1 z.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · rintro ⟨i, π⟩ ⟨j, τ⟩ h
    change insertLast i π = insertLast j τ at h
    have hij := congrArg (fun σ : Perm (Fin (n+1)) => σ (Fin.last n)) h
    simp only [insertLast_last] at hij
    subst j
    have he : π = τ := by
      apply Equiv.ext
      intro a
      have ha := congrArg (fun σ : Perm (Fin (n+1)) => σ a.castSucc) h
      simp only [insertLast_castSucc] at ha
      exact Fin.succAbove_right_injective ha
    subst τ
    rfl
  · simp [Fintype.card_perm, Nat.factorial_succ]

noncomputable def insertLastEquiv (n : ℕ) : Fin (n+1) × Perm (Fin n) ≃ Perm (Fin (n+1)) :=
  Equiv.ofBijective _ (insertLast_bijective n)

theorem sum_last {n : ℕ} (f : Perm (Fin (n+1)) → ℤ) :
    (∑ σ, f σ) = ∑ j, ∑ π, f (insertLast j π) := by
  rw [← (insertLastEquiv n).sum_comp f, Fintype.sum_prod_type]
  rfl

end SignedBallot
