import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Fin

namespace SignedReturns

open Equiv
open scoped BigOperators Classical

abbrev Selection (m n : ℕ) := {s : Finset (Fin (m+n)) // s.card = m}

theorem complement_size {m n : ℕ} (S : Selection m n) : S.valᶜ.card = n := by
  rw [Finset.card_compl, Fintype.card_fin, S.property, Nat.add_sub_cancel_left]

noncomputable def leftOrder {m n : ℕ} (S : Selection m n) : Fin m ↪o Fin (m+n) :=
  S.val.orderEmbOfFin S.property

noncomputable def rightOrder {m n : ℕ} (S : Selection m n) : Fin n ↪o Fin (m+n) :=
  S.valᶜ.orderEmbOfFin (complement_size S)

private noncomputable def shuffleFn {m n : ℕ} (S : Selection m n) : Fin (m+n) → Fin (m+n) :=
  Fin.addCases (leftOrder S) (rightOrder S)

theorem left_mem {m n : ℕ} (S : Selection m n) (i : Fin m) : leftOrder S i ∈ S.val :=
  Finset.orderEmbOfFin_mem _ _ _

theorem right_not_mem {m n : ℕ} (S : Selection m n) (i : Fin n) : rightOrder S i ∉ S.val :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ _ _)

private theorem shuffle_injective {m n : ℕ} (S : Selection m n) : Function.Injective (shuffleFn S) := by
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · intro j
    refine Fin.addCases (fun c => ?_) (fun d => ?_) j
    · simp only [shuffleFn, Fin.addCases_left]
      exact fun he => congrArg _ ((leftOrder S).injective he)
    · simp only [shuffleFn, Fin.addCases_left, Fin.addCases_right]
      exact fun he => ((right_not_mem S d) (he ▸ left_mem S a)).elim
  · intro j
    refine Fin.addCases (fun c => ?_) (fun d => ?_) j
    · simp only [shuffleFn, Fin.addCases_right, Fin.addCases_left]
      exact fun he => ((right_not_mem S b) (he.symm ▸ left_mem S c)).elim
    · simp only [shuffleFn, Fin.addCases_right]
      exact fun he => congrArg _ ((rightOrder S).injective he)

noncomputable def shuffle {m n : ℕ} (S : Selection m n) : Perm (Fin (m+n)) :=
  Equiv.ofBijective _ (shuffle_injective S).bijective_of_finite

theorem shuffle_left {m n : ℕ} (S : Selection m n) (i : Fin m) :
    shuffle S (i.castAdd n) = leftOrder S i := by
  change shuffleFn S (i.castAdd n) = _
  unfold shuffleFn
  rw [Fin.addCases_left]

theorem shuffle_right {m n : ℕ} (S : Selection m n) (i : Fin n) :
    shuffle S (i.natAdd m) = rightOrder S i := by
  change shuffleFn S (i.natAdd m) = _
  unfold shuffleFn
  rw [Fin.addCases_right]

/-- Concatenate chosen orderings of the selected labels and their complement. -/
noncomputable def blockPerm {m n : ℕ} (S : Selection m n) (π : Perm (Fin m)) (τ : Perm (Fin n)) :
    Perm (Fin (m+n)) := shuffle S * finSumFinEquiv.permCongr (π.sumCongr τ)

theorem block_left {m n : ℕ} (S : Selection m n) (π : Perm (Fin m)) (τ : Perm (Fin n)) (i : Fin m) :
    blockPerm S π τ (i.castAdd n) = leftOrder S (π i) := by
  simp [blockPerm, Equiv.permCongr_apply, shuffle_left]

theorem block_right {m n : ℕ} (S : Selection m n) (π : Perm (Fin m)) (τ : Perm (Fin n)) (i : Fin n) :
    blockPerm S π τ (i.natAdd m) = rightOrder S (τ i) := by
  simp [blockPerm, Equiv.permCongr_apply, shuffle_right]

theorem block_sign {m n : ℕ} (S : Selection m n) (π : Perm (Fin m)) (τ : Perm (Fin n)) :
    (Perm.sign (blockPerm S π τ) : ℤ) = (Perm.sign (shuffle S) : ℤ) * (Perm.sign π : ℤ) * (Perm.sign τ : ℤ) := by
  simp [blockPerm, Perm.sign_permCongr, Perm.sign_sumCongr, mul_assoc]

theorem range_left {m n : ℕ} (S : Selection m n) (π : Perm (Fin m)) :
    Set.range (fun i => leftOrder S (π i)) = (S.val : Set (Fin (m+n))) := by
  change Set.range ((leftOrder S) ∘ π) = _
  simp [Set.range_comp, leftOrder]

theorem block_bijective (m n : ℕ) :
    Function.Bijective (fun z : Selection m n × Perm (Fin m) × Perm (Fin n) => blockPerm z.1 z.2.1 z.2.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · rintro ⟨S, π, τ⟩ ⟨T, π', τ'⟩ h
    change blockPerm S π τ = blockPerm T π' τ' at h
    have hl := congrArg (fun σ : Perm (Fin (m+n)) => fun i : Fin m => σ (i.castAdd n)) h
    simp only [block_left] at hl
    have he := congrArg Set.range hl
    rw [range_left, range_left] at he
    have hst : S = T := Subtype.ext (Finset.coe_injective he)
    subst T
    have hπ : π = π' := Equiv.ext fun i => (leftOrder S).injective (congrFun hl i)
    have hτ : τ = τ' := by
      apply Equiv.ext
      intro i
      have hi := congrArg (fun σ : Perm (Fin (m+n)) => σ (i.natAdd m)) h
      simp only [block_right] at hi
      exact (rightOrder S).injective hi
    rw [hπ, hτ]
  · simp [Selection, Fintype.card_perm, ← Nat.mul_assoc]
    simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)

noncomputable def blockEquiv (m n : ℕ) :
    Selection m n × Perm (Fin m) × Perm (Fin n) ≃ Perm (Fin (m+n)) :=
  Equiv.ofBijective _ (block_bijective m n)

theorem sum_by_block {m n : ℕ} (f : Perm (Fin (m+n)) → ℤ) :
    (∑ σ, f σ) = ∑ S, ∑ π, ∑ τ, f (blockPerm S π τ) := by
  rw [← (blockEquiv m n).sum_comp f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro S _
  rw [Fintype.sum_prod_type]
  rfl

end SignedReturns
