import BallotInsertion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace SignedBallot

open Equiv

def tailTwo (n : ℕ) : Fin n ↪ Fin (n+2) := (Fin.succEmb n).trans (Fin.succEmb (n+1))

/-- Read the smallest label, largest label, second smallest, second largest, and so on. -/
def extremes : (n : ℕ) → Perm (Fin n)
  | 0 => 1
  | 1 => 1
  | n+2 => (Fin.cycleIcc 1 (Fin.last (n+1))).symm *
      (extremes n).viaFintypeEmbedding (tailTwo n)

theorem extremes_zero (n : ℕ) : extremes (n+2) 0 = 0 := by
  have he : (0 : Fin (n+2)) ∉ Set.range (tailTwo n) := by
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero _ hi
  rw [extremes, Perm.mul_apply, Perm.viaFintypeEmbedding_apply_notMem_range _ _ he,
    Equiv.symm_apply_eq]
  exact (Fin.cycleIcc_of_lt (show (0 : Fin (n+2)) < 1 by exact Fin.lt_def.mpr (by simp))).symm

theorem extremes_one (n : ℕ) : extremes (n+2) (0 : Fin (n+1)).succ = Fin.last (n+1) := by
  have he : (0 : Fin (n+1)).succ ∉ Set.range (tailTwo n) := by
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero _ (Fin.succ_injective _ hi)
  rw [extremes, Perm.mul_apply, Perm.viaFintypeEmbedding_apply_notMem_range _ _ he,
    Equiv.symm_apply_eq, Fin.cycleIcc_of_last (Fin.le_last _)]
  rfl

theorem extremes_tail (n : ℕ) (i : Fin n) :
    extremes (n+2) i.succ.succ = ((extremes n i).succ).castSucc := by
  change (Fin.cycleIcc (1 : Fin (n+2)) (Fin.last (n+1))).symm
    ((extremes n).viaFintypeEmbedding (tailTwo n) (tailTwo n i)) = _
  rw [Perm.viaFintypeEmbedding_apply_image, Equiv.symm_apply_eq]
  change ((extremes n) i).succ.succ = _
  have hm := congrFun (Fin.cycleIcc_comp_succAbove (1 : Fin (n+2)) (Fin.last (n+1))
    (Fin.le_last _)) ((extremes n i).succ)
  simpa only [Function.comp_apply, Fin.succAbove_last, Fin.one_succAbove_succ] using hm.symm

theorem sign_extremes_step (n : ℕ) :
    (Perm.sign (extremes (n+2)) : ℤ) = (-1 : ℤ)^n * (Perm.sign (extremes n) : ℤ) := by
  rw [extremes, map_mul, Perm.viaFintypeEmbedding, Perm.sign_extendDomain]
  simp only [Perm.sign_symm, Fin.sign_cycleIcc_of_le (Fin.le_last _), Fin.val_last,
    Fin.val_one, Nat.add_sub_cancel, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

theorem sign_extremes_even (q : ℕ) : (Perm.sign (extremes (2*q)) : ℤ) = 1 := by
  induction q with
  | zero => simp [extremes]
  | succ q ih =>
    rw [Nat.mul_succ, sign_extremes_step, ih, pow_mul]
    simp

theorem sign_extremes_odd (q : ℕ) : (Perm.sign (extremes (2*q+1)) : ℤ) = (-1 : ℤ)^q := by
  induction q with
  | zero => simp [extremes]
  | succ q ih =>
    rw [show 2*(q+1)+1 = (2*q+1)+2 by omega, sign_extremes_step, ih, pow_succ (-1 : ℤ) (2*q),
      pow_mul, pow_succ (-1 : ℤ) q]
    simp [mul_comm]

end SignedBallot
