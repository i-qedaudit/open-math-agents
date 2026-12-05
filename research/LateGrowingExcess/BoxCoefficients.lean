import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace LateGrowing

open Finset PowerSeries
open scoped PowerSeries

noncomputable section

def box (m s : ℕ) : Finset (Fin s → ℕ) := Fintype.piFinset (fun _ => range m)

def slice (m s t : ℕ) : Finset (Fin s → ℕ) := (box m s).filter (fun f => ∑ i, f i = t)

theorem mem_box {m s} {f : Fin s → ℕ} : f ∈ box m s ↔ ∀ i, f i < m := by simp [box, Fintype.mem_piFinset]

theorem mem_slice {m s t} {f : Fin s → ℕ} :
    f ∈ slice m s t ↔ (∀ i, f i < m) ∧ ∑ i, f i = t := by simp [slice, mem_box]

def boxSeries (m : ℕ) : ℝ⟦X⟧ := ∑ i ∈ range m, X^i

theorem coeff_box_power (m s t : ℕ) : coeff t ((boxSeries m)^s) = ((slice m s t).card : ℝ) := by
  rw [boxSeries, Finset.sum_pow', map_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum, coeff_X_pow]
  simp [slice, box, eq_comm, Finset.sum_boole]

def boundedTerm (m s t j : ℕ) : ℝ := if m*j ≤ t then ((s-1+(t-m*j)).choose (s-1) : ℝ) else 0

theorem slice_formula (m s t : ℕ) (hs : 0<s) :
    ((slice m s t).card : ℝ) =
      ∑ j ∈ range (s+1), ((-1:ℝ)^j * (s.choose j : ℝ)) * boundedTerm m s t j := by
  let u := (invOneSubPow ℝ s).val
  have hi : (1-X : ℝ⟦X⟧)^s * u = 1 := by
    rw [← invOneSubPow_inv_eq_one_sub_pow]
    exact (invOneSubPow ℝ s).inv_val
  have hpow : (boxSeries m)^s = (1-X^m : ℝ⟦X⟧)^s*u := by
    rw [← geom_sum_mul_neg (X : ℝ⟦X⟧) m, mul_pow, mul_assoc, hi, mul_one, boxSeries]
  rw [← coeff_box_power, hpow, show (1-X^m : ℝ⟦X⟧) = -X^m+1 by ring, add_pow,
    Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hterm : (((-(X:ℝ⟦X⟧)^m)^j * 1^(s-j) * s.choose j)*u) =
      C ((-1:ℝ)^j * s.choose j) * ((X:ℝ⟦X⟧)^(m*j)*u) := by
    rw [neg_pow]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, ← pow_mul, one_pow, mul_one]
    ring
  rw [hterm, coeff_C_mul, coeff_X_pow_mul', boundedTerm]
  congr 1
  split_ifs
  · dsimp only [u]
    rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℝ s hs, coeff_mk]
  · rfl

end

end LateGrowing
