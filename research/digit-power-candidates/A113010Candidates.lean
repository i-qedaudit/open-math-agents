import FormalConjectures.OEIS.«113010»
import Mathlib

/-! Decimal lengths, stabilized residue classes, and logarithmic intervals for A113010. -/

namespace A113010Candidates
open Nat

def decimalLength (n : ℕ) : ℕ := (Nat.digits 10 n).length
def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- Necessary length and residue conditions for a fixed point with digit sum s. -/
def Candidate (d s : ℕ) : Prop :=
  decimalLength (d ^ s) = d ∧ d ^ s % 9 = s % 9

theorem fixed_candidate {n : ℕ} (h : OeisA113010.a n = n) :
    Candidate (decimalLength n) (digitSum n) := by
  change decimalLength n ^ digitSum n = n at h
  unfold Candidate
  rw [h]
  exact ⟨rfl, Nat.modEq_nine_digits_sum n⟩

theorem length_bounds {d s : ℕ} (hd : 0 < d) :
    decimalLength (d^s) = d ↔ 10^(d-1) ≤ d^s ∧ d^s < 10^d := by
  unfold decimalLength
  rw [← Nat.lt_digits_length_iff (by decide : 1 < 10), ← Nat.digits_length_le_iff (by decide : 1 < 10)]
  omega

theorem pow_period {x t : ℕ} (h : 2 ≤ t) : x^(t+18) % 9 = x^t % 9 := by
  have check : ∀ a : Fin 9, a.val^20 % 9 = a.val^2 % 9 := by decide +kernel
  have reduced : x^20 ≡ x^2 [MOD 9] := by
    change x^20 % 9 = x^2 % 9
    rw [Nat.pow_mod x 20 9, Nat.pow_mod x 2 9]
    exact check ⟨x%9,Nat.mod_lt _ (by decide)⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  have ht : t+18=20+k := by omega
  rw [ht,hk,pow_add,pow_add]
  exact reduced.mul_right _

theorem stabilize (x s : ℕ) (hs : 2 ≤ s) : x^s%9 = x^(s%18+18)%9 := by
  have repeat_period (t : ℕ) (ht : 2 ≤ t) (q : ℕ) :
      x^(t+18*q)%9 = x^t%9 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_period (by omega : 2 ≤ t+18*q), ih]
  by_cases small : s < 18
  · rw [Nat.mod_eq_of_lt small, pow_period hs]
  · have hs' : s = (s%18+18)+18*(s/18-1) := by omega
    calc x^s%9 = x^((s%18+18)+18*(s/18-1))%9 := by exact congrArg (fun t => x^t%9) hs'
         _ = _ := repeat_period _ (by omega) _

def classes : Finset (Fin 9 × Fin 18) :=
  Finset.univ.filter fun ar => ar.1.val^(ar.2.val+18)%9 = ar.2.val%9

theorem classes_card : classes.card = 18 := by decide +kernel

theorem residue_iff (d s : ℕ) (hs : 2 ≤ s) :
    d^s%9 = s%9 ↔
      (⟨d%9,Nat.mod_lt _ (by decide)⟩,⟨s%18,Nat.mod_lt _ (by decide)⟩) ∈ classes := by
  simp only [classes, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [stabilize d s hs, Nat.pow_mod d (s%18+18) 9]
  have h : s%18%9 = s%9 := Nat.mod_mod_of_dvd _ (by decide)
  rw [h]

/-- On this logarithmic scale the lower endpoint is included and the upper endpoint is excluded. -/
noncomputable def phase (x c : ℝ) : ℝ := (x-c)*Real.log 10 / Real.log x

theorem length_strip {d s : ℕ} (hd : 10 ≤ d) :
    decimalLength (d^s) = d ↔ phase d 1 ≤ (s : ℝ) ∧ (s : ℝ) < phase d 0 := by
  have hdpos : 0 < d := by omega
  have hdreal : 1 < (d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hdlog := Real.log_pos hdreal
  rw [length_bounds hdpos]
  unfold phase
  rw [div_le_iff₀ hdlog,lt_div_iff₀ hdlog,sub_zero]
  have hsub : ((d-1 : ℕ) : ℝ) = (d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤d)]; norm_num
  have lo : 10^(d-1) ≤ d^s ↔ (10:ℝ)^(d-1) ≤ (d:ℝ)^s := by norm_cast
  have hi : d^s < 10^d ↔ (d:ℝ)^s < (10:ℝ)^d := by norm_cast
  rw [lo,hi,← Real.log_le_log_iff (by positivity) (by positivity), ← Real.log_lt_log_iff (by positivity) (by positivity)]
  simp only [Real.log_pow,hsub]

end A113010Candidates
