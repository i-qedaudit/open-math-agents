import Mathlib

/-! Rounding and freezing errors for the oscillation count of a monotone tridiagonal potential. -/
namespace PoleCountingBlocks
open Finset

noncomputable def lattice (n : ℕ) (z : ℝ) : ℕ := by
  classical exact ((range n).filter (fun k => (k+1:ℕ) < ((n:ℝ)+1)*z)).card

theorem lattice_exact (n : ℕ) {z : ℝ} (hz : z ≤ 1) :
    lattice n z = ⌈((n:ℝ)+1)*z⌉₊-1 := by
  classical
  let c := ⌈((n:ℝ)+1)*z⌉₊
  have cap : c ≤ n+1 := Nat.ceil_le.mpr (by push_cast; nlinarith)
  have eq : (range n).filter (fun k => (k+1:ℕ) < ((n:ℝ)+1)*z) = range (c-1) := by
    ext k
    simp only [mem_filter,mem_range,← Nat.lt_ceil]
    change (k < n ∧ k+1 < c) ↔ k < c-1
    omega
  rw [lattice,eq,card_range]

theorem lattice_error (n : ℕ) {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) :
    |(lattice n z:ℝ)-(n:ℝ)*z| ≤ 1 := by
  rw [lattice_exact n hi]
  by_cases h : z=0
  · simp [h]
  have pos : 0 < ((n:ℝ)+1)*z := mul_pos (by positivity) (lt_of_le_of_ne lo (Ne.symm h))
  have nz : 1 ≤ ⌈((n:ℝ)+1)*z⌉₊ := Nat.ceil_pos.mpr pos
  have a := Nat.le_ceil (((n:ℝ)+1)*z)
  have b := Nat.ceil_lt_add_one pos.le
  rw [Nat.cast_sub nz,Nat.cast_one,abs_le]
  constructor <;> nlinarith

def low (k l : ℕ) (f : ℕ → ℝ) := ∑ i∈range k, (l:ℝ)*f ((i+1)*l)
def high (k l : ℕ) (f : ℕ → ℝ) := ∑ i∈range k, (l:ℝ)*f (i*l)
def inside (k l : ℕ) (f : ℕ → ℝ) := ∑ i∈range k, ∑ j∈range l, f (i*l+j)

theorem spread (k l : ℕ) (f : ℕ → ℝ) :
    high k l f - low k l f = l*(f 0-f (k*l)) := by
  induction k with
  | zero => simp [low,high]
  | succ k ih =>
    simp only [low,high,sum_range_succ] at *
    linarith

theorem enclose (k l : ℕ) {f : ℕ → ℝ} (descending : Antitone f) :
    low k l f ≤ inside k l f ∧ inside k l f ≤ high k l f := by
  have rect (x : ℝ) : (l:ℝ)*x = ∑ _j∈range l,x := by simp
  constructor
  · apply sum_le_sum
    intro i _
    rw [rect]
    apply sum_le_sum
    intro j hj
    have h := mem_range.mp hj
    apply descending
    rw [Nat.succ_mul]
    omega
  · apply sum_le_sum
    intro i _
    rw [rect]
    apply sum_le_sum
    intro j _
    exact descending (by omega)

theorem freeze (k l : ℕ) {f : ℕ → ℝ} (dec : Antitone f) (band : ∀ j, f j ∈ Set.Icc (0:ℝ) 1)
    (index : ℕ → ℝ) (cost : ℝ)
    (bottom : ∀ i < k, (l:ℝ)*f ((i+1)*l)-cost ≤ index i)
    (top : ∀ i < k, index i ≤ (l:ℝ)*f (i*l)+cost) :
    |(∑ i∈range k, index i) - inside k l f| ≤ (l:ℝ)+k*cost := by
  obtain ⟨lower,upper⟩ := enclose k l dec
  have span := spread k l f
  have delta : f 0-f (k*l) ≤ 1 := by linarith [(band 0).2,(band (k*l)).1]
  have size : high k l f-low k l f ≤ l := span.trans_le (by simpa using
    (mul_le_mul_of_nonneg_left delta (Nat.cast_nonneg' l : (0:ℝ) ≤ l)))
  have left := sum_le_sum (s:=range k) (fun i hi => bottom i (mem_range.mp hi))
  have right := sum_le_sum (s:=range k) (fun i hi => top i (mem_range.mp hi))
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at left right
  change low k l f - k*cost ≤ _ at left
  change _ ≤ high k l f + k*cost at right
  rw [abs_le]
  constructor <;> linarith

end PoleCountingBlocks
