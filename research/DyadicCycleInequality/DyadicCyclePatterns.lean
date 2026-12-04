import DyadicSparseCore

/-! Sparse core counts for the cycle of width twice the maximum digit plus 31. -/
namespace DyadicCyclePatterns
open LiftCore LiftBags DyadicSparseCore

def maximum (p : ℕ) := 8*p+32
def eighth (p : ℕ) : ℤ := (p:ℤ)+4

/-- Each entry at a positive label gives that many extra copies at both signed residues.
A zero entry adds twice its weight to the top digit. -/
def start (p : ℕ) : Weights := [(0,3),(4*eighth p,12)]
def spread : Weights := [(0,9),(1,2),(2,2),(3,2)]
def quarter (p : ℕ) : Weights := [(0,2),(2*eighth p,9),(4*eighth p,4)]
def middle (p : ℕ) : Weights :=
  [(0,2),(1,2),(2,2),(4*eighth p-2,2),(4*eighth p-1,2),(4*eighth p,5)]
def outerSpikes : Weights := [(0,3),(1,6),(3,4),(6,2)]
def eighthSpikes (p : ℕ) : Weights := [(0,1),(eighth p,9),(3*eighth p,1),(4*eighth p,4)]
def neighbours (p : ℕ) : Weights := [(0,3),(1,2),(2*eighth p-1,2),(2*eighth p,6),(2*eighth p+1,2)]

def firstTail : Weights := [(1,3),(2,3),(3,3),(4,1),(5,1),(6,1),(9,1),(12,1),(15,1)]
def secondTail : Weights := [(1,6),(3,1),(4,4),(8,1),(9,2),(15,1)]
def thirdTail (p : ℕ) : Weights :=
  [(1,3),(2,1),(5,1),(4*eighth p-5,2),(4*eighth p-2,2),(4*eighth p-1,6)]

/-- v=h+5 and the maximum digit is 2^v. -/
def parameter (h : ℕ) := 4*(2^h-1)

theorem eighth_param (h : ℕ) : eighth (parameter h)=4*(2:ℤ)^h := by
  have pos : 0<(2:ℕ)^h := by positivity
  simp only [eighth,parameter,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : 1≤(2:ℕ)^h),
    Nat.cast_pow,Nat.cast_one]
  ring

theorem base_param (h : ℕ) : maximum (parameter h)=2^(h+5) := by
  have pos : 0<(2:ℕ)^h := by positivity
  rw [maximum,parameter,pow_add]
  norm_num
  omega

theorem base_pos (p : ℕ) : 2 ≤ maximum p := by unfold maximum; omega
theorem base_even (p : ℕ) : maximum p%2=0 := by unfold maximum; omega

end DyadicCyclePatterns
