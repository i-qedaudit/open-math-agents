import DyadicTailArithmetic
import DyadicCyclePatterns

/-! The exact first top hit and the three terminal core histograms. -/
namespace DyadicCycleTails
open LiftCore LiftBags DyadicSparseCore DyadicCyclePatterns DyadicTailArithmetic

theorem factor4 (h : ℕ) : maximum (parameter h)=2^(h+3)*4 := by rw [base_param,pow_add,pow_add]; ring
theorem factor8 (h : ℕ) : maximum (parameter h)=2^(h+2)*8 := by rw [base_param,pow_add,pow_add]; ring
theorem factor2 (h : ℕ) : maximum (parameter h)=2^(h+4)*2 := by rw [base_param,pow_add,pow_add]; ring

theorem first_before (h j : ℕ) (lt : j<h+3) :
    (maximum (parameter h):ℤ)∉atoms (maximum (parameter h)) ((2:ℤ)^j) firstTail := by
  apply before (h:=h+2) (m:=4) (by have := base_pos (parameter h); omega) (factor4 h) (by omega)
  norm_num [firstTail]

theorem second_before (h j : ℕ) (lt : j<h+2) :
    (maximum (parameter h):ℤ)∉atoms (maximum (parameter h)) ((2:ℤ)^j) secondTail := by
  apply before (h:=h+1) (m:=8) (by have := base_pos (parameter h); omega) (factor8 h) (by omega)
  norm_num [secondTail]

theorem third_before (h j : ℕ) (lt : j<h+4) :
    (maximum (parameter h):ℤ)∉atoms (maximum (parameter h)) ((2:ℤ)^j) (thirdTail (parameter h)) := by
  apply before (h:=h+3) (m:=2) (by have := base_pos (parameter h); omega) (factor2 h) (by omega)
  simp [thirdTail]
  omega

theorem first_end (h : ℕ) :
    state (maximum (parameter h)) ((2:ℤ)^(h+3)) firstTail=state (maximum (parameter h)) 1 (quarter (parameter h)) := by
  let z : Weights := [(0,2),(1,9),(2,4)]
  have eq : atoms 4 1 firstTail=atoms 4 1 z := by decide +kernel
  have endpt := transfer (factor4 h) (by positivity) (by decide) eq
  have weights : scale ((2:ℤ)^(h+3)) z=quarter (parameter h) := by
    simp [z,scale,quarter,eighth_param,pow_add]
    ring_nf; simp
  simpa only [Nat.cast_pow,Nat.cast_ofNat,weights] using endpt

theorem second_end (h : ℕ) :
    state (maximum (parameter h)) ((2:ℤ)^(h+2)) secondTail=state (maximum (parameter h)) 1 (eighthSpikes (parameter h)) := by
  let z : Weights := [(0,1),(1,9),(3,1),(4,4)]
  have eq : atoms 8 1 secondTail=atoms 8 1 z := by decide +kernel
  have endpt := transfer (factor8 h) (by positivity) (by decide) eq
  have weights : scale ((2:ℤ)^(h+2)) z=eighthSpikes (parameter h) := by
    simp [z,scale,eighthSpikes,eighth_param,pow_add]
    ring_nf; simp
  simpa only [Nat.cast_pow,Nat.cast_ofNat,weights] using endpt

private theorem two (d a : ℤ) (modEq : d%2=a%2) : pair 2 d=pair 2 a :=
  pair_congr (B:=2) modEq

theorem third_end (h : ℕ) :
    state (maximum (parameter h)) ((2:ℤ)^(h+4)) (thirdTail (parameter h))=state (maximum (parameter h)) 1 (start (parameter h)) := by
  let p := parameter h
  let z : Weights := [(0,3),(1,12)]
  have eq : atoms 2 1 (thirdTail p)=atoms 2 1 z := by
    simp only [thirdTail,atoms,one_mul]
    rw [two (4*eighth p-5) 1 (by omega),two (4*eighth p-2) 0 (by omega),two (4*eighth p-1) 1 (by omega)]
    decide +kernel
  have endpt := transfer (factor2 h) (by positivity) (by decide) eq
  have weights : scale ((2:ℤ)^(h+4)) z=start (parameter h) := by
    simp [z,scale,start,eighth_param,pow_add]
    ring_nf
  simpa only [Nat.cast_pow,Nat.cast_ofNat,weights] using endpt

end DyadicCycleTails
