import LiftedRangeCounts
import LiftResults

/-! Cumulative collisions throughout the primitive cycles in non-dyadic odd bases. -/
namespace LiftedPeriodicInequality
open LiftCore LiftBags LiftOrbit LiftRegular LiftCycle LiftDyadic KaprekarDigits OddFixedFrame

theorem orbit_frame {B : ℕ} (hb : 0 < B) {x : Bag} (safe : ∀ j, ready B ((advance B)^[j] x))
    (u j : ℕ) :
    let t := 2*u+1
    let C := t*B
    hist C ((step (C+1))^[j] (numeral C (raised B t x)))=
      outer C 1 (raised B t ((advance B)^[j+1] x)) := by
  let t := 2*u+1
  let C := t*B
  let y := raised B t x
  have hc : 0 < C := Nat.mul_pos (by dsimp [t]; omega) hb
  have cb : (C:ℤ)=(2*u+1:ℕ)*(B:ℤ) := Nat.cast_mul ..
  have all (i : ℕ) : ready C ((advance C)^[i] y) := by
    change ready C ((advance C)^[i] (raised B (2*u+1) x))
    rw [cb,raised_orbit (by exact_mod_cast hb) u safe]
    exact raised_ready (by exact_mod_cast hb) (safe i) u
  let z := (advance C)^[j] y
  have sz : ready C z := all j
  have next : advance C z=raised B t ((advance B)^[j+1] x) := by
    change advance C ((advance C)^[j] (raised B (2*u+1) x))=_
    rw [←Function.iterate_succ_apply' (advance C) j (raised B (2*u+1) x),cb,raised_orbit (by exact_mod_cast hb) u safe]
  change hist C ((step (C+1))^[j] (numeral C y))=_
  rw [numeral_iterate hc all]
  change bag (KaprekarNatural.digits (C+1) (numeral C z))=_
  rw [numeral_digits hc sz]
  have eq := Multiset.coe_eq_coe.mpr (word_histogram hc sz)
  change bag (word C z)=({0}:Bag)+bag (asc (advance C z))+{(C:ℤ)} at eq
  simpa only [bag_asc,next,outer,one_nsmul] using eq

theorem cut_orbit {B : ℕ} (hb : 0 < B) {x : Bag} (safe : ∀ j, ready B ((advance B)^[j] x))
    {u : ℕ} (hu : 0 < u) (j : ℕ) :
    let t := 2*u+1
    let C := t*B
    ¬ FixedCounter.inequality (C+1) ((step (C+1))^[j] (numeral C (raised B t x))) := by
  exact LiftedRangeCounts.violates hb (by omega : 2 ≤ 2*u+1) (safe (j+1)).1 (orbit_frame hb safe u j)

def witness (u v h : ℕ) :=
  numeral ((2*u+1)*power v) (raised (power v) (2*u+1) (stage (power v) h 0))

theorem witness_properties (u v h : ℕ) :
    let b := (2*u+1)*power v+1
    let k := h+v+2
    let n := witness u v h
    0 < n ∧ (Nat.digits b n).length=(2*u+1)*(2^k+1)+2 ∧
      Function.minimalPeriod (step b) n=k ∧ ∀ j, primitiveProper b ((step b)^[j] n) := by
  let B := power v
  let t := 2*u+1
  let C := t*B
  let x := stage B h 0
  let y := raised B t x
  have hb : 0 < B := by have := power_ge v; dsimp [B]; omega
  have hc : 0 < C := Nat.mul_pos (by dsimp [t]; omega) hb
  have cb : (C:ℤ) = (2*u+1:ℕ)*(B:ℤ) := Nat.cast_mul ..
  obtain ⟨safe,_,period⟩ := cycle v h
  have all (j : ℕ) : ready C ((advance C)^[j] y) := by
    change ready C ((advance C)^[j] (raised B (2*u+1) x))
    rw [cb,raised_orbit (by exact_mod_cast hb) u safe]
    exact raised_ready (by exact_mod_cast hb) (safe j) u
  have least : Function.minimalPeriod (advance C) y=h+v+2 := by
    rw [cb]
    exact (raised_period (by exact_mod_cast hb) u safe).trans period
  have ret : Function.IsPeriodicPt (advance C) (h+v+2) y := least ▸ Function.isPeriodicPt_minimalPeriod _ _
  have sy : ready C y := all 0
  have len : (Nat.digits (C+1) (numeral C y)).length=t*(2^(h+v+2)+1)+2 := by
    rw [numeral_width hc sy,show y=raised B t x from rfl,raised_card,show x=stage B h 0 from rfl,
      stage_card (by omega),product]
  have pos : 0 < numeral C y := by
    by_contra! zero
    rw [show numeral C y=0 by omega] at len
    simp at len
  have proper (j : ℕ) : properCore C ((advance C)^[j] y) := by
    change properCore C ((advance C)^[j] (raised B (2*u+1) x))
    rw [cb,raised_orbit (by exact_mod_cast hb) u safe]
    exact raised_proper hb (safe j).1 (cycle_proper v h j) (2*u)
  exact ⟨pos,len,(numeral_period hc (by omega) ret all).trans least,numeral_proper hc all proper⟩

end LiftedPeriodicInequality
