import NineCumulativeCuts
import LiftedPeriodicInequality
import DyadicCycleCuts

/-! The second cycle has a unique phase containing the extra cuts. -/
namespace NineCumulativeOrbit
open KaprekarDigits LiftCore LiftBags LiftOrbit LiftRegular NineTable NineCumulativeCuts
open KaprekarCutPairs KaprekarCoreCuts OddFixedFrame

def coreAt (h j : ℕ) := (advance 8)^[j+1] (fifth (2^h))

private theorem stages (h : ℕ) :
    let f := advance 8
    let q := 2^h
    let x := fifth q
    f^[1] x=first q ∧ f^[2] x=second q ∧
    (∀ i : ℕ, i≤h → f^[i+3] x=scale q (2^i)) ∧ f^[h+4] x=fourth q := by
  let q := 2^h
  let x := fifth q
  let f := advance 8
  have pos : 0<q := by dsimp [q]; positivity
  have one : f^[1] x=first q := (fifth_next q pos).2
  have two : f^[2] x=second q := by
    rw [show 2=1+1 by decide,Function.iterate_succ_apply',one]
    exact (first_next q pos).2
  have sc (i : ℕ) (le : i≤h) : f^[i+3] x=scale q (2^i) := by
    induction i with
    | zero =>
      change f^[2+1] x=scale q 1
      rw [Function.iterate_succ_apply',two]
      exact (second_next q pos).2
    | succ i ih =>
      have room : 2*2^i≤q := by
        rw [←pow_succ']
        exact Nat.pow_le_pow_right (by decide) le
      rw [show i+1+3=(i+3)+1 by omega,Function.iterate_succ_apply',ih (by omega),pow_succ']
      exact (scale_next (by positivity) room).2
  refine ⟨one,two,sc,?_⟩
  change f^[h+4] x=fourth q
  rw [show h+4=(h+3)+1 by omega,Function.iterate_succ_apply',sc h le_rfl]
  exact (scale_last q pos).2

theorem phase (h j : ℕ) :
    let y := coreAt h j
    pairs 8 y.card (corePrefix y)=if j%(h+5)=0 then {(5,7)} else ∅ := by
  let q := 2^h
  let f := advance 8
  let x := fifth q
  let r := j%(h+5)
  have pos : 0<q := by dsimp [q]; positivity
  have small : r<h+5 := Nat.mod_lt _ (by omega)
  obtain ⟨_,ret,_⟩ := NineOrbit.cycle h
  obtain ⟨one,two,sc,four⟩ := stages h
  have repr : coreAt h j=f^[r+1] x := by
    change f^[j+1] x=f^[r+1] x
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ret.iterate_mod_apply]
  change pairs 8 (coreAt h j).card (corePrefix (coreAt h j))=if r=0 then _ else _
  rw [repr]
  by_cases z : r=0
  · rw [if_pos z,z]
    change pairs 8 (f^[1] x).card (corePrefix (f^[1] x))=_
    rw [one]
    exact first_pairs q pos
  rw [if_neg z]
  by_cases first : r=1
  · rw [first,two]
    exact second_pairs q pos
  by_cases before : r=h+3
  · rw [before,four]
    exact fourth_pairs q pos
  by_cases last : r=h+4
  · change f^[h+5] x=x at ret
    rw [last,ret]
    exact fifth_pairs q pos
  let i := r-2
  have ih : i≤h := by dsimp [i]; omega
  have ix : r+1=i+3 := by dsimp [i]; omega
  rw [ix,sc i ih]
  exact scale_pairs (by positivity) (Nat.pow_le_pow_right (by decide) ih)

theorem mass (h j : ℕ) : (coreAt h j).card=32*2^h+1 := by
  have pos : 0<2^h := by positivity
  rw [coreAt,DyadicCycleCuts.iterate_card,fifth,card_profile]
  omega

theorem frame (u h j : ℕ) :
    let t := 2*u+1
    let C := t*8
    hist C ((step (C+1))^[j] (NineResults.witness u h))=outer C 1 (raised 8 t (coreAt h j)) := by
  have all := (NineOrbit.cycle h).1
  exact LiftedPeriodicInequality.orbit_frame (B:=8) (by decide) (fun i => (all i).1) u j

end NineCumulativeOrbit
