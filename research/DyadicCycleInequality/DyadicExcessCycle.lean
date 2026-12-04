import DyadicMarkedCycle
import TwoPeriodicCycles

/-! A primitive proper cycle with one cumulative equality in every base 2^v+1 for v at least five. -/
namespace DyadicExcessCycle
open KaprekarDigits KaprekarCoreCuts LiftCore LiftBags LiftOrbit LiftRegular OddFixedFrame
open DyadicCyclePatterns DyadicMarkedCycle TwoPeriodicCycles

def witness (h : ℕ) := numeral (maximum (parameter h)) (seed h)

theorem cycle (h : ℕ) : primitiveCycle (maximum (parameter h)+1) (length h)
    (2*maximum (parameter h)+31) (witness h) := by
  let B := maximum (parameter h)
  have hb : 0<B := lt_of_lt_of_le (by decide : 0<2) (base_pos _)
  have safe := fun j => (orbit h j).1
  have proper := fun j => (orbit h j).2.1
  have mass : (seed h).card=2*B+29 := DyadicStateCuts.mass hb 1 (by rfl)
  have width := numeral_width hb (x:=seed h) (safe 0)
  rw [mass] at width
  refine ⟨?_,width.trans (by omega),?_,numeral_proper hb safe proper⟩
  · by_contra! zero
    have z : witness h=0 := by omega
    change (Nat.digits (B+1) (witness h)).length=_ at width
    simp [z] at width
  · exact (numeral_period hb (show 0 < length h by unfold length; omega) (periodic h) safe).trans (least_period h)

theorem frame_at (h j : ℕ) :
    let B := maximum (parameter h)
    hist B ((step (B+1))^[j] (witness h))=outer B 1 ((advance B)^[j+1] (seed h)) := by
  let B := maximum (parameter h)
  have hb : 0<B := lt_of_lt_of_le (by decide : 0<2) (base_pos _)
  let y := (advance (B:ℤ))^[j] (seed h)
  have sy : ready B y := (orbit h j).1
  change hist B ((step (B+1))^[j] (numeral B (seed h)))=_
  rw [numeral_iterate hb (fun i => (orbit h i).1)]
  change bag (KaprekarNatural.digits (B+1) (numeral B y))=_
  rw [numeral_digits hb sy]
  have eq := Multiset.coe_eq_coe.mpr (word_histogram hb sy)
  change bag (word B y)=({0}:Bag)+bag (asc (advance B y))+{(B:ℤ)} at eq
  simpa only [Function.iterate_succ_apply',bag_asc,outer,one_nsmul,y] using eq

private theorem successor_mod (h j : ℕ) : (j+1)%length h=mark h ↔ j%length h=2*h+9 := by
  have hp : 0 < length h := by unfold length; omega
  have r := Nat.mod_lt j hp
  have one : 1%length h=1 := Nat.mod_eq_of_lt (by unfold length; omega)
  rw [Nat.add_mod,one]
  by_cases wrap : j%length h+1=length h
  · rw [wrap,Nat.mod_self]
    unfold mark length at *
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    unfold mark
    omega

theorem phases (h j : ℕ) :
    let B := maximum (parameter h)
    digitPairs B ((step (B+1))^[j] (witness h))=if j%length h=2*h+9 then {cut h} else ∅ := by
  dsimp only
  rw [frame_pairs (frame_at h j)]
  have atTime := (orbit h (j+1)).2.2
  by_cases eq : j%length h=2*h+9
  · rw [if_pos eq]
    rw [if_pos ((successor_mod h j).2 eq)] at atTime
    exact atTime
  · rw [if_neg eq]
    rw [if_neg (fun e => eq ((successor_mod h j).1 e))] at atTime
    exact atTime

theorem mass_at (h : ℕ) :
    let B := maximum (parameter h)
    let ds := Nat.digits (B+1) ((step (B+1))^[2*h+9] (witness h))
    ds.countP (fun d => decide (d ≤ (cut h).1))=6*(parameter h+4)+11 ∧
    ds.countP (fun d => decide ((cut h).2 < d))=6*(parameter h+4)+11 := by
  let p := parameter h
  let B := maximum p
  have lim : 2*h+9 < length h := by unfold length; omega
  have found := phases h (2*h+9)
  rw [Nat.mod_eq_of_lt lim,if_pos rfl] at found
  have present := mem_digitPairs.mp (found.symm ▸ (Finset.mem_singleton_self (cut h)))
  have frame := frame_at h (2*h+9)
  change hist B _=outer B 1 ((advance B)^[mark h] (seed h)) at frame
  rw [(tour h).2] at frame
  have low := (frame_ranges (i:=(cut h).1) (j:=(cut h).2) frame (by dsimp [cut,B,p,maximum]; omega)
    (by dsimp [cut,B,p,maximum]; omega)).1
  have mass : KaprekarCoreCuts.corePrefix (DyadicSparseCore.state B 1 (eighthSpikes p)) (cut h).1=6*(p+4)+10 :=
    DyadicPatternFacts.exceptional_mass p
  have counted := low.trans (congrArg (1+·) mass)
  have count : 1+(6*(p+4)+10)=6*(p+4)+11 := by omega
  exact ⟨counted.trans count,present.2.2.symm.trans (counted.trans count)⟩

/-- The second coordinate in digitPairs is the last excluded label of the suffix. -/
theorem family {v : ℕ} (hv : 5≤v) :
    let B := 2^v
    ∃ n : ℕ, primitiveCycle (B+1) (3*v+1) (2*B+31) n ∧
      (∀ j : ℕ, digitPairs B ((step (B+1))^[j] n)=
        if j%(3*v+1)=2*v-1 then {(3*B/8,5*B/8)} else ∅) ∧
      (let ds := Nat.digits (B+1) ((step (B+1))^[2*v-1] n)
       ds.countP (fun d => decide (d ≤ 3*B/8))=3*B/4+11 ∧
       ds.countP (fun d => decide (5*B/8 < d))=3*B/4+11) := by
  let h := v-5
  have degree : h+5=v := by dsimp [h]; omega
  have base : maximum (parameter h)=2^v := (base_param h).trans (congrArg (2^·) degree)
  have k : length h=3*v+1 := by unfold length; omega
  have m : 2*h+9=2*v-1 := by omega
  have value : 8*parameter h+32=2^v := base
  have c1 : 3*2^v/8=3*(parameter h+4) := by omega
  have c2 : 5*2^v/8=5*(parameter h+4) := by omega
  have count : 3*2^v/4+11=6*(parameter h+4)+11 := by omega
  dsimp only
  refine ⟨witness h,?_,?_,?_⟩
  · simpa only [base,k] using cycle h
  · intro j
    simpa only [base,k,m,c1,c2,cut] using phases h j
  · rw [c1,c2,count,←m,←base]
    exact mass_at h

end DyadicExcessCycle
