import MarkedPeriodicWalk
import DyadicCycleTails
import DyadicCaseTransitions
import DyadicPatternFacts

/-! The closed orbit of excess thirty and its unique pair of equal cumulative counts. -/
namespace DyadicMarkedCycle
open LiftBags LiftRegular DyadicSparseCore DyadicTailArithmetic DyadicCyclePatterns DyadicCycleTails
open DyadicCaseTransitions DyadicPatternFacts DyadicStateCuts MarkedPeriodicWalk

def length (h : ℕ) := 3*h+16
def mark (h : ℕ) := 2*h+10
def cut (h : ℕ) : ℕ × ℕ := (3*(parameter h+4),5*(parameter h+4))
def seed (h : ℕ) := state (maximum (parameter h)) 1 (start (parameter h))

def Phase (h t : ℕ) (x : Bag) :=
  ready (maximum (parameter h)) x ∧ properCore (maximum (parameter h)) x ∧
    ties (maximum (parameter h)) x=(if t=mark h then {cut h} else ∅)

private theorem ordinary {h a : ℕ} {x y : Bag}
    (next : ready (maximum (parameter h)) x ∧ advance (maximum (parameter h)) x=y)
    (proper : properCore (maximum (parameter h)) x) (clean : ties (maximum (parameter h)) x=∅)
    (time : a≠mark h) :
    Walk (advance (maximum (parameter h))) (Phase h) a 1 x y :=
  one next.2 ⟨next.1,proper,by rwa [if_neg time]⟩

private theorem tail {h a l : ℕ} (xs : Weights) {y : Bag}
    (miss : ∀ j : ℕ, j < l → (maximum (parameter h):ℤ)∉atoms (maximum (parameter h)) ((2:ℤ)^j) xs)
    (endpt : state (maximum (parameter h)) ((2:ℤ)^l) xs=y)
    (time : ∀ j : ℕ, j < l → a+j≠mark h) :
    Walk (advance (maximum (parameter h))) (Phase h) a l (state (maximum (parameter h)) 1 xs) y := by
  have hb := base_pos (parameter h)
  have ev := base_even (parameter h)
  refine ⟨(track hb ev xs miss le_rfl).trans endpt,?_⟩
  intro j hj
  rw [track hb ev xs miss hj.le]
  exact ⟨(DyadicSparseCore.step hb ev _ xs (miss j hj)).1,proper_unit (by omega) _ xs (miss j hj),
    by rw [if_neg (time j hj)]; exact tail_clean (by omega) _ xs (miss j hj)⟩

theorem tour (h : ℕ) :
    Walk (advance (maximum (parameter h))) (Phase h) 0 (length h) (seed h) (seed h) ∧
      (advance (maximum (parameter h)))^[mark h] (seed h)=state (maximum (parameter h)) 1 (eighthSpikes (parameter h)) := by
  let p := parameter h
  have a0 := ordinary (h:=h) (a:=0) (step0 p) (proper0 p) (clean0 p) (by unfold mark; omega)
  have a1 := ordinary (h:=h) (a:=1) (step1 p) (proper1 p) (clean1 p) (by unfold mark; omega)
  have a2 := tail (h:=h) (a:=2) firstTail (first_before h) (first_end h) (by unfold mark; omega)
  have a3 := ordinary (h:=h) (a:=h+5) (step2 p) (proper2 p) (clean2 p) (by unfold mark; omega)
  have a4 := ordinary (h:=h) (a:=h+6) (step3 p) (proper3 p) (clean3 p) (by unfold mark; omega)
  have a5 := ordinary (h:=h) (a:=h+7) (step4 p) (proper4 p) (clean4 p) (by unfold mark; omega)
  have a6 := tail (h:=h) (a:=h+8) secondTail (second_before h) (second_end h) (by unfold mark; omega)
  have a7 : Walk (advance (maximum p)) (Phase h) (mark h) 1
      (state (maximum p) 1 (eighthSpikes p)) (state (maximum p) 1 (neighbours p)) :=
    one (step5 p).2 ⟨(step5 p).1,proper5 p,by rw [if_pos rfl]; exact exceptional p⟩
  have a8 := ordinary (h:=h) (a:=2*h+11) (step6 p) (proper6 p) (clean6 p) (by unfold mark; omega)
  have a9 := tail (h:=h) (a:=2*h+12) (thirdTail p) (third_before h) (third_end h) (by unfold mark; omega)
  have b1 := join (n:=2) a0 a1 rfl rfl
  have b2 := join (n:=h+5) b1 a2 rfl (by omega)
  have b3 := join (n:=h+6) b2 a3 (by omega) (by omega)
  have b4 := join (n:=h+7) b3 a4 (by omega) (by omega)
  have b5 := join (n:=h+8) b4 a5 (by omega) (by omega)
  have b6 := join (n:=mark h) b5 a6 (by omega) (by unfold mark; omega)
  have b7 := join (n:=2*h+11) b6 a7 (by omega) (by unfold mark; omega)
  have b8 := join (n:=2*h+12) b7 a8 (by omega) (by omega)
  exact ⟨join b8 a9 (by omega) (by unfold length; omega),b6.1⟩

theorem periodic (h : ℕ) : Function.IsPeriodicPt (advance (maximum (parameter h))) (length h) (seed h) :=
  (tour h).1.1

theorem orbit (h i : ℕ) :
    Phase h (i%length h) ((advance (maximum (parameter h)))^[i] (seed h)) := by
  rw [←(periodic h).iterate_mod_apply i]
  simpa only [Nat.zero_add] using (tour h).1.2 (i%length h) (Nat.mod_lt _ (by unfold length; omega))

theorem least_period (h : ℕ) : Function.minimalPeriod (advance (maximum (parameter h))) (seed h)=length h := by
  apply marked_period (periodic h) (show mark h < length h by unfold mark length; omega)
    (fun y => cut h∈ties (maximum (parameter h)) y)
  intro i
  rw [(orbit h i).2.2]
  split_ifs <;> simp_all

end DyadicMarkedCycle
