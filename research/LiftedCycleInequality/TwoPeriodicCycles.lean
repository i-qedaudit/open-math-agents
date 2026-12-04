import PeriodicCumulativeCuts
import NineCumulativeOrbit

/-! Equal width and period for two disjoint primitive proper cycles in every base 8t+1, t odd. -/
namespace TwoPeriodicCycles
open LiftCore LiftBags LiftOrbit LiftRegular KaprekarDigits KaprekarCutPairs KaprekarCoreCuts
open NineCumulativeOrbit

theorem second_counts (u h j : ℕ) :
    let t := 2*u+1
    let C := t*8
    let n := (step (C+1))^[j] (NineResults.witness u h)
    (digitPairs C n).card=if j%(h+5)=0 then 3*u+1 else u := by
  let x := coreAt h j
  have member := (NineOrbit.cycle h).1 (j+1)
  have f := KaprekarLiftLaw.counts (B:=8) (by decide) member.1.1 member.2.1 (frame u h j)
  have notMid : ¬(diagonals 8 x.card (corePrefix x)).Nonempty := by
    intro mid
    obtain ⟨a,_,eq⟩ := (KaprekarLiftLaw.midpoint_iff 8 x).mp mid
    change 2*corePrefix x a=(coreAt h j).card at eq
    rw [mass] at eq
    omega
  dsimp only at f ⊢
  change ¬(diagonals 8 (coreAt h j).card (corePrefix (coreAt h j))).Nonempty at notMid
  change _=(2*u+1)*(pairs 8 (coreAt h j).card (corePrefix (coreAt h j))).card+
    (if (diagonals 8 (coreAt h j).card (corePrefix (coreAt h j))).Nonempty then 0 else (2*u+1)/2) at f
  rw [if_neg notMid,phase,show (2*u+1)/2=u by omega] at f
  by_cases zero : j%(h+5)=0
  · rw [if_pos zero,Finset.card_singleton,Nat.mul_one] at f
    rw [if_pos zero,f]
    omega
  · rw [if_neg zero,Finset.card_empty,Nat.mul_zero,Nat.zero_add] at f
    rw [if_neg zero]
    exact f

theorem disjoint_orbits {α : Type*} {f : α → α} {x y : α} {k : ℕ} (hk : 0<k)
    (ret : Function.IsPeriodicPt f k y) (avoid : ∀ i : ℕ, f^[i] x≠y) :
    ∀ i j : ℕ, f^[i] x≠f^[j] y := by
  intro i j eq
  let r := j%k
  have lim : r≤k := (Nat.mod_lt j hk).le
  apply avoid ((k-r)+i)
  rw [Function.iterate_add_apply,eq,←ret.iterate_mod_apply j]
  change f^[k-r] (f^[r] y)=y
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel lim]
  exact ret

/-- A positive starting integer, the specified width and least period, and primitive proper regularity at all iterates. -/
def primitiveCycle (b k width n : ℕ) := 0<n ∧ (Nat.digits b n).length=width ∧
  Function.minimalPeriod (step b) n=k ∧ ∀ j : ℕ, primitiveProper b ((step b)^[j] n)

theorem two_cycles {t k : ℕ} (odd : Odd t) (hk : 5≤k) :
    let b := t*8+1
    let w := t*(2^k+1)+2
    ∃ x y : ℕ, primitiveCycle b k w x ∧ primitiveCycle b k w y ∧
      (∀ i j : ℕ, (step b)^[i] x≠(step b)^[j] y) ∧
      ∀ j : ℕ, (digitPairs (b-1) ((step b)^[j] x)).card=t/2 ∧
        (digitPairs (b-1) ((step b)^[j] y)).card=t/2+(if j%k=0 then t else 0) := by
  obtain ⟨u,rfl⟩ := odd
  let t := 2*u+1
  let C := t*8
  let b := C+1
  let h := k-5
  let x := LiftedPeriodicInequality.witness u 2 (h+1)
  let y := NineResults.witness u h
  have kform : h+5=k := by dsimp [h]; omega
  have d := NineResults.family u h
  have first : primitiveCycle b k (t*(2^k+1)+2) x := by
    have info := LiftedPeriodicInequality.witness_properties u 2 (h+1)
    dsimp only at info
    rw [show h+1+2+2=k by omega] at info
    exact info
  have second : primitiveCycle b k (t*(2^k+1)+2) y := by
    dsimp only at d
    rw [kform] at d
    exact ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1⟩
  have low (i : ℕ) : (digitPairs C ((step b)^[i] x)).card=u :=
    (PeriodicCumulativeCuts.count_pass u 2 (h+1) i).1
  have more (j : ℕ) : (digitPairs C ((step b)^[j] y)).card=if j%k=0 then 3*u+1 else u := by
    have f := second_counts u h j
    dsimp only at f
    rwa [kform] at f
  have bad : (digitPairs C y).card=3*u+1 := by simpa using more 0
  have rep : Function.IsPeriodicPt (step b) k y := second.2.2.1 ▸ Function.isPeriodicPt_minimalPeriod _ _
  refine ⟨x,y,first,second,disjoint_orbits (by omega) rep (fun i e => ?_),?_⟩
  · have eq := low i
    rw [e,bad] at eq
    omega
  · intro j
    change (digitPairs (C+1-1) ((step b)^[j] x)).card=_ ∧ (digitPairs (C+1-1) ((step b)^[j] y)).card=_
    rw [Nat.add_sub_cancel,low,more]
    have half : t/2=u := by dsimp [t]; omega
    change u=t/2 ∧ _=t/2+_
    rw [half]
    split_ifs <;> omega

end TwoPeriodicCycles
