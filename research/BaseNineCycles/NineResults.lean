import NineLift
import NineLiteral

/-! All sufficiently large least periods occur on cycles violating the base-nine inequality. -/
namespace NineResults
open LiftCore LiftBags LiftOrbit LiftRegular KaprekarDigits NineTable

def witness (u h : ℕ) := numeral ((2*u+1)*8) (raised 8 (2*u+1) (fifth (2^h)))

theorem family (u h : ℕ) :
    let t := 2*u+1
    let b := t*8+1
    let n := witness u h
    0 < n ∧ (Nat.digits b n).length=t*(2^(h+5)+1)+2 ∧
      Function.minimalPeriod (step b) n=h+5 ∧ (∀ j, primitiveProper b ((step b)^[j] n)) ∧
      ¬ FixedCounter.inequality b n ∧
      (Nat.digits b n).countP (fun d => decide (d≤5))=16*2^h-2 ∧
      (Nat.digits b n).countP (fun d => decide (b-1≤d))=16*2^h-2 := by
  let t := 2*u+1
  let q := 2^h
  let C := t*8
  let x := fifth q
  let y := raised 8 t x
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : 0 < C := by dsimp [C,t]; omega
  have cb : (C:ℤ)=(2*u+1:ℕ)*(8:ℤ) := by dsimp [C,t]
  obtain ⟨base,_,bp⟩ := NineOrbit.cycle h
  have sf (i : ℕ) : ready 8 ((advance 8)^[i] x) := (base i).1
  have safe (i : ℕ) : ready C ((advance C)^[i] y) := by
    change ready C ((advance C)^[i] (raised 8 (2*u+1) x))
    rw [cb,raised_orbit (by decide) u sf]
    exact raised_ready (by decide) (sf i) u
  have proper (i : ℕ) : properCore C ((advance C)^[i] y) := by
    change properCore C ((advance C)^[i] (raised 8 (2*u+1) x))
    rw [cb,raised_orbit (by decide) u sf]
    exact raised_proper (by decide : 0<8) (sf i).1 (base i).2 (2*u)
  have least : Function.minimalPeriod (advance C) y=h+5 := by
    rw [cb]
    exact (raised_period (by decide) u sf).trans bp
  have ret : Function.IsPeriodicPt (advance C) (h+5) y := least ▸ Function.isPeriodicPt_minimalPeriod _ _
  have sy : ready C y := safe 0
  have card : x.card=32*q+1 := by rw [show x=fifth q from rfl,fifth,card_profile]; omega
  have pw : 2^(h+5)=32*q := by dsimp [q]; rw [pow_add]; norm_num; ring
  have width : (Nat.digits (C+1) (numeral C y)).length=t*(2^(h+5)+1)+2 := by
    rw [numeral_width hc sy,show y=raised 8 t x from rfl,raised_card,card,pw]
  have pos : 0 < numeral C y := by
    by_contra! zero
    rw [show numeral C y=0 by omega] at width
    simp at width
  have next : advance C y=raised 8 t (first q) := by
    rw [cb]
    exact (raised_next (by decide) (sf 0) u).trans (congrArg _ (fifth_next q hq).2)
  have hist := Multiset.coe_eq_coe.mpr (word_histogram hc sy)
  change bag (word C y)={0}+bag (asc (advance C y))+{(C:ℤ)} at hist
  rw [← numeral_digits hc sy,next,bag_asc] at hist
  obtain ⟨cuts,viol⟩ := NineLift.collision (t:=2*u) hq hist
  refine ⟨pos,width,(numeral_period hc (by omega) ret safe).trans least,numeral_proper hc safe proper,
    viol,cuts.1,?_⟩
  change (Nat.digits (C+1) (numeral C y)).countP (fun d => decide (C+1-1≤d))=16*q-2
  rw [Nat.add_sub_cancel]
  exact cuts.2

/-- In bases 8t+1 with odd t, every k at least five occurs with a cumulative-count collision. -/
theorem every_period {t k : ℕ} (odd : Odd t) (hk : 5≤k) :
    let b := 8*t+1
    ∃ n : ℕ, 0 < n ∧ (Nat.digits b n).length=t*(2^k+1)+2 ∧ Function.minimalPeriod (step b) n=k ∧
      (∀ j, primitiveProper b ((step b)^[j] n)) ∧ ¬ FixedCounter.inequality b n := by
  obtain ⟨u,rfl⟩ := odd
  have eq : k-5+5=k := by omega
  have f := family u (k-5)
  dsimp only at f
  rw [eq] at f
  dsimp only
  rw [Nat.mul_comm 8]
  exact ⟨_,f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1⟩

/-- The same fixed-width and ordinary cycle has five members and violates the inequality at width 35. -/
theorem explicit35 :
    let n := NineLiteral.n35
    (Nat.digits 9 n).length=35 ∧ Function.minimalPeriod (step 9) n=5 ∧
      (∀ j, primitiveProper 9 ((step 9)^[j] n)) ∧ ¬ FixedCounter.inequality 9 n ∧
      (Nat.digits 9 n).countP (fun d => decide (d≤5))=14 ∧
      (Nat.digits 9 n).countP (fun d => decide (8≤d))=14 := by
  have one : raised 8 1 (fifth 1)=fifth 1 := by simp [raised,LiftLayers.layers,List.finRange_succ]
  have id : witness 0 0=NineLiteral.n35 := by
    change numeral 8 (raised 8 1 (fifth 1))=_
    rw [one,NineLiteral.identifies]
  have f := family 0 0
  rw [id] at f
  exact ⟨f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1,f.2.2.2.2.2⟩

end NineResults
