import DyadicCycleCuts
import KaprekarLiftLaw
import LiftedPeriodicInequality

/-! The complete list of cumulative ties at every member of the every-period family. -/
namespace PeriodicCumulativeCuts
open KaprekarDigits LiftCore LiftBags LiftOrbit LiftRegular LiftCycle LiftDyadic OddFixedFrame
open KaprekarCoreCuts RepeatedCutPairs LiftedPeriodicInequality

theorem exact_pairs (u v h j : ℕ) :
    let B := power v
    let t := 2*u+1
    let n := (step (t*B+1))^[j] (witness u v h)
    digitPairs (t*B) n=boundaries B t := by
  let B := power v
  let t := 2*u+1
  let x := stage B h 0
  let y := (advance B)^[j+1] x
  have hb : 0<B := by have := power_ge v; dsimp [B]; omega
  have safe := (cycle v h).1
  have after := safe (j+1)
  have full := (cycle_proper v h (j+1)).1
  have one : 0<y.count 1 := by simpa only [Nat.cast_one] using full 1 (by decide) hb
  have bd := bounds after.1 one (full B hb le_rfl)
  have form := orbit_frame hb safe u j
  exact (lifted_pairs hb after.1 form).trans (RepeatedCutCard.clean_blocks hb bd (DyadicCycleCuts.orbit v h (j+1)) t)

theorem positions (u v h j i z : ℕ) :
    let B := power v
    let t := 2*u+1
    let n := (step (t*B+1))^[j] (witness u v h)
    (i,z)∈digitPairs (t*B) n ↔ ∃ r : ℕ, 0<r ∧ r≤u ∧ i=r*B ∧ z=(t-r)*B := by
  dsimp only
  rw [exact_pairs]
  simp only [boundaries,Finset.mem_image,Finset.mem_Icc,Prod.mk.injEq]
  have half : (2*u+1)/2=u := by omega
  rw [half]
  constructor
  · rintro ⟨r,⟨pos,lim⟩,left,right⟩
    exact ⟨r,pos,lim,left.symm,right.symm⟩
  · rintro ⟨r,pos,lim,rfl,rfl⟩
    exact ⟨r,⟨pos,lim⟩,rfl,rfl⟩

theorem masses (u v h j : ℕ) {r : ℕ} (hr : 0<r) (lim : r≤u) :
    let B := power v
    let t := 2*u+1
    let b := t*B+1
    let n := (step b)^[j] (witness u v h)
    (Nat.digits b n).countP (fun d => decide (d≤r*B))=1+r*(2^(h+v+2)+1) ∧
    (Nat.digits b n).countP (fun d => decide ((t-r)*B+1≤d))=1+r*(2^(h+v+2)+1) := by
  let B := power v
  let x := stage B h 0
  have hb : 0<B := by have := power_ge v; dsimp [B]; omega
  have safe := (cycle v h).1
  have form := orbit_frame hb safe u j
  have cut := LiftedRangeCounts.integer_cut hb hr (by omega : r+r≤2*u+1) (safe (j+1)).1 form
  dsimp only at cut ⊢
  rw [DyadicCycleCuts.orbit_card] at cut
  exact cut.2.2

theorem count_pass (u v h j : ℕ) :
    let B := power v
    let t := 2*u+1
    let b := t*B+1
    let n := (step b)^[j] (witness u v h)
    (digitPairs (t*B) n).card=u ∧ (FixedCounter.inequality b n ↔ u=0) := by
  let B := power v
  let C := (2*u+1)*B
  let n := (step (C+1))^[j] (witness u v h)
  have hb : 0<B := by have := power_ge v; dsimp [B]; omega
  have card : (digitPairs C n).card=u := by
    rw [exact_pairs,RepeatedCutCard.boundaries_card hb]
    omega
  change _ ∧ (FixedCounter.inequality (C+1) n ↔ u=0)
  exact ⟨card,(empty_iff C n).symm.trans (by rw [←Finset.card_eq_zero,card])⟩

theorem every_period {b t v k : ℕ} (hv : 0<v) (ht : Odd t) (base : b=t*2^v+1) (hk : v<k) :
    ∃ n : ℕ, 0<n ∧ (Nat.digits b n).length=t*(2^k+1)+2 ∧ Function.minimalPeriod (step b) n=k ∧
      ∀ j : ℕ, let m := (step b)^[j] n
        primitiveProper b m ∧ digitPairs (b-1) m=boundaries (2^v) t ∧
        (digitPairs (b-1) m).card=t/2 ∧ (FixedCounter.inequality b m ↔ t=1) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  obtain ⟨u,rfl⟩ := ht
  let h := k-(w+2)
  let B := power w
  let t := 2*u+1
  have kform : h+w+2=k := by dsimp [h]; omega
  have info := witness_properties u w h
  dsimp only at info
  rw [kform] at info
  subst b
  refine ⟨witness u w h,info.1,info.2.1,info.2.2.1,?_⟩
  intro j
  obtain ⟨cnt,pass⟩ := count_pass u w h j
  have half : t/2=u := by dsimp [t]; omega
  have only : (t=1) ↔ u=0 := by dsimp [t]; omega
  dsimp only
  rw [Nat.add_sub_cancel]
  exact ⟨info.2.2.2 j,exact_pairs u w h j,cnt.trans half.symm,pass.trans only.symm⟩

end PeriodicCumulativeCuts
