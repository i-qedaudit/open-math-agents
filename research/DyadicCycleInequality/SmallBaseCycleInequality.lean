import RegularCycleCore
import DyadicFixedRank
import KaprekarCoreCuts

/-! In bases three and five a cumulative equality contradicts regularity on a periodic orbit. -/
namespace SmallBaseCycleInequality
open KaprekarDigits LiftCore LiftBags DyadicFixedRank OddFixedFrame OddFixedConsequences
open KaprekarCutPairs KaprekarCoreCuts RegularCycleCore

private theorem asc_prefix (x : Bag) (a : ℕ) : upto (a:ℤ) (asc x)=corePrefix x a := by
  have p := congrArg (fun y : Bag => corePrefix y a) (bag_asc x)
  simpa only [corePrefix,Multiset.coe_countP,upto] using p

/-- A tie forces the sorted subtraction to skip the signed difference between the cut labels. -/
theorem skipped {x : Bag} {a b : ℕ} (sum : corePrefix x a+corePrefix x b=x.card) :
    (b:ℤ)-(a:ℤ)∉diffs (asc x) := by
  intro occurs
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp occurs
  have ix : i<(asc x).length := List.lt_length_right_of_zipWith hi
  have rev : (asc x).length-1-i<(asc x).length := by omega
  have low := rank_iff (asc_order x) (a:ℤ) ix
  have high := rank_iff (asc_order x) (b:ℤ) rev
  rw [asc_prefix] at low high
  have size : (asc x).length=x.card := by simp [asc]
  simp only [diffs,List.getElem_zipWith,List.getElem_reverse] at eq
  by_cases left : i<corePrefix x a
  · have small := low.mp left
    have large : ¬(asc x)[(asc x).length-1-i]≤(b:ℤ) := fun le => by have := high.mpr le; omega
    omega
  · have large : ¬(asc x)[i]≤(a:ℤ) := fun le => left (low.mpr le)
    have small := high.mp (by omega)
    omega

theorem gap_bounds {B : ℕ} {x : Bag} (bd : bounded B (asc x)) {d : ℤ} (occurs : d∈diffs (asc x)) :
    -(B:ℤ)<d ∧ d<(B:ℤ) := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp occurs
  have ix : i<(asc x).length := List.lt_length_right_of_zipWith hi
  have rev : (asc x).length-1-i<(asc x).length := by omega
  have low := bd _ (List.getElem_mem ix)
  have high := bd _ (List.getElem_mem rev)
  simp only [diffs,List.getElem_zipWith,List.getElem_reverse] at eq
  omega

private theorem preimage {B : ℕ} {x : Bag} (bd : bounded B (asc x)) {j : ℕ}
    (full : 0<(advance B x).count (j:ℤ)) :
    ∃ d : ℤ, d∈diffs (asc x) ∧ (-(B:ℤ)<d ∧ d<(B:ℤ)) ∧ rep B d=j := by
  have mem : (j:ℤ)∈reduced B (asc x) := Multiset.count_pos.mp full
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp mem
  exact ⟨d,hd,gap_bounds bd hd,eq⟩

theorem small {B n : ℕ} (base : B=2 ∨ B=4) (cycle : RegularCycle B n) : FixedCounter.inequality (B+1) n := by
  have hb : 2≤B := by omega
  obtain ⟨x,ready,frame,next,full⟩ := successor_core hb cycle
  have regNext : regular B (step (B+1) n) := cycle.2 1
  obtain ⟨y,_,frameY,fullY⟩ := extract_core hb regNext
  rw [←zero_constant hb cycle,next] at frameY
  have same : advance B x=y := add_left_cancel (add_right_cancel frameY)
  rw [←same] at fullY
  apply (empty_iff B n).mp
  rw [frame_pairs frame]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ mem
  obtain ⟨ab,lim,sum⟩ := mem_pairs.mp mem
  have ba := bounds ready.1 (full 1 (by decide) (by omega)) (full B (by omega) le_rfl)
  have apos := (both_pos ba (mem_ordered.mpr ⟨by omega,lim,sum⟩)).1
  have skip := skipped sum
  have neg := skipped (show corePrefix x b+corePrefix x a=x.card by omega)
  by_cases diag : a=b
  · have absent : (0:ℤ)∉diffs (asc x) := by simpa [diag] using skip
    obtain ⟨d,hd,bd,eq⟩ := preimage ready.1 (fullY B (by omega) le_rfl)
    apply absent
    have zero : d=0 := by rcases base with rfl|rfl <;> norm_num [rep] at eq bd <;> omega
    exact zero ▸ hd
  by_cases one : (b:ℤ)-(a:ℤ)=1
  · rw [one] at skip
    exact skip ready.2
  have four : B=4 := by omega
  subst B
  have two : (b:ℤ)-(a:ℤ)=2 := by omega
  have opposite : (a:ℤ)-(b:ℤ)= -2 := by omega
  rw [two] at skip
  rw [opposite] at neg
  obtain ⟨d,hd,bd,eq⟩ := preimage ready.1 (fullY 2 (by decide) (by decide))
  have either : d=2 ∨ d= -2 := by norm_num [rep] at bd eq; omega
  rcases either with rfl|rfl
  · exact skip hd
  · exact neg hd

end SmallBaseCycleInequality
