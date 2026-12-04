import NineCensusVerified
import NineCensusCuts
import OddRegularCycleBases

/-! The unique ordinary regular base-nine cycle member with a cumulative tie in at most 35 digits. -/
namespace NineFirstTie
open KaprekarDigits KaprekarWidth NineWidthCore PeriodicCoreFrame NinePeriodicCensus RegularCycleCore
open OddFixedFrame NineCensusCuts

theorem equal_step {B n m : ℕ} (hb : 1≤B) (counts : hist B n=hist B m) :
    step (B+1) n=step (B+1) m := by
  let u := KaprekarNatural.digits (B+1) n
  let v := KaprekarNatural.digits (B+1) m
  have perm : u.Perm v := Multiset.coe_eq_coe.mp counts
  have sortedEq : sorted u=sorted v :=
    ((List.perm_insertionSort _ u).trans (perm.trans (List.perm_insertionSort _ v).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort ..) (List.pairwise_insertionSort ..)
  apply digits_inj (B:=B)
  rw [KaprekarNatural.natural_step (by omega),KaprekarNatural.natural_step (by omega)]
  change trim (fixed _ u)=trim (fixed _ v)
  simp only [fixed,sortedEq,perm.length_eq]

theorem frame_of_tie {n : ℕ} (cycle : RegularCycle 8 n) (small : (Nat.digits 9 n).length≤35)
    (fail : ¬FixedCounter.inequality 9 n) : hist 8 n=outer 8 1 (decode marked) := by
  have mark : row n=marked := unique (mass_bound cycle small) (NineCensusVerified.catalogue cycle small)
    ((digit_tie cycle).mp fail)
  have width := PeriodicCoreFrame.width (by decide) cycle
  rw [row_card cycle,mark] at width
  have massMark : mass marked=33 := rfl
  have zeroPos := (cycle.2 0).1 0 (by decide) (by decide)
  change 0<(hist 8 n).count 0 at zeroPos
  change (Nat.digits 9 n).length=_ at width
  have one : (hist 8 n).count 0=1 := by omega
  have shape : core 8 n=decode (row n) := represents cycle
  rw [mark] at shape
  simpa only [one,shape] using (form (by decide) cycle).2.1

theorem literal_cycle : RegularCycle 8 NineLiteral.n35 := by
  have lit := NineResults.explicit35
  have h := Function.isPeriodicPt_minimalPeriod (step 9) NineLiteral.n35
  rw [lit.2.1] at h
  exact OddRegularCycleBases.rotate (by decide) (by decide) h lit.2.2.1 0

theorem unique_integer {n : ℕ} (cycle : RegularCycle 8 n) (small : (Nat.digits 9 n).length≤35) :
    ¬FixedCounter.inequality 9 n ↔ n=NineLiteral.n35 := by
  have lit := NineResults.explicit35
  constructor
  · intro bad
    have a := frame_of_tie cycle small bad
    have b := frame_of_tie literal_cycle lit.1.le lit.2.2.2.1
    obtain ⟨k,pos,ret⟩ := cycle.1
    obtain ⟨l,pos',ret'⟩ := literal_cycle.1
    exact ret.eq_of_apply_eq ret' pos pos' (equal_step (by decide) (a.trans b.symm))
  · rintro rfl
    exact lit.2.2.2.1

theorem below_35 {n : ℕ} (cycle : RegularCycle 8 n) (small : (Nat.digits 9 n).length<35) :
    FixedCounter.inequality 9 n := by
  by_contra bad
  have eq := (unique_integer cycle small.le).mp bad
  have width := NineResults.explicit35.1
  rw [eq] at small
  omega

theorem least_width : IsLeast {w : ℕ | ∃ n : ℕ, RegularCycle 8 n ∧
    (Nat.digits 9 n).length=w ∧ ¬FixedCounter.inequality 9 n} 35 := by
  have lit := NineResults.explicit35
  refine ⟨⟨_,literal_cycle,lit.1,lit.2.2.2.1⟩,?_⟩
  rintro w ⟨n,cycle,rfl,fail⟩
  by_contra! h
  exact fail (below_35 cycle h)

end NineFirstTie
