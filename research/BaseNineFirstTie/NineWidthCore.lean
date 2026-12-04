import PeriodicCoreFrame
import RankRuns
import NineCumulativeCuts

/-! Compact base-nine core coordinates for certifying finite width ranges. -/
namespace NineWidthCore
open LiftCore LiftBags LiftFamily NineTable RegularCycleCore PeriodicCoreFrame

private def allCounts (a b c d e f g h : ℕ) : Bag :=
  a • {1}+b • {2}+c • {3}+d • {4}+e • {5}+f • {6}+g • {7}+h • {8}

private theorem as_counts {x : Bag} (bd : bounded 8 (asc x)) :
    x=allCounts (x.count 1) (x.count 2) (x.count 3) (x.count 4) (x.count 5) (x.count 6) (x.count 7) (x.count 8) := by
  apply Multiset.ext.mpr
  intro j
  by_cases ok : 1≤j ∧ j≤8
  · obtain ⟨h1,h2⟩ := ok
    interval_cases j <;> simp [allCounts,Multiset.count_nsmul]
  · have miss : j∉x := fun h => ok (bd j ((Multiset.mem_sort _).mpr h))
    have nes : j≠1 ∧ j≠2 ∧ j≠3 ∧ j≠4 ∧ j≠5 ∧ j≠6 ∧ j≠7 ∧ j≠8 := by omega
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := nes
    simp [allCounts, Multiset.count_eq_zero_of_notMem miss, h1,h2,h3,h4,h5,h6,h7,h8]

theorem symmetric_profile {x : Bag} (bd : bounded 8 (asc x)) (sym : symmetric 8 x) :
    x=profile (x.count 1) (x.count 2) (x.count 3) (x.count 4) (x.count 8) := by
  have s := sym
  unfold symmetric at s
  have list := as_counts bd
  let a := x.count (1:ℤ)
  let b := x.count (2:ℤ)
  let c := x.count (3:ℤ)
  let d := x.count (4:ℤ)
  let e := x.count (5:ℤ)
  let f := x.count (6:ℤ)
  let g := x.count (7:ℤ)
  let h := x.count (8:ℤ)
  have es : (allCounts a b c d e f g h).map (negDigit 8)=allCounts a b c d e f g h := by
    change x=allCounts a b c d e f g h at list
    exact (congrArg (Multiset.map (negDigit 8)) list.symm).trans (s.trans list)
  have flips : negDigit 8 1=7 ∧ negDigit 8 2=6 ∧ negDigit 8 3=5 ∧ negDigit 8 4=4 ∧ negDigit 8 5=3 ∧ negDigit 8 6=2 ∧ negDigit 8 7=1 ∧ negDigit 8 8=8 := by decide
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8⟩ := flips
  simp only [allCounts,Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,f1,f2,f3,f4,f5,f6,f7,f8] at es
  have c1 := congrArg (Multiset.count (1:ℤ)) es
  have c2 := congrArg (Multiset.count (2:ℤ)) es
  have c3 := congrArg (Multiset.count (3:ℤ)) es
  norm_num [Multiset.count_nsmul] at c1 c2 c3
  change x=profile a b c d h
  change x=allCounts a b c d e f g h at list
  rw [c1,c2,c3] at list
  exact list

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  mid : ℕ
  top : ℕ
  deriving DecidableEq, Repr

def decode (r : Row) := profile r.a r.b r.c r.mid r.top
def read (x : Bag) : Row := ⟨x.count 1,x.count 2,x.count 3,x.count 4,x.count 8⟩
def mass (r : Row) := 2*(r.a+r.b+r.c)+r.mid+r.top
def positive (r : Row) := 0<r.a ∧ 0<r.b ∧ 0<r.c ∧ 0<r.mid ∧ 0<r.top
instance (r : Row) : Decidable (positive r) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem read_decode (r : Row) : read (decode r)=r := by
  cases r
  simp [read,decode,profile,Multiset.count_nsmul]

theorem represents {n : ℕ} (cycle : RegularCycle 8 n) :
    core 8 n=decode (read (core 8 n)) :=
  symmetric_profile (form (by decide) cycle).1.1 (symmetry (by decide) cycle)

def runs (r : Row) : List RankRuns.Run :=
  [⟨1,1,r.a⟩,⟨2,1,r.b⟩,⟨3,1,r.c⟩,⟨4,1,r.mid⟩,⟨5,1,r.c⟩,⟨6,1,r.b⟩,⟨7,1,r.a⟩,⟨8,1,r.top⟩]

theorem encoded (r : Row) : bag (RankRuns.word (runs r))=decode r := by
  simp only [runs,RankRuns.word,bag_append,RankRuns.mass,labels,decode,profile,Multiset.coe_nil,add_zero]
  ac_rfl

theorem sorted (r : Row) : asc (decode r)=RankRuns.word (runs r) := by
  have fit : RankRuns.fit 1 8 (runs r) := by norm_num [RankRuns.fit,runs]
  rw [←encoded,asc_from (RankRuns.ordered fit).1]

def raw (r : Row) := diffs (RankRuns.word (runs r))
def next (r : Row) : Row :=
  let w := (raw r).map (rep 8)
  ⟨w.count 1,w.count 2,w.count 3,w.count 4,w.count 8⟩

theorem count_next (r : Row) : read (advance 8 (decode r))=next r := by
  simp only [read,advance,reduced,sorted,Multiset.coe_count,next,raw]

def partialStep (r : Row) : Option Row :=
  if (1:ℤ)∈raw r ∧ positive (next r) then some (next r) else none

theorem positive_at {n : ℕ} (cycle : RegularCycle 8 n) : positive (read (core 8 n)) := by
  have all := (form (by decide) cycle).2.2.1
  exact ⟨all 1 (by decide) (by decide),all 2 (by decide) (by decide),all 3 (by decide) (by decide),
    all 4 (by decide) (by decide),all 8 (by decide) (by decide)⟩

theorem step_at {n : ℕ} (cycle : RegularCycle 8 n) :
    partialStep (read (core 8 n))=some (read (core 8 (KaprekarDigits.step 9 n))) := by
  have shape := represents cycle
  have info := form (by decide) cycle
  have nextEq : read (core 8 (KaprekarDigits.step 9 n))=next (read (core 8 n)) := by
    rw [info.2.2.2]
    exact (congrArg (fun x => read (advance 8 x)) shape).trans (count_next _)
  have unit := info.1.2
  rw [shape,sorted] at unit
  have pos : positive (read (core 8 (KaprekarDigits.step 9 n))) := positive_at (at_iterate cycle 1)
  rw [nextEq] at pos ⊢
  rw [partialStep,if_pos ⟨unit,pos⟩]

end NineWidthCore
