import NineWidthCore
import RankGapProjection
import DyadicStateCuts

/-! An arithmetic successor for a base-nine core, using intersections of rank intervals. -/
namespace NineArithmeticStep
open LiftBags LiftCore NineTable NineWidthCore RankGapThreshold DyadicFixedRank RankRuns

def cumulative (r : Row) : ℕ → ℕ
  | 0 => 0
  | 1 => r.a
  | 2 => r.a+r.b
  | 3 => r.a+r.b+r.c
  | 4 => r.a+r.b+r.c+r.mid
  | 5 => r.a+r.b+r.c+r.mid+r.c
  | 6 => r.a+r.b+r.c+r.mid+r.c+r.b
  | 7 => r.a+r.b+r.c+r.mid+r.c+r.b+r.a
  | _ => NineWidthCore.mass r

private theorem pattern (r : Row) : RankRuns.fit 1 8 (runs r) := by norm_num [RankRuns.fit,runs]

private theorem size (r : Row) : (RankRuns.word (runs r)).length=NineWidthCore.mass r := by
  have h := congrArg Multiset.card (encoded r)
  simpa only [Multiset.coe_card,decode,card_profile,NineWidthCore.mass] using h

theorem prefix_value (r : Row) (i : ℕ) :
    upto (i:ℤ) (RankRuns.word (runs r))=cumulative r i := by
  have eq := congrArg (fun x : Bag => KaprekarCoreCuts.corePrefix x i) (encoded r)
  change (List.countP (fun d => decide (d≤(i:ℤ))) (RankRuns.word (runs r)))=KaprekarCoreCuts.corePrefix (decode r) i at eq
  change List.countP _ _=_
  rw [eq]
  simp only [decode,profile,KaprekarCoreCuts.corePrefix,Multiset.countP_add,DyadicStateCuts.copies_prefix,
    DyadicStateCuts.singleton_prefix]
  by_cases h : i<8
  · interval_cases i <;> norm_num [cumulative]
  · obtain ⟨k,e⟩ : ∃ k : ℕ, i=8+k := ⟨i-8,by omega⟩
    subst i
    simp (disch := omega) [cumulative,NineWidthCore.mass,if_pos]
    omega

theorem above_eq (r : Row) (d : ℕ) :
    above (d:ℤ) (raw r)=coverage 8 (NineWidthCore.mass r) (cumulative r) d := by
  obtain ⟨order,bound⟩ := RankRuns.ordered (pattern r)
  rw [raw,count order bound,size]
  simp only [prefix_value]

structure Thresholds where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ
  five : ℕ
  six : ℕ
  seven : ℕ

def thresholds (r : Row) : Thresholds :=
  let p1 := r.a
  let p2 := p1+r.b
  let p3 := p2+r.c
  let p4 := p3+r.mid
  let p5 := p4+r.c
  let p6 := p5+r.b
  let p7 := p6+r.a
  let M := NineWidthCore.mass r
  let q1 := M-p1
  let q2 := M-p2
  let q3 := M-p3
  let q4 := M-p4
  let q5 := M-p5
  let q6 := M-p6
  let q7 := M-p7
  ⟨max (min p1 q1) (max (min p2 q2) (max (min p3 q3) (max (min p4 q4) (max (min p5 q5) (max (min p6 q6) (max (min p7 q7) (0))))))),
   max (min p1 q2) (max (min p2 q3) (max (min p3 q4) (max (min p4 q5) (max (min p5 q6) (max (min p6 q7) (0)))))),
   max (min p1 q3) (max (min p2 q4) (max (min p3 q5) (max (min p4 q6) (max (min p5 q7) (0))))),
   max (min p1 q4) (max (min p2 q5) (max (min p3 q6) (max (min p4 q7) (0)))),
   max (min p1 q5) (max (min p2 q6) (max (min p3 q7) (0))),
   max (min p1 q6) (max (min p2 q7) (0)),
   max (min p1 q7) (0)⟩

private theorem threshold_values (r : Row) : thresholds r=⟨above 1 (raw r),above 2 (raw r),above 3 (raw r),above 4 (raw r),above 5 (raw r),above 6 (raw r),above 7 (raw r)⟩ := by
  change thresholds r=⟨above ((1:ℕ):ℤ) (raw r),above ((2:ℕ):ℤ) (raw r),above ((3:ℕ):ℤ) (raw r),above ((4:ℕ):ℤ) (raw r),above ((5:ℕ):ℤ) (raw r),above ((6:ℕ):ℤ) (raw r),above ((7:ℕ):ℤ) (raw r)⟩
  rw [above_eq r 1]
  rw [above_eq r 2]
  rw [above_eq r 3]
  rw [above_eq r 4]
  rw [above_eq r 5]
  rw [above_eq r 6]
  rw [above_eq r 7]
  rfl

def project (M : ℕ) (s : Thresholds) : Row :=
  ⟨(s.one-s.two)+s.seven,(s.two-s.three)+(s.six-s.seven),(s.three-s.four)+(s.five-s.six),
    (s.four-s.five)+(s.four-s.five),M-2*s.one⟩

private theorem projection (r : Row) : project (NineWidthCore.mass r) (thresholds r)=next r := by
  let w := RankRuns.word (runs r)
  obtain ⟨order,bound⟩ := RankRuns.ordered (pattern r)
  have zero : above 8 (diffs w)=0 := by
    change above ((8:ℕ):ℤ) (raw r)=0
    rw [above_eq]
    rfl
  change (project (NineWidthCore.mass r) (thresholds r))=⟨(reduced 8 w).count 1,(reduced 8 w).count 2,(reduced 8 w).count 3,
    (reduced 8 w).count 4,(reduced 8 w).count 8⟩
  rw [threshold_values]
  have h1 := RankGapProjection.interior (w:=w) (B:=8) (j:=1) (by decide) order bound (by decide) (by decide)
  have h2 := RankGapProjection.interior (w:=w) (B:=8) (j:=2) (by decide) order bound (by decide) (by decide)
  have h3 := RankGapProjection.interior (w:=w) (B:=8) (j:=3) (by decide) order bound (by decide) (by decide)
  have h4 := RankGapProjection.interior (w:=w) (B:=8) (j:=4) (by decide) order bound (by decide) (by decide)
  have h8 := RankGapProjection.top (w:=w) (B:=8) (by decide) order bound
  norm_num at h1 h2 h3 h4 h8
  rw [h1,h2,h3,h4,h8]
  have len : w.length=NineWidthCore.mass r := size r
  change project _ ⟨above 1 (diffs w),above 2 (diffs w),above 3 (diffs w),above 4 (diffs w),
    above 5 (diffs w),above 6 (diffs w),above 7 (diffs w)⟩=_
  dsimp only [project]
  rw [len]
  congr 1
  omega

def edge (r : Row) : Option Row :=
  let h := thresholds r
  let y := project (NineWidthCore.mass r) h
  if h.two<h.one ∧ positive y then some y else none

theorem edge_eq (r : Row) : edge r=partialStep r := by
  simp only [edge,projection,partialStep]
  have yes : (thresholds r).two<(thresholds r).one ↔ (1:ℤ)∈raw r := by
    rw [threshold_values]
    exact (RankGapProjection.unit _).symm
  simp only [yes]

end NineArithmeticStep
