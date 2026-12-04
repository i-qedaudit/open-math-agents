import NineArithmeticStep
import NineCensusTable

/-! The cut in the finite catalogue, expressed in ordinary digit counts. -/
namespace NineCensusCuts
open NineWidthCore NineArithmeticStep NineCensusTable PeriodicCoreFrame RegularCycleCore
open OddFixedFrame KaprekarCoreCuts KaprekarCutPairs

def tied (r : Row) := (List.range 8).any (fun i => (List.range 8).any (fun j =>
  decide (i≤j ∧ cumulative r i+cumulative r j=mass r)))

def marked : Row := ⟨2,5,2,2,13⟩

theorem decode_prefix (r : Row) (i : ℕ) : corePrefix (decode r) i=cumulative r i := by
  rw [←prefix_value,←encoded]
  rfl

theorem tie_iff (r : Row) :
    tied r=true ↔ ∃ i j : ℕ, i≤j ∧ j<8 ∧ cumulative r i+cumulative r j=mass r := by
  simp only [tied,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,j,hj,le,eq⟩
    exact ⟨i,j,le,hj,eq⟩
  · rintro ⟨i,j,le,hj,eq⟩
    exact ⟨i,by omega,j,hj,le,eq⟩

theorem digit_tie {n : ℕ} (cycle : RegularCycle 8 n) :
    ¬FixedCounter.inequality 9 n ↔ tied (read (core 8 n))=true := by
  let r := read (core 8 n)
  have frame : hist 8 n=outer 8 ((hist 8 n).count 0) (decode r) :=
    (form (by decide) cycle).2.1.trans (congrArg _ (represents cycle))
  have pairsEq := frame_pairs frame
  have count : (decode r).card=mass r := NineTable.card_profile ..
  have integral : FixedCounter.inequality 9 n ↔ digitPairs 8 n=∅ := (empty_iff 8 n).symm
  rw [integral]
  change digitPairs 8 n≠∅ ↔ tied r=true
  rw [←Finset.nonempty_iff_ne_empty,pairsEq,count,tie_iff]
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    obtain ⟨le,lt,eq⟩ := mem_pairs.mp h
    exact ⟨i,j,le,lt,by simpa only [decode_prefix] using eq⟩
  · rintro ⟨i,j,le,lt,eq⟩
    exact ⟨(i,j),mem_pairs.mpr ⟨le,lt,by simpa only [decode_prefix] using eq⟩⟩

private def uniqueAt (M : ℕ) := (cycles M).all (fun l => l.all (fun r => !tied r || r==marked))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : (List.range 34).all uniqueAt=true := by decide +kernel

theorem unique {r : Row} (small : mass r≤33) (inside : listed r=true) (fail : tied r=true) : r=marked := by
  obtain ⟨l,hl,mem⟩ := List.any_eq_true.mp inside
  have h := List.all_eq_true.mp checked _ (List.mem_range.mpr (show mass r<34 by omega))
  have test := List.all_eq_true.mp (List.all_eq_true.mp h l hl) r (List.contains_iff_mem.mp mem)
  simpa [fail] using test

end NineCensusCuts
