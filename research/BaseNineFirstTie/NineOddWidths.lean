import NineCensusRealization

/-! An equality at every odd width at least 35, with exact cuts and multiplicities. -/
namespace NineOddWidths
open KaprekarDigits NineWidthCore NineCensusTable NineCensusCuts NinePeriodicCensus NineCensusVerified
open OddFixedFrame RegularCycleCore KaprekarCoreCuts

theorem marked_iff {n : ℕ} (cycle : RegularCycle 8 n) (bound : mass (row n)≤33) :
    ¬FixedCounter.inequality 9 n ↔ row n=marked := by
  rw [digit_tie cycle]
  change tied (row n)=true ↔ _
  constructor
  · exact unique bound (catalogue_at_mass cycle bound)
  · intro eq
    rw [eq]
    decide

theorem cut_of_frame {s n : ℕ} (frame : hist 8 n=outer 8 s (decode marked)) :
    digitPairs 8 n={(5,7)} ∧
    (Nat.digits 9 n).countP (fun d => decide (d≤5))=s+13 ∧
    (Nat.digits 9 n).countP (fun d => decide (8≤d))=s+13 := by
  have total : (decode marked).card=33 := NineTable.card_profile ..
  have low : corePrefix (decode marked) 5=13 := decode_prefix marked 5
  have before : corePrefix (decode marked) 7=20 := decode_prefix marked 7
  have sum := complement (decode marked) 7
  rw [before,total] at sum
  have tail : (decode marked).countP (fun d => ((7:ℕ):ℤ)<d)=13 := by omega
  have ranges := frame_ranges (i:=5) (j:=7) frame (by decide) (by decide)
  rw [low,tail] at ranges
  refine ⟨?_,ranges.1,ranges.2⟩
  rw [frame_pairs frame,total]
  have same : corePrefix (decode marked)=NineArithmeticStep.cumulative marked := funext (decode_prefix marked)
  rw [same]
  decide +kernel

private def orbit : List Row :=
  [marked,⟨4,5,4,4,3⟩,⟨6,2,6,4,1⟩,⟨2,10,2,2,3⟩,⟨3,2,4,14,1⟩]

theorem family {s : ℕ} (hs : 0<s) : ∃ n : ℕ, RegularCycle 8 n ∧
    (Nat.digits 9 n).length=33+2*s ∧ Function.minimalPeriod (step 9) n=5 ∧
    digitPairs 8 n={(5,7)} ∧ ¬FixedCounter.inequality 9 n ∧
    (Nat.digits 9 n).countP (fun d => decide (d≤5))=s+13 ∧
    (Nat.digits 9 n).countP (fun d => decide (8≤d))=s+13 := by
  have member : orbit∈cycles 33 := by decide
  obtain ⟨n,cy,frame,least⟩ := (NineCensusRealization.realizes (by decide) member hs ⟨0,by decide⟩).exists
  change hist 8 n=outer 8 s (decode marked) at frame
  have cuts := cut_of_frame frame
  have total : (decode marked).card=33 := NineTable.card_profile ..
  have size := congrArg Multiset.card frame
  have width : (Nat.digits 9 n).length=s+33+s := by
    simpa [hist,KaprekarNatural.digits,outer,total] using size
  have fail : ¬FixedCounter.inequality 9 n := by
    intro ok
    have empty := (empty_iff 8 n).mpr ok
    rw [cuts.1] at empty
    simp at empty
  exact ⟨n,cy,by omega,least,cuts.1,fail,cuts.2⟩

theorem odd_spectrum {W : ℕ} (odd : Odd W) :
    (∃ n : ℕ, RegularCycle 8 n ∧ (Nat.digits 9 n).length=W ∧ ¬FixedCounter.inequality 9 n) ↔ 35≤W := by
  constructor
  · intro h
    exact NineFirstTie.least_width.2 h
  · intro le
    obtain ⟨k,e⟩ := odd
    have hs : 0<k-16 := by omega
    obtain ⟨n,cy,width,_,_,fail,_⟩ := family hs
    exact ⟨n,cy,by omega,fail⟩

end NineOddWidths
