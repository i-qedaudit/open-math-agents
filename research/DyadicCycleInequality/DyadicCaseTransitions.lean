import DyadicGapCase0
import DyadicGapCase1
import DyadicGapCase2
import DyadicGapCase3
import DyadicGapCase4
import DyadicGapCase5
import DyadicGapCase6
import DyadicCyclePatterns

/-! Identification of the run certificates with the symmetric sparse states. -/
namespace DyadicCaseTransitions
open LiftBags DyadicSparseCore DyadicCyclePatterns

set_option maxHeartbeats 2000000 in
theorem source0 (p : ℕ) : bag (RankRuns.word (DyadicGapCase0.source p))=state (maximum p) 1 (start p) := by
  ext d
  rw [RankRuns.count_word,state,Multiset.count_add,basal (by have := base_pos p; omega)]
  simp (disch := omega) only [DyadicGapCase0.source,start,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,
    Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,RankRuns.multiplicity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h0 : d < 1
  · simp (disch := omega) [if_neg]
  by_cases h1 : d < (4*(p:ℤ)+16)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h2 : d < (4*(p:ℤ)+17)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h3 : d < (8*(p:ℤ)+32)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h4 : d < (8*(p:ℤ)+33)
  · simp (disch := omega) [if_pos,if_neg]
  simp (disch := omega) [if_neg]

set_option maxHeartbeats 2000000 in
theorem source1 (p : ℕ) : bag (RankRuns.word (DyadicGapCase1.source p))=state (maximum p) 1 spread := by
  ext d
  rw [RankRuns.count_word,state,Multiset.count_add,basal (by have := base_pos p; omega)]
  simp (disch := omega) only [DyadicGapCase1.source,spread,maximum,atoms,one_mul,pair_zero,pair_inside,
    Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,RankRuns.multiplicity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h0 : d < 1
  · simp (disch := omega) [if_neg]
  by_cases h1 : d < 2
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h2 : d < 3
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h3 : d < 4
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h4 : d < (8*(p:ℤ)+29)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h5 : d < (8*(p:ℤ)+30)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h6 : d < (8*(p:ℤ)+31)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h7 : d < (8*(p:ℤ)+32)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h8 : d < (8*(p:ℤ)+33)
  · simp (disch := omega) [if_pos,if_neg]
  simp (disch := omega) [if_neg]

set_option maxHeartbeats 2000000 in
theorem source2 (p : ℕ) : bag (RankRuns.word (DyadicGapCase2.source p))=state (maximum p) 1 (quarter p) := by
  ext d
  rw [RankRuns.count_word,state,Multiset.count_add,basal (by have := base_pos p; omega)]
  simp (disch := omega) only [DyadicGapCase2.source,quarter,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,
    Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,RankRuns.multiplicity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h0 : d < 1
  · simp (disch := omega) [if_neg]
  by_cases h1 : d < (2*(p:ℤ)+8)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h2 : d < (2*(p:ℤ)+9)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h3 : d < (4*(p:ℤ)+16)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h4 : d < (4*(p:ℤ)+17)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h5 : d < (6*(p:ℤ)+24)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h6 : d < (6*(p:ℤ)+25)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h7 : d < (8*(p:ℤ)+32)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h8 : d < (8*(p:ℤ)+33)
  · simp (disch := omega) [if_pos,if_neg]
  simp (disch := omega) [if_neg]

set_option maxHeartbeats 2000000 in
theorem source3 (p : ℕ) : bag (RankRuns.word (DyadicGapCase3.source p))=state (maximum p) 1 (middle p) := by
  ext d
  rw [RankRuns.count_word,state,Multiset.count_add,basal (by have := base_pos p; omega)]
  simp (disch := omega) only [DyadicGapCase3.source,middle,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,
    Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,RankRuns.multiplicity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h0 : d < 1
  · simp (disch := omega) [if_neg]
  by_cases h1 : d < 2
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h2 : d < 3
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h3 : d < (4*(p:ℤ)+14)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h4 : d < (4*(p:ℤ)+15)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h5 : d < (4*(p:ℤ)+16)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h6 : d < (4*(p:ℤ)+17)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h7 : d < (4*(p:ℤ)+18)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h8 : d < (4*(p:ℤ)+19)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h9 : d < (8*(p:ℤ)+30)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h10 : d < (8*(p:ℤ)+31)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h11 : d < (8*(p:ℤ)+32)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h12 : d < (8*(p:ℤ)+33)
  · simp (disch := omega) [if_pos,if_neg]
  simp (disch := omega) [if_neg]

set_option maxHeartbeats 2000000 in
theorem source4 (p : ℕ) : bag (RankRuns.word (DyadicGapCase4.source p))=state (maximum p) 1 outerSpikes := by
  ext d
  rw [RankRuns.count_word,state,Multiset.count_add,basal (by have := base_pos p; omega)]
  simp (disch := omega) only [DyadicGapCase4.source,outerSpikes,maximum,atoms,one_mul,pair_zero,pair_inside,
    Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,RankRuns.multiplicity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h0 : d < 1
  · simp (disch := omega) [if_neg]
  by_cases h1 : d < 2
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h2 : d < 3
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h3 : d < 4
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h4 : d < 6
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h5 : d < 7
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h6 : d < (8*(p:ℤ)+26)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h7 : d < (8*(p:ℤ)+27)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h8 : d < (8*(p:ℤ)+29)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h9 : d < (8*(p:ℤ)+30)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h10 : d < (8*(p:ℤ)+31)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h11 : d < (8*(p:ℤ)+32)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h12 : d < (8*(p:ℤ)+33)
  · simp (disch := omega) [if_pos,if_neg]
  simp (disch := omega) [if_neg]

set_option maxHeartbeats 2000000 in
theorem source5 (p : ℕ) : bag (RankRuns.word (DyadicGapCase5.source p))=state (maximum p) 1 (eighthSpikes p) := by
  ext d
  rw [RankRuns.count_word,state,Multiset.count_add,basal (by have := base_pos p; omega)]
  simp (disch := omega) only [DyadicGapCase5.source,eighthSpikes,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,
    Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,RankRuns.multiplicity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h0 : d < 1
  · simp (disch := omega) [if_neg]
  by_cases h1 : d < ((p:ℤ)+4)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h2 : d < ((p:ℤ)+5)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h3 : d < (3*(p:ℤ)+12)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h4 : d < (3*(p:ℤ)+13)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h5 : d < (4*(p:ℤ)+16)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h6 : d < (4*(p:ℤ)+17)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h7 : d < (5*(p:ℤ)+20)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h8 : d < (5*(p:ℤ)+21)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h9 : d < (7*(p:ℤ)+28)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h10 : d < (7*(p:ℤ)+29)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h11 : d < (8*(p:ℤ)+32)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h12 : d < (8*(p:ℤ)+33)
  · simp (disch := omega) [if_pos,if_neg]
  simp (disch := omega) [if_neg]

set_option maxHeartbeats 2000000 in
theorem source6 (p : ℕ) : bag (RankRuns.word (DyadicGapCase6.source p))=state (maximum p) 1 (neighbours p) := by
  ext d
  rw [RankRuns.count_word,state,Multiset.count_add,basal (by have := base_pos p; omega)]
  simp (disch := omega) only [DyadicGapCase6.source,neighbours,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,
    Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,RankRuns.multiplicity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h0 : d < 1
  · simp (disch := omega) [if_neg]
  by_cases h1 : d < 2
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h2 : d < (2*(p:ℤ)+7)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h3 : d < (2*(p:ℤ)+8)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h4 : d < (2*(p:ℤ)+9)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h5 : d < (2*(p:ℤ)+10)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h6 : d < (6*(p:ℤ)+23)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h7 : d < (6*(p:ℤ)+24)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h8 : d < (6*(p:ℤ)+25)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h9 : d < (6*(p:ℤ)+26)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h10 : d < (8*(p:ℤ)+31)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h11 : d < (8*(p:ℤ)+32)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h12 : d < (8*(p:ℤ)+33)
  · simp (disch := omega) [if_pos,if_neg]
  simp (disch := omega) [if_neg]

set_option maxHeartbeats 2000000 in
theorem target1 (p : ℕ) : bag (RankRuns.word (DyadicGapCase1.target p))=state (maximum p) 1 firstTail := by
  ext d
  rw [RankRuns.count_word,state,Multiset.count_add,basal (by have := base_pos p; omega)]
  simp (disch := omega) only [DyadicGapCase1.target,firstTail,maximum,atoms,one_mul,pair_inside,
    Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,RankRuns.multiplicity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h0 : d < 1
  · simp (disch := omega) [if_neg]
  by_cases h1 : d < 2
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h2 : d < 3
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h3 : d < 4
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h4 : d < 5
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h5 : d < 6
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h6 : d < 7
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h7 : d < 9
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h8 : d < 10
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h9 : d < 12
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h10 : d < 13
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h11 : d < 15
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h12 : d < 16
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h13 : d < (8*(p:ℤ)+17)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h14 : d < (8*(p:ℤ)+18)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h15 : d < (8*(p:ℤ)+20)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h16 : d < (8*(p:ℤ)+21)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h17 : d < (8*(p:ℤ)+23)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h18 : d < (8*(p:ℤ)+24)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h19 : d < (8*(p:ℤ)+26)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h20 : d < (8*(p:ℤ)+27)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h21 : d < (8*(p:ℤ)+28)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h22 : d < (8*(p:ℤ)+29)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h23 : d < (8*(p:ℤ)+30)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h24 : d < (8*(p:ℤ)+31)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h25 : d < (8*(p:ℤ)+32)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h26 : d < (8*(p:ℤ)+33)
  · simp (disch := omega) [if_pos,if_neg]
  simp (disch := omega) [if_neg]

set_option maxHeartbeats 2000000 in
theorem target4 (p : ℕ) : bag (RankRuns.word (DyadicGapCase4.target p))=state (maximum p) 1 secondTail := by
  ext d
  rw [RankRuns.count_word,state,Multiset.count_add,basal (by have := base_pos p; omega)]
  simp (disch := omega) only [DyadicGapCase4.target,secondTail,maximum,atoms,one_mul,pair_inside,
    Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,RankRuns.multiplicity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h0 : d < 1
  · simp (disch := omega) [if_neg]
  by_cases h1 : d < 2
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h2 : d < 3
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h3 : d < 4
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h4 : d < 5
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h5 : d < 8
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h6 : d < 9
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h7 : d < 10
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h8 : d < 15
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h9 : d < 16
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h10 : d < (8*(p:ℤ)+17)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h11 : d < (8*(p:ℤ)+18)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h12 : d < (8*(p:ℤ)+23)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h13 : d < (8*(p:ℤ)+24)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h14 : d < (8*(p:ℤ)+25)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h15 : d < (8*(p:ℤ)+28)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h16 : d < (8*(p:ℤ)+29)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h17 : d < (8*(p:ℤ)+30)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h18 : d < (8*(p:ℤ)+31)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h19 : d < (8*(p:ℤ)+32)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h20 : d < (8*(p:ℤ)+33)
  · simp (disch := omega) [if_pos,if_neg]
  simp (disch := omega) [if_neg]

set_option maxHeartbeats 2000000 in
theorem target6 (p : ℕ) : bag (RankRuns.word (DyadicGapCase6.target p))=state (maximum p) 1 (thirdTail p) := by
  ext d
  rw [RankRuns.count_word,state,Multiset.count_add,basal (by have := base_pos p; omega)]
  simp (disch := omega) only [DyadicGapCase6.target,thirdTail,eighth,maximum,atoms,one_mul,pair_inside,
    Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,RankRuns.multiplicity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h0 : d < 1
  · simp (disch := omega) [if_neg]
  by_cases h1 : d < 2
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h2 : d < 3
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h3 : d < 5
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h4 : d < 6
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h5 : d < (4*(p:ℤ)+11)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h6 : d < (4*(p:ℤ)+12)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h7 : d < (4*(p:ℤ)+14)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h8 : d < (4*(p:ℤ)+15)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h9 : d < (4*(p:ℤ)+16)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h10 : d < (4*(p:ℤ)+17)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h11 : d < (4*(p:ℤ)+18)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h12 : d < (4*(p:ℤ)+19)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h13 : d < (4*(p:ℤ)+21)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h14 : d < (4*(p:ℤ)+22)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h15 : d < (8*(p:ℤ)+27)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h16 : d < (8*(p:ℤ)+28)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h17 : d < (8*(p:ℤ)+30)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h18 : d < (8*(p:ℤ)+31)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h19 : d < (8*(p:ℤ)+32)
  · simp (disch := omega) [if_pos,if_neg]
  by_cases h20 : d < (8*(p:ℤ)+33)
  · simp (disch := omega) [if_pos,if_neg]
  simp (disch := omega) [if_neg]

theorem step0 (p : ℕ) : ready (maximum p) (state (maximum p) 1 (start p)) ∧
    advance (maximum p) (state (maximum p) 1 (start p))=state (maximum p) 1 spread := by
  have t := DyadicGapCase0.step p
  rw [source0 p] at t
  exact ⟨t.1,t.2.trans (source1 p)⟩

theorem step1 (p : ℕ) : ready (maximum p) (state (maximum p) 1 spread) ∧
    advance (maximum p) (state (maximum p) 1 spread)=state (maximum p) 1 firstTail := by
  have t := DyadicGapCase1.step p
  rw [source1 p,target1 p] at t
  exact t

theorem step2 (p : ℕ) : ready (maximum p) (state (maximum p) 1 (quarter p)) ∧
    advance (maximum p) (state (maximum p) 1 (quarter p))=state (maximum p) 1 (middle p) := by
  have t := DyadicGapCase2.step p
  rw [source2 p] at t
  exact ⟨t.1,t.2.trans (source3 p)⟩

theorem step3 (p : ℕ) : ready (maximum p) (state (maximum p) 1 (middle p)) ∧
    advance (maximum p) (state (maximum p) 1 (middle p))=state (maximum p) 1 outerSpikes := by
  have t := DyadicGapCase3.step p
  rw [source3 p] at t
  exact ⟨t.1,t.2.trans (source4 p)⟩

theorem step4 (p : ℕ) : ready (maximum p) (state (maximum p) 1 outerSpikes) ∧
    advance (maximum p) (state (maximum p) 1 outerSpikes)=state (maximum p) 1 secondTail := by
  have t := DyadicGapCase4.step p
  rw [source4 p,target4 p] at t
  exact t

theorem step5 (p : ℕ) : ready (maximum p) (state (maximum p) 1 (eighthSpikes p)) ∧
    advance (maximum p) (state (maximum p) 1 (eighthSpikes p))=state (maximum p) 1 (neighbours p) := by
  have t := DyadicGapCase5.step p
  rw [source5 p] at t
  exact ⟨t.1,t.2.trans (source6 p)⟩

theorem step6 (p : ℕ) : ready (maximum p) (state (maximum p) 1 (neighbours p)) ∧
    advance (maximum p) (state (maximum p) 1 (neighbours p))=state (maximum p) 1 (thirdTail p) := by
  have t := DyadicGapCase6.step p
  rw [source6 p,target6 p] at t
  exact t

end DyadicCaseTransitions
