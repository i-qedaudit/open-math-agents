import DyadicStateCuts

/-! Multiplicities and all cumulative ties at the seven exceptional steps. -/
namespace DyadicPatternFacts
open LiftBags LiftRegular DyadicStateCuts DyadicSparseCore DyadicCyclePatterns KaprekarCoreCuts KaprekarCutPairs

private theorem mass0 (p : ℕ) : (state (maximum p) 1 (start p)).card=2*maximum p+29 := by
  apply mass (by have := base_pos p; omega)
  rfl

theorem proper0 (p : ℕ) : properCore (maximum p) (state (maximum p) 1 (start p)) := by
  apply proper_two (by have := base_pos p; omega) (j:=1) (by decide) (by unfold maximum; omega)
  · rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
    simp (disch := omega) [start,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_pos,if_neg]
  · have top : (state (maximum p) 1 (start p)).count (maximum p:ℤ)=7 := by
      rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
      simp (disch := omega) [start,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_neg]
    rw [top]
    decide

set_option maxHeartbeats 1000000 in
theorem clean0 (p : ℕ) : ties (maximum p) (state (maximum p) 1 (start p))=∅ := by
  apply PositiveCoreCuts.even_clean (bounded_state (by have := base_pos p; omega) 1 (start p))
  · intro i lo hi
    rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
    simp (disch := omega) only [start,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    unfold maximum at hi
    by_cases d : i=(4*p+16)
    · simp (disch := omega) [if_pos,if_neg]
    simp (disch := omega) [if_pos,if_neg]
  · rw [mass0]
    omega

private theorem mass1 (p : ℕ) : (state (maximum p) 1 spread).card=2*maximum p+29 := by
  apply mass (by have := base_pos p; omega)
  rfl

theorem proper1 (p : ℕ) : properCore (maximum p) (state (maximum p) 1 spread) := by
  apply proper_two (by have := base_pos p; omega) (j:=4) (by decide) (by unfold maximum; omega)
  · rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
    simp (disch := omega) [spread,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_pos,if_neg]
  · have top : (state (maximum p) 1 spread).count (maximum p:ℤ)=19 := by
      rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
      simp (disch := omega) [spread,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_neg]
    rw [top]
    decide

set_option maxHeartbeats 1000000 in
theorem clean1 (p : ℕ) : ties (maximum p) (state (maximum p) 1 spread)=∅ := by
  apply PositiveCoreCuts.even_clean (bounded_state (by have := base_pos p; omega) 1 spread)
  · intro i lo hi
    rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
    simp (disch := omega) only [spread,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    unfold maximum at hi
    by_cases d : i=1
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=2
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=3
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(8*p+29)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(8*p+30)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(8*p+31)
    · simp (disch := omega) [if_pos,if_neg]
    simp (disch := omega) [if_pos,if_neg]
  · rw [mass1]
    omega

private theorem mass2 (p : ℕ) : (state (maximum p) 1 (quarter p)).card=2*maximum p+29 := by
  apply mass (by have := base_pos p; omega)
  rfl

theorem proper2 (p : ℕ) : properCore (maximum p) (state (maximum p) 1 (quarter p)) := by
  apply proper_two (by have := base_pos p; omega) (j:=1) (by decide) (by unfold maximum; omega)
  · rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
    simp (disch := omega) [quarter,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_pos,if_neg]
  · have top : (state (maximum p) 1 (quarter p)).count (maximum p:ℤ)=5 := by
      rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
      simp (disch := omega) [quarter,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_neg]
    rw [top]
    decide

set_option maxHeartbeats 2000000 in
private theorem prefix2 (p i : ℕ) (lt : i < maximum p) :
    (0 ≤ i ∧ i < (2*p+8) ∧ corePrefix (state (maximum p) 1 (quarter p)) i=2*i+0) ∨
    ((2*p+8) ≤ i ∧ i < (4*p+16) ∧ corePrefix (state (maximum p) 1 (quarter p)) i=2*i+9) ∨
    ((4*p+16) ≤ i ∧ i < (6*p+24) ∧ corePrefix (state (maximum p) 1 (quarter p)) i=2*i+17) ∨
    ((6*p+24) ≤ i ∧ i < (8*p+32) ∧ corePrefix (state (maximum p) 1 (quarter p)) i=2*i+26) := by
  rw [low_state lt]
  unfold maximum at lt
  simp (disch := omega) only [quarter,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.countP_add,copies_prefix,singleton_prefix,Multiset.countP_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h : i < (2*p+8)
  · simp (disch := omega) [if_neg]; omega
  by_cases h : i < (4*p+16)
  · simp (disch := omega) [if_pos,if_neg]; omega
  by_cases h : i < (6*p+24)
  · simp (disch := omega) [if_pos,if_neg]; omega
  simp (disch := omega) [if_pos,if_neg]; omega

theorem clean2 (p : ℕ) : ties (maximum p) (state (maximum p) 1 (quarter p))=∅ := by
  ext ⟨i,j⟩
  simp only [ties,mem_pairs,mass2,Finset.notMem_empty,iff_false]
  by_cases lim : i≤j ∧ j < maximum p
  · have a := prefix2 p i (by omega)
    have b := prefix2 p j lim.2
    unfold maximum at *
    rcases a with h0|h1|h2|h3 <;> rcases b with k0|k1|k2|k3 <;> omega
  · unfold maximum at *
    omega

private theorem mass3 (p : ℕ) : (state (maximum p) 1 (middle p)).card=2*maximum p+29 := by
  apply mass (by have := base_pos p; omega)
  rfl

theorem proper3 (p : ℕ) : properCore (maximum p) (state (maximum p) 1 (middle p)) := by
  apply proper_two (by have := base_pos p; omega) (j:=3) (by decide) (by unfold maximum; omega)
  · rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
    simp (disch := omega) [middle,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_pos,if_neg]
  · have top : (state (maximum p) 1 (middle p)).count (maximum p:ℤ)=5 := by
      rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
      simp (disch := omega) [middle,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_neg]
    rw [top]
    decide

set_option maxHeartbeats 1000000 in
theorem clean3 (p : ℕ) : ties (maximum p) (state (maximum p) 1 (middle p))=∅ := by
  apply PositiveCoreCuts.even_clean (bounded_state (by have := base_pos p; omega) 1 (middle p))
  · intro i lo hi
    rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
    simp (disch := omega) only [middle,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    unfold maximum at hi
    by_cases d : i=1
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=2
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(4*p+14)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(4*p+15)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(4*p+16)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(4*p+17)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(4*p+18)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(8*p+30)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(8*p+31)
    · simp (disch := omega) [if_pos,if_neg]
    simp (disch := omega) [if_pos,if_neg]
  · rw [mass3]
    omega

private theorem mass4 (p : ℕ) : (state (maximum p) 1 outerSpikes).card=2*maximum p+29 := by
  apply mass (by have := base_pos p; omega)
  rfl

theorem proper4 (p : ℕ) : properCore (maximum p) (state (maximum p) 1 outerSpikes) := by
  apply proper_two (by have := base_pos p; omega) (j:=2) (by decide) (by unfold maximum; omega)
  · rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
    simp (disch := omega) [outerSpikes,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_pos,if_neg]
  · have top : (state (maximum p) 1 outerSpikes).count (maximum p:ℤ)=7 := by
      rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
      simp (disch := omega) [outerSpikes,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_neg]
    rw [top]
    decide

set_option maxHeartbeats 1000000 in
theorem clean4 (p : ℕ) : ties (maximum p) (state (maximum p) 1 outerSpikes)=∅ := by
  apply PositiveCoreCuts.even_clean (bounded_state (by have := base_pos p; omega) 1 outerSpikes)
  · intro i lo hi
    rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
    simp (disch := omega) only [outerSpikes,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    unfold maximum at hi
    by_cases d : i=1
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=3
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=6
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(8*p+26)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(8*p+29)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(8*p+31)
    · simp (disch := omega) [if_pos,if_neg]
    simp (disch := omega) [if_pos,if_neg]
  · rw [mass4]
    omega

private theorem mass5 (p : ℕ) : (state (maximum p) 1 (eighthSpikes p)).card=2*maximum p+29 := by
  apply mass (by have := base_pos p; omega)
  rfl

theorem proper5 (p : ℕ) : properCore (maximum p) (state (maximum p) 1 (eighthSpikes p)) := by
  apply proper_two (by have := base_pos p; omega) (j:=1) (by decide) (by unfold maximum; omega)
  · rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
    simp (disch := omega) [eighthSpikes,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_pos,if_neg]
  · have top : (state (maximum p) 1 (eighthSpikes p)).count (maximum p:ℤ)=3 := by
      rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
      simp (disch := omega) [eighthSpikes,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_neg]
    rw [top]
    decide

set_option maxHeartbeats 2000000 in
private theorem prefix5 (p i : ℕ) (lt : i < maximum p) :
    (0 ≤ i ∧ i < (p+4) ∧ corePrefix (state (maximum p) 1 (eighthSpikes p)) i=2*i+0) ∨
    ((p+4) ≤ i ∧ i < (3*p+12) ∧ corePrefix (state (maximum p) 1 (eighthSpikes p)) i=2*i+9) ∨
    ((3*p+12) ≤ i ∧ i < (4*p+16) ∧ corePrefix (state (maximum p) 1 (eighthSpikes p)) i=2*i+10) ∨
    ((4*p+16) ≤ i ∧ i < (5*p+20) ∧ corePrefix (state (maximum p) 1 (eighthSpikes p)) i=2*i+18) ∨
    ((5*p+20) ≤ i ∧ i < (7*p+28) ∧ corePrefix (state (maximum p) 1 (eighthSpikes p)) i=2*i+19) ∨
    ((7*p+28) ≤ i ∧ i < (8*p+32) ∧ corePrefix (state (maximum p) 1 (eighthSpikes p)) i=2*i+28) := by
  rw [low_state lt]
  unfold maximum at lt
  simp (disch := omega) only [eighthSpikes,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.countP_add,copies_prefix,singleton_prefix,Multiset.countP_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h : i < (p+4)
  · simp (disch := omega) [if_neg]; omega
  by_cases h : i < (3*p+12)
  · simp (disch := omega) [if_pos,if_neg]; omega
  by_cases h : i < (4*p+16)
  · simp (disch := omega) [if_pos,if_neg]; omega
  by_cases h : i < (5*p+20)
  · simp (disch := omega) [if_pos,if_neg]; omega
  by_cases h : i < (7*p+28)
  · simp (disch := omega) [if_pos,if_neg]; omega
  simp (disch := omega) [if_pos,if_neg]; omega

theorem exceptional (p : ℕ) : ties (maximum p) (state (maximum p) 1 (eighthSpikes p))={(3*(p+4),5*(p+4))} := by
  ext ⟨i,j⟩
  simp only [ties,mem_pairs,mass5,Finset.mem_singleton,Prod.mk.injEq]
  by_cases lim : i≤j ∧ j < maximum p
  · have a := prefix5 p i (by omega)
    have b := prefix5 p j lim.2
    unfold maximum at *
    rcases a with h0|h1|h2|h3|h4|h5 <;> rcases b with k0|k1|k2|k3|k4|k5 <;> omega
  · unfold maximum at *
    omega

theorem exceptional_mass (p : ℕ) : corePrefix (state (maximum p) 1 (eighthSpikes p)) (3*(p+4))=6*(p+4)+10 := by
  have a := prefix5 p (3*(p+4)) (by unfold maximum; omega)
  rcases a with h0|h1|h2|h3|h4|h5 <;> omega

private theorem mass6 (p : ℕ) : (state (maximum p) 1 (neighbours p)).card=2*maximum p+29 := by
  apply mass (by have := base_pos p; omega)
  rfl

theorem proper6 (p : ℕ) : properCore (maximum p) (state (maximum p) 1 (neighbours p)) := by
  apply proper_two (by have := base_pos p; omega) (j:=2) (by decide) (by unfold maximum; omega)
  · rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
    simp (disch := omega) [neighbours,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_pos,if_neg]
  · have top : (state (maximum p) 1 (neighbours p)).count (maximum p:ℤ)=7 := by
      rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
      simp (disch := omega) [neighbours,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,if_neg]
    rw [top]
    decide

set_option maxHeartbeats 1000000 in
theorem clean6 (p : ℕ) : ties (maximum p) (state (maximum p) 1 (neighbours p))=∅ := by
  apply PositiveCoreCuts.even_clean (bounded_state (by have := base_pos p; omega) 1 (neighbours p))
  · intro i lo hi
    rw [state,Multiset.count_add,basal (by have := base_pos p; omega)]
    simp (disch := omega) only [neighbours,eighth,maximum,atoms,one_mul,pair_zero,pair_inside,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    unfold maximum at hi
    by_cases d : i=1
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(2*p+7)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(2*p+8)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(2*p+9)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(6*p+23)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(6*p+24)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(6*p+25)
    · simp (disch := omega) [if_pos,if_neg]
    by_cases d : i=(8*p+31)
    · simp (disch := omega) [if_pos,if_neg]
    simp (disch := omega) [if_pos,if_neg]
  · rw [mass6]
    omega

end DyadicPatternFacts
