import RankRunStep

/-! An exceptional transition of the excess-thirty dyadic family. -/
namespace DyadicGapCase0
open RankRuns LiftCore LiftBags

def source (p : ℕ) : List Run :=
  [⟨1,(4*p+15),2⟩,
   ⟨(4*(p:ℤ)+16),1,26⟩,
   ⟨(4*(p:ℤ)+17),(4*p+15),2⟩,
   ⟨(8*(p:ℤ)+32),1,7⟩]

def gaps (p : ℕ) : List Run :=
  [⟨(-8*(p:ℤ)-31),3,2⟩,
   ⟨(-8*(p:ℤ)-28),(8*p+25),1⟩,
   ⟨(-3),3,2⟩,
   ⟨0,1,19⟩,
   ⟨1,3,2⟩,
   ⟨4,(8*p+25),1⟩,
   ⟨(8*(p:ℤ)+29),3,2⟩]

def target (p : ℕ) : List Run :=
  [⟨1,3,4⟩,
   ⟨4,(8*p+25),2⟩,
   ⟨(8*(p:ℤ)+29),3,4⟩,
   ⟨(8*(p:ℤ)+32),1,19⟩]

private theorem source_fit (p : ℕ) : fit 1 (8*(p:ℤ)+32) (source p) := by
  simp only [source,fit,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  repeat' apply And.intro
  all_goals first | trivial | omega

private theorem gaps_fit (p : ℕ) : fit (1-(8*(p:ℤ)+32)) (8*(p:ℤ)+32-1) (gaps p) := by
  simp only [gaps,fit,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  repeat' apply And.intro
  all_goals first | trivial | omega

private theorem target_fit (p : ℕ) : fit 1 (8*(p:ℤ)+32) (target p) := by
  simp only [target,fit,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  repeat' apply And.intro
  all_goals first | trivial | omega

private theorem gapsAt0 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-31)≤d) (hi : d < (-8*(p:ℤ)-28)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 0) ⟨(-8*(p:ℤ)-31),3,2⟩ ((gaps p).drop 1) (gaps_fit p)
  change (-8*(p:ℤ)-31)≤d ∧ d < (-8*(p:ℤ)-31)+(3:ℕ)
  push_cast
  omega

private theorem gapsAt1 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-28)≤d) (hi : d < (-3)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 1) ⟨(-8*(p:ℤ)-28),(8*p+25),1⟩ ((gaps p).drop 2) (gaps_fit p)
  change (-8*(p:ℤ)-28)≤d ∧ d < (-8*(p:ℤ)-28)+((8*p+25):ℕ)
  push_cast
  omega

private theorem gapsAt2 (p : ℕ) (d : ℤ) (lo : (-3)≤d) (hi : d < 0) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 2) ⟨(-3),3,2⟩ ((gaps p).drop 3) (gaps_fit p)
  change (-3)≤d ∧ d < (-3)+(3:ℕ)
  push_cast
  omega

private theorem gapsAt3 (p : ℕ) (d : ℤ) (lo : 0≤d) (hi : d < 1) :
    multiplicity d (gaps p)=19 := by
  apply multiplicity_at ((gaps p).take 3) ⟨0,1,19⟩ ((gaps p).drop 4) (gaps_fit p)
  change 0≤d ∧ d < 0+(1:ℕ)
  push_cast
  omega

private theorem gapsAt4 (p : ℕ) (d : ℤ) (lo : 1≤d) (hi : d < 4) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 4) ⟨1,3,2⟩ ((gaps p).drop 5) (gaps_fit p)
  change 1≤d ∧ d < 1+(3:ℕ)
  push_cast
  omega

private theorem gapsAt5 (p : ℕ) (d : ℤ) (lo : 4≤d) (hi : d < (8*(p:ℤ)+29)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 5) ⟨4,(8*p+25),1⟩ ((gaps p).drop 6) (gaps_fit p)
  change 4≤d ∧ d < 4+((8*p+25):ℕ)
  push_cast
  omega

private theorem gapsAt6 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+29)≤d) (hi : d < (8*(p:ℤ)+32)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 6) ⟨(8*(p:ℤ)+29),3,2⟩ ((gaps p).drop 7) (gaps_fit p)
  change (8*(p:ℤ)+29)≤d ∧ d < (8*(p:ℤ)+29)+(3:ℕ)
  push_cast
  omega

private theorem targetAt0 (p : ℕ) (d : ℤ) (lo : 1≤d) (hi : d < 4) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 0) ⟨1,3,4⟩ ((target p).drop 1) (target_fit p)
  change 1≤d ∧ d < 1+(3:ℕ)
  push_cast
  omega

private theorem targetAt1 (p : ℕ) (d : ℤ) (lo : 4≤d) (hi : d < (8*(p:ℤ)+29)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 1) ⟨4,(8*p+25),2⟩ ((target p).drop 2) (target_fit p)
  change 4≤d ∧ d < 4+((8*p+25):ℕ)
  push_cast
  omega

private theorem targetAt2 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+29)≤d) (hi : d < (8*(p:ℤ)+32)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 2) ⟨(8*(p:ℤ)+29),3,4⟩ ((target p).drop 3) (target_fit p)
  change (8*(p:ℤ)+29)≤d ∧ d < (8*(p:ℤ)+29)+(3:ℕ)
  push_cast
  omega

private theorem targetAt3 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+32)≤d) (hi : d < (8*(p:ℤ)+33)) :
    multiplicity d (target p)=19 := by
  apply multiplicity_at ((target p).take 3) ⟨(8*(p:ℤ)+32),1,19⟩ ((target p).drop 4) (target_fit p)
  change (8*(p:ℤ)+32)≤d ∧ d < (8*(p:ℤ)+32)+(1:ℕ)
  push_cast
  omega


private theorem source0 (p i : ℕ) (lo : 0 ≤ i) (hi : i < (8*p+30)) :
    value (source p) i=1+(((i-0)/2:ℕ):ℤ) := by
  have off : total ((source p).take 0)=0 := by norm_num [source,total,span,List.take]
  have parts : ((source p).take 0)++⟨1,(4*p+15),2⟩::((source p).drop 1)=source p := by rfl
  have h := value_at ((source p).take 0) ⟨1,(4*p+15),2⟩ ((source p).drop 1) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source1 (p i : ℕ) (lo : (8*p+30) ≤ i) (hi : i < (8*p+56)) :
    value (source p) i=(4*(p:ℤ)+16)+(((i-(8*p+30))/26:ℕ):ℤ) := by
  have off : total ((source p).take 1)=(8*p+30) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 1)++⟨(4*(p:ℤ)+16),1,26⟩::((source p).drop 2)=source p := by rfl
  have h := value_at ((source p).take 1) ⟨(4*(p:ℤ)+16),1,26⟩ ((source p).drop 2) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source2 (p i : ℕ) (lo : (8*p+56) ≤ i) (hi : i < (16*p+86)) :
    value (source p) i=(4*(p:ℤ)+17)+(((i-(8*p+56))/2:ℕ):ℤ) := by
  have off : total ((source p).take 2)=(8*p+56) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 2)++⟨(4*(p:ℤ)+17),(4*p+15),2⟩::((source p).drop 3)=source p := by rfl
  have h := value_at ((source p).take 2) ⟨(4*(p:ℤ)+17),(4*p+15),2⟩ ((source p).drop 3) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source3 (p i : ℕ) (lo : (16*p+86) ≤ i) (hi : i < (16*p+93)) :
    value (source p) i=(8*(p:ℤ)+32)+(((i-(16*p+86))/7:ℕ):ℤ) := by
  have off : total ((source p).take 3)=(16*p+86) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 3)++⟨(8*(p:ℤ)+32),1,7⟩::((source p).drop 4)=source p := by rfl
  have h := value_at ((source p).take 3) ⟨(8*(p:ℤ)+32),1,7⟩ ((source p).drop 4) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps0 (p i : ℕ) (lo : 0 ≤ i) (hi : i < 6) :
    value (gaps p) i=(-8*(p:ℤ)-31)+(((i-0)/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 0)=0 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 0)++⟨(-8*(p:ℤ)-31),3,2⟩::((gaps p).drop 1)=gaps p := by rfl
  have h := value_at ((gaps p).take 0) ⟨(-8*(p:ℤ)-31),3,2⟩ ((gaps p).drop 1) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps1 (p i : ℕ) (lo : 6 ≤ i) (hi : i < (8*p+31)) :
    value (gaps p) i=(-8*(p:ℤ)-28)+(((i-6)/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 1)=6 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 1)++⟨(-8*(p:ℤ)-28),(8*p+25),1⟩::((gaps p).drop 2)=gaps p := by rfl
  have h := value_at ((gaps p).take 1) ⟨(-8*(p:ℤ)-28),(8*p+25),1⟩ ((gaps p).drop 2) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps2 (p i : ℕ) (lo : (8*p+31) ≤ i) (hi : i < (8*p+37)) :
    value (gaps p) i=(-3)+(((i-(8*p+31))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 2)=(8*p+31) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 2)++⟨(-3),3,2⟩::((gaps p).drop 3)=gaps p := by rfl
  have h := value_at ((gaps p).take 2) ⟨(-3),3,2⟩ ((gaps p).drop 3) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps3 (p i : ℕ) (lo : (8*p+37) ≤ i) (hi : i < (8*p+56)) :
    value (gaps p) i=0+(((i-(8*p+37))/19:ℕ):ℤ) := by
  have off : total ((gaps p).take 3)=(8*p+37) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 3)++⟨0,1,19⟩::((gaps p).drop 4)=gaps p := by rfl
  have h := value_at ((gaps p).take 3) ⟨0,1,19⟩ ((gaps p).drop 4) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps4 (p i : ℕ) (lo : (8*p+56) ≤ i) (hi : i < (8*p+62)) :
    value (gaps p) i=1+(((i-(8*p+56))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 4)=(8*p+56) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 4)++⟨1,3,2⟩::((gaps p).drop 5)=gaps p := by rfl
  have h := value_at ((gaps p).take 4) ⟨1,3,2⟩ ((gaps p).drop 5) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps5 (p i : ℕ) (lo : (8*p+62) ≤ i) (hi : i < (16*p+87)) :
    value (gaps p) i=4+(((i-(8*p+62))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 5)=(8*p+62) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 5)++⟨4,(8*p+25),1⟩::((gaps p).drop 6)=gaps p := by rfl
  have h := value_at ((gaps p).take 5) ⟨4,(8*p+25),1⟩ ((gaps p).drop 6) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps6 (p i : ℕ) (lo : (16*p+87) ≤ i) (hi : i < (16*p+93)) :
    value (gaps p) i=(8*(p:ℤ)+29)+(((i-(16*p+87))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 6)=(16*p+87) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 6)++⟨(8*(p:ℤ)+29),3,2⟩::((gaps p).drop 7)=gaps p := by rfl
  have h := value_at ((gaps p).take 6) ⟨(8*(p:ℤ)+29),3,2⟩ ((gaps p).drop 7) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

theorem rank_identity (p i : ℕ) (hi : i<total (source p)) :
    value (source p) (total (source p)-1-i)-value (source p) i = -value (gaps p) i := by
  have size : total (source p)=16*p+93 := by simp [source,total,span]; omega
  rw [size] at hi ⊢
  by_cases cut0 : i < 6
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source0 p i (by omega) (by omega),gaps0 p i (by omega) (by omega)]; omega
  by_cases cut1 : i < 7
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source0 p i (by omega) (by omega),gaps1 p i (by omega) (by omega)]; omega
  by_cases cut2 : i < (8*p+30)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source0 p i (by omega) (by omega),gaps1 p i (by omega) (by omega)]; omega
  by_cases cut3 : i < (8*p+31)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps1 p i (by omega) (by omega)]; omega
  by_cases cut4 : i < (8*p+37)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps2 p i (by omega) (by omega)]; omega
  by_cases cut5 : i < (8*p+56)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps3 p i (by omega) (by omega)]; omega
  by_cases cut6 : i < (8*p+62)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps4 p i (by omega) (by omega)]; omega
  by_cases cut7 : i < (8*p+63)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps5 p i (by omega) (by omega)]; omega
  by_cases cut8 : i < (16*p+86)
  · rw [source0 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps5 p i (by omega) (by omega)]; omega
  by_cases cut9 : i < (16*p+87)
  · rw [source0 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps5 p i (by omega) (by omega)]; omega
  rw [source0 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps6 p i (by omega) (by omega)]; omega

set_option maxHeartbeats 2000000 in
theorem step (p : ℕ) :
    ready (8*p+32:ℕ) (bag (word (source p))) ∧
      advance (8*p+32:ℕ) (bag (word (source p)))=bag (word (target p)) := by
  apply RankRunStep.transition (B:=8*p+32) (by omega) _ (gaps p) _
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using source_fit p
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using gaps_fit p
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using target_fit p
  · simp only [source,gaps,total,span]
    omega
  · exact rank_identity p
  · rw [gapsAt2 p (-1) (by omega) (by omega)]
    decide
  intro j lo hi
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hi ⊢
  by_cases c0 : j < 4
  · rw [targetAt0 p (j) (by omega) (by omega), if_neg (by omega), gapsAt2 p (-j) (by omega) (by omega), gapsAt6 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c1 : j < (8*(p:ℤ)+29)
  · rw [targetAt1 p (j) (by omega) (by omega), if_neg (by omega), gapsAt1 p (-j) (by omega) (by omega), gapsAt5 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c2 : j < (8*(p:ℤ)+32)
  · rw [targetAt2 p (j) (by omega) (by omega), if_neg (by omega), gapsAt0 p (-j) (by omega) (by omega), gapsAt4 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  rw [targetAt3 p (j) (by omega) (by omega), if_pos (by omega), gapsAt3 p (0) (by omega) (by omega)]

end DyadicGapCase0
