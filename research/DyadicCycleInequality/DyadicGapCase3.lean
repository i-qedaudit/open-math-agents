import RankRunStep

/-! An exceptional transition of the excess-thirty dyadic family. -/
namespace DyadicGapCase3
open RankRuns LiftCore LiftBags

def source (p : ℕ) : List Run :=
  [⟨1,2,4⟩,
   ⟨3,(4*p+11),2⟩,
   ⟨(4*(p:ℤ)+14),2,4⟩,
   ⟨(4*(p:ℤ)+16),1,12⟩,
   ⟨(4*(p:ℤ)+17),2,4⟩,
   ⟨(4*(p:ℤ)+19),(4*p+11),2⟩,
   ⟨(8*(p:ℤ)+30),2,4⟩,
   ⟨(8*(p:ℤ)+32),1,5⟩]

def gaps (p : ℕ) : List Run :=
  [⟨(-8*(p:ℤ)-31),1,4⟩,
   ⟨(-8*(p:ℤ)-30),1,1⟩,
   ⟨(-8*(p:ℤ)-29),1,3⟩,
   ⟨(-8*(p:ℤ)-28),2,1⟩,
   ⟨(-8*(p:ℤ)-26),1,2⟩,
   ⟨(-8*(p:ℤ)-25),(8*p+19),1⟩,
   ⟨(-6),1,2⟩,
   ⟨(-5),2,1⟩,
   ⟨(-3),1,3⟩,
   ⟨(-2),1,1⟩,
   ⟨(-1),1,4⟩,
   ⟨0,1,7⟩,
   ⟨1,1,4⟩,
   ⟨2,1,1⟩,
   ⟨3,1,3⟩,
   ⟨4,2,1⟩,
   ⟨6,1,2⟩,
   ⟨7,(8*p+19),1⟩,
   ⟨(8*(p:ℤ)+26),1,2⟩,
   ⟨(8*(p:ℤ)+27),2,1⟩,
   ⟨(8*(p:ℤ)+29),1,3⟩,
   ⟨(8*(p:ℤ)+30),1,1⟩,
   ⟨(8*(p:ℤ)+31),1,4⟩]

def target (p : ℕ) : List Run :=
  [⟨1,1,8⟩,
   ⟨2,1,2⟩,
   ⟨3,1,6⟩,
   ⟨4,2,2⟩,
   ⟨6,1,4⟩,
   ⟨7,(8*p+19),2⟩,
   ⟨(8*(p:ℤ)+26),1,4⟩,
   ⟨(8*(p:ℤ)+27),2,2⟩,
   ⟨(8*(p:ℤ)+29),1,6⟩,
   ⟨(8*(p:ℤ)+30),1,2⟩,
   ⟨(8*(p:ℤ)+31),1,8⟩,
   ⟨(8*(p:ℤ)+32),1,7⟩]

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

private theorem gapsAt0 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-31)≤d) (hi : d < (-8*(p:ℤ)-30)) :
    multiplicity d (gaps p)=4 := by
  apply multiplicity_at ((gaps p).take 0) ⟨(-8*(p:ℤ)-31),1,4⟩ ((gaps p).drop 1) (gaps_fit p)
  change (-8*(p:ℤ)-31)≤d ∧ d < (-8*(p:ℤ)-31)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt1 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-30)≤d) (hi : d < (-8*(p:ℤ)-29)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 1) ⟨(-8*(p:ℤ)-30),1,1⟩ ((gaps p).drop 2) (gaps_fit p)
  change (-8*(p:ℤ)-30)≤d ∧ d < (-8*(p:ℤ)-30)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt2 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-29)≤d) (hi : d < (-8*(p:ℤ)-28)) :
    multiplicity d (gaps p)=3 := by
  apply multiplicity_at ((gaps p).take 2) ⟨(-8*(p:ℤ)-29),1,3⟩ ((gaps p).drop 3) (gaps_fit p)
  change (-8*(p:ℤ)-29)≤d ∧ d < (-8*(p:ℤ)-29)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt3 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-28)≤d) (hi : d < (-8*(p:ℤ)-26)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 3) ⟨(-8*(p:ℤ)-28),2,1⟩ ((gaps p).drop 4) (gaps_fit p)
  change (-8*(p:ℤ)-28)≤d ∧ d < (-8*(p:ℤ)-28)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt4 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-26)≤d) (hi : d < (-8*(p:ℤ)-25)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 4) ⟨(-8*(p:ℤ)-26),1,2⟩ ((gaps p).drop 5) (gaps_fit p)
  change (-8*(p:ℤ)-26)≤d ∧ d < (-8*(p:ℤ)-26)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt5 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-25)≤d) (hi : d < (-6)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 5) ⟨(-8*(p:ℤ)-25),(8*p+19),1⟩ ((gaps p).drop 6) (gaps_fit p)
  change (-8*(p:ℤ)-25)≤d ∧ d < (-8*(p:ℤ)-25)+((8*p+19):ℕ)
  push_cast
  omega

private theorem gapsAt6 (p : ℕ) (d : ℤ) (lo : (-6)≤d) (hi : d < (-5)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 6) ⟨(-6),1,2⟩ ((gaps p).drop 7) (gaps_fit p)
  change (-6)≤d ∧ d < (-6)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt7 (p : ℕ) (d : ℤ) (lo : (-5)≤d) (hi : d < (-3)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 7) ⟨(-5),2,1⟩ ((gaps p).drop 8) (gaps_fit p)
  change (-5)≤d ∧ d < (-5)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt8 (p : ℕ) (d : ℤ) (lo : (-3)≤d) (hi : d < (-2)) :
    multiplicity d (gaps p)=3 := by
  apply multiplicity_at ((gaps p).take 8) ⟨(-3),1,3⟩ ((gaps p).drop 9) (gaps_fit p)
  change (-3)≤d ∧ d < (-3)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt9 (p : ℕ) (d : ℤ) (lo : (-2)≤d) (hi : d < (-1)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 9) ⟨(-2),1,1⟩ ((gaps p).drop 10) (gaps_fit p)
  change (-2)≤d ∧ d < (-2)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt10 (p : ℕ) (d : ℤ) (lo : (-1)≤d) (hi : d < 0) :
    multiplicity d (gaps p)=4 := by
  apply multiplicity_at ((gaps p).take 10) ⟨(-1),1,4⟩ ((gaps p).drop 11) (gaps_fit p)
  change (-1)≤d ∧ d < (-1)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt11 (p : ℕ) (d : ℤ) (lo : 0≤d) (hi : d < 1) :
    multiplicity d (gaps p)=7 := by
  apply multiplicity_at ((gaps p).take 11) ⟨0,1,7⟩ ((gaps p).drop 12) (gaps_fit p)
  change 0≤d ∧ d < 0+(1:ℕ)
  push_cast
  omega

private theorem gapsAt12 (p : ℕ) (d : ℤ) (lo : 1≤d) (hi : d < 2) :
    multiplicity d (gaps p)=4 := by
  apply multiplicity_at ((gaps p).take 12) ⟨1,1,4⟩ ((gaps p).drop 13) (gaps_fit p)
  change 1≤d ∧ d < 1+(1:ℕ)
  push_cast
  omega

private theorem gapsAt13 (p : ℕ) (d : ℤ) (lo : 2≤d) (hi : d < 3) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 13) ⟨2,1,1⟩ ((gaps p).drop 14) (gaps_fit p)
  change 2≤d ∧ d < 2+(1:ℕ)
  push_cast
  omega

private theorem gapsAt14 (p : ℕ) (d : ℤ) (lo : 3≤d) (hi : d < 4) :
    multiplicity d (gaps p)=3 := by
  apply multiplicity_at ((gaps p).take 14) ⟨3,1,3⟩ ((gaps p).drop 15) (gaps_fit p)
  change 3≤d ∧ d < 3+(1:ℕ)
  push_cast
  omega

private theorem gapsAt15 (p : ℕ) (d : ℤ) (lo : 4≤d) (hi : d < 6) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 15) ⟨4,2,1⟩ ((gaps p).drop 16) (gaps_fit p)
  change 4≤d ∧ d < 4+(2:ℕ)
  push_cast
  omega

private theorem gapsAt16 (p : ℕ) (d : ℤ) (lo : 6≤d) (hi : d < 7) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 16) ⟨6,1,2⟩ ((gaps p).drop 17) (gaps_fit p)
  change 6≤d ∧ d < 6+(1:ℕ)
  push_cast
  omega

private theorem gapsAt17 (p : ℕ) (d : ℤ) (lo : 7≤d) (hi : d < (8*(p:ℤ)+26)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 17) ⟨7,(8*p+19),1⟩ ((gaps p).drop 18) (gaps_fit p)
  change 7≤d ∧ d < 7+((8*p+19):ℕ)
  push_cast
  omega

private theorem gapsAt18 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+26)≤d) (hi : d < (8*(p:ℤ)+27)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 18) ⟨(8*(p:ℤ)+26),1,2⟩ ((gaps p).drop 19) (gaps_fit p)
  change (8*(p:ℤ)+26)≤d ∧ d < (8*(p:ℤ)+26)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt19 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+27)≤d) (hi : d < (8*(p:ℤ)+29)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 19) ⟨(8*(p:ℤ)+27),2,1⟩ ((gaps p).drop 20) (gaps_fit p)
  change (8*(p:ℤ)+27)≤d ∧ d < (8*(p:ℤ)+27)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt20 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+29)≤d) (hi : d < (8*(p:ℤ)+30)) :
    multiplicity d (gaps p)=3 := by
  apply multiplicity_at ((gaps p).take 20) ⟨(8*(p:ℤ)+29),1,3⟩ ((gaps p).drop 21) (gaps_fit p)
  change (8*(p:ℤ)+29)≤d ∧ d < (8*(p:ℤ)+29)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt21 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+30)≤d) (hi : d < (8*(p:ℤ)+31)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 21) ⟨(8*(p:ℤ)+30),1,1⟩ ((gaps p).drop 22) (gaps_fit p)
  change (8*(p:ℤ)+30)≤d ∧ d < (8*(p:ℤ)+30)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt22 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+31)≤d) (hi : d < (8*(p:ℤ)+32)) :
    multiplicity d (gaps p)=4 := by
  apply multiplicity_at ((gaps p).take 22) ⟨(8*(p:ℤ)+31),1,4⟩ ((gaps p).drop 23) (gaps_fit p)
  change (8*(p:ℤ)+31)≤d ∧ d < (8*(p:ℤ)+31)+(1:ℕ)
  push_cast
  omega

private theorem targetAt0 (p : ℕ) (d : ℤ) (lo : 1≤d) (hi : d < 2) :
    multiplicity d (target p)=8 := by
  apply multiplicity_at ((target p).take 0) ⟨1,1,8⟩ ((target p).drop 1) (target_fit p)
  change 1≤d ∧ d < 1+(1:ℕ)
  push_cast
  omega

private theorem targetAt1 (p : ℕ) (d : ℤ) (lo : 2≤d) (hi : d < 3) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 1) ⟨2,1,2⟩ ((target p).drop 2) (target_fit p)
  change 2≤d ∧ d < 2+(1:ℕ)
  push_cast
  omega

private theorem targetAt2 (p : ℕ) (d : ℤ) (lo : 3≤d) (hi : d < 4) :
    multiplicity d (target p)=6 := by
  apply multiplicity_at ((target p).take 2) ⟨3,1,6⟩ ((target p).drop 3) (target_fit p)
  change 3≤d ∧ d < 3+(1:ℕ)
  push_cast
  omega

private theorem targetAt3 (p : ℕ) (d : ℤ) (lo : 4≤d) (hi : d < 6) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 3) ⟨4,2,2⟩ ((target p).drop 4) (target_fit p)
  change 4≤d ∧ d < 4+(2:ℕ)
  push_cast
  omega

private theorem targetAt4 (p : ℕ) (d : ℤ) (lo : 6≤d) (hi : d < 7) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 4) ⟨6,1,4⟩ ((target p).drop 5) (target_fit p)
  change 6≤d ∧ d < 6+(1:ℕ)
  push_cast
  omega

private theorem targetAt5 (p : ℕ) (d : ℤ) (lo : 7≤d) (hi : d < (8*(p:ℤ)+26)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 5) ⟨7,(8*p+19),2⟩ ((target p).drop 6) (target_fit p)
  change 7≤d ∧ d < 7+((8*p+19):ℕ)
  push_cast
  omega

private theorem targetAt6 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+26)≤d) (hi : d < (8*(p:ℤ)+27)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 6) ⟨(8*(p:ℤ)+26),1,4⟩ ((target p).drop 7) (target_fit p)
  change (8*(p:ℤ)+26)≤d ∧ d < (8*(p:ℤ)+26)+(1:ℕ)
  push_cast
  omega

private theorem targetAt7 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+27)≤d) (hi : d < (8*(p:ℤ)+29)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 7) ⟨(8*(p:ℤ)+27),2,2⟩ ((target p).drop 8) (target_fit p)
  change (8*(p:ℤ)+27)≤d ∧ d < (8*(p:ℤ)+27)+(2:ℕ)
  push_cast
  omega

private theorem targetAt8 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+29)≤d) (hi : d < (8*(p:ℤ)+30)) :
    multiplicity d (target p)=6 := by
  apply multiplicity_at ((target p).take 8) ⟨(8*(p:ℤ)+29),1,6⟩ ((target p).drop 9) (target_fit p)
  change (8*(p:ℤ)+29)≤d ∧ d < (8*(p:ℤ)+29)+(1:ℕ)
  push_cast
  omega

private theorem targetAt9 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+30)≤d) (hi : d < (8*(p:ℤ)+31)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 9) ⟨(8*(p:ℤ)+30),1,2⟩ ((target p).drop 10) (target_fit p)
  change (8*(p:ℤ)+30)≤d ∧ d < (8*(p:ℤ)+30)+(1:ℕ)
  push_cast
  omega

private theorem targetAt10 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+31)≤d) (hi : d < (8*(p:ℤ)+32)) :
    multiplicity d (target p)=8 := by
  apply multiplicity_at ((target p).take 10) ⟨(8*(p:ℤ)+31),1,8⟩ ((target p).drop 11) (target_fit p)
  change (8*(p:ℤ)+31)≤d ∧ d < (8*(p:ℤ)+31)+(1:ℕ)
  push_cast
  omega

private theorem targetAt11 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+32)≤d) (hi : d < (8*(p:ℤ)+33)) :
    multiplicity d (target p)=7 := by
  apply multiplicity_at ((target p).take 11) ⟨(8*(p:ℤ)+32),1,7⟩ ((target p).drop 12) (target_fit p)
  change (8*(p:ℤ)+32)≤d ∧ d < (8*(p:ℤ)+32)+(1:ℕ)
  push_cast
  omega


private theorem source0 (p i : ℕ) (lo : 0 ≤ i) (hi : i < 8) :
    value (source p) i=1+(((i-0)/4:ℕ):ℤ) := by
  have off : total ((source p).take 0)=0 := by norm_num [source,total,span,List.take]
  have parts : ((source p).take 0)++⟨1,2,4⟩::((source p).drop 1)=source p := by rfl
  have h := value_at ((source p).take 0) ⟨1,2,4⟩ ((source p).drop 1) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source1 (p i : ℕ) (lo : 8 ≤ i) (hi : i < (8*p+30)) :
    value (source p) i=3+(((i-8)/2:ℕ):ℤ) := by
  have off : total ((source p).take 1)=8 := by norm_num [source,total,span,List.take]
  have parts : ((source p).take 1)++⟨3,(4*p+11),2⟩::((source p).drop 2)=source p := by rfl
  have h := value_at ((source p).take 1) ⟨3,(4*p+11),2⟩ ((source p).drop 2) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source2 (p i : ℕ) (lo : (8*p+30) ≤ i) (hi : i < (8*p+38)) :
    value (source p) i=(4*(p:ℤ)+14)+(((i-(8*p+30))/4:ℕ):ℤ) := by
  have off : total ((source p).take 2)=(8*p+30) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 2)++⟨(4*(p:ℤ)+14),2,4⟩::((source p).drop 3)=source p := by rfl
  have h := value_at ((source p).take 2) ⟨(4*(p:ℤ)+14),2,4⟩ ((source p).drop 3) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source3 (p i : ℕ) (lo : (8*p+38) ≤ i) (hi : i < (8*p+50)) :
    value (source p) i=(4*(p:ℤ)+16)+(((i-(8*p+38))/12:ℕ):ℤ) := by
  have off : total ((source p).take 3)=(8*p+38) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 3)++⟨(4*(p:ℤ)+16),1,12⟩::((source p).drop 4)=source p := by rfl
  have h := value_at ((source p).take 3) ⟨(4*(p:ℤ)+16),1,12⟩ ((source p).drop 4) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source4 (p i : ℕ) (lo : (8*p+50) ≤ i) (hi : i < (8*p+58)) :
    value (source p) i=(4*(p:ℤ)+17)+(((i-(8*p+50))/4:ℕ):ℤ) := by
  have off : total ((source p).take 4)=(8*p+50) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 4)++⟨(4*(p:ℤ)+17),2,4⟩::((source p).drop 5)=source p := by rfl
  have h := value_at ((source p).take 4) ⟨(4*(p:ℤ)+17),2,4⟩ ((source p).drop 5) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source5 (p i : ℕ) (lo : (8*p+58) ≤ i) (hi : i < (16*p+80)) :
    value (source p) i=(4*(p:ℤ)+19)+(((i-(8*p+58))/2:ℕ):ℤ) := by
  have off : total ((source p).take 5)=(8*p+58) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 5)++⟨(4*(p:ℤ)+19),(4*p+11),2⟩::((source p).drop 6)=source p := by rfl
  have h := value_at ((source p).take 5) ⟨(4*(p:ℤ)+19),(4*p+11),2⟩ ((source p).drop 6) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source6 (p i : ℕ) (lo : (16*p+80) ≤ i) (hi : i < (16*p+88)) :
    value (source p) i=(8*(p:ℤ)+30)+(((i-(16*p+80))/4:ℕ):ℤ) := by
  have off : total ((source p).take 6)=(16*p+80) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 6)++⟨(8*(p:ℤ)+30),2,4⟩::((source p).drop 7)=source p := by rfl
  have h := value_at ((source p).take 6) ⟨(8*(p:ℤ)+30),2,4⟩ ((source p).drop 7) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source7 (p i : ℕ) (lo : (16*p+88) ≤ i) (hi : i < (16*p+93)) :
    value (source p) i=(8*(p:ℤ)+32)+(((i-(16*p+88))/5:ℕ):ℤ) := by
  have off : total ((source p).take 7)=(16*p+88) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 7)++⟨(8*(p:ℤ)+32),1,5⟩::((source p).drop 8)=source p := by rfl
  have h := value_at ((source p).take 7) ⟨(8*(p:ℤ)+32),1,5⟩ ((source p).drop 8) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps0 (p i : ℕ) (lo : 0 ≤ i) (hi : i < 4) :
    value (gaps p) i=(-8*(p:ℤ)-31)+(((i-0)/4:ℕ):ℤ) := by
  have off : total ((gaps p).take 0)=0 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 0)++⟨(-8*(p:ℤ)-31),1,4⟩::((gaps p).drop 1)=gaps p := by rfl
  have h := value_at ((gaps p).take 0) ⟨(-8*(p:ℤ)-31),1,4⟩ ((gaps p).drop 1) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps1 (p i : ℕ) (lo : 4 ≤ i) (hi : i < 5) :
    value (gaps p) i=(-8*(p:ℤ)-30)+(((i-4)/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 1)=4 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 1)++⟨(-8*(p:ℤ)-30),1,1⟩::((gaps p).drop 2)=gaps p := by rfl
  have h := value_at ((gaps p).take 1) ⟨(-8*(p:ℤ)-30),1,1⟩ ((gaps p).drop 2) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps2 (p i : ℕ) (lo : 5 ≤ i) (hi : i < 8) :
    value (gaps p) i=(-8*(p:ℤ)-29)+(((i-5)/3:ℕ):ℤ) := by
  have off : total ((gaps p).take 2)=5 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 2)++⟨(-8*(p:ℤ)-29),1,3⟩::((gaps p).drop 3)=gaps p := by rfl
  have h := value_at ((gaps p).take 2) ⟨(-8*(p:ℤ)-29),1,3⟩ ((gaps p).drop 3) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps3 (p i : ℕ) (lo : 8 ≤ i) (hi : i < 10) :
    value (gaps p) i=(-8*(p:ℤ)-28)+(((i-8)/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 3)=8 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 3)++⟨(-8*(p:ℤ)-28),2,1⟩::((gaps p).drop 4)=gaps p := by rfl
  have h := value_at ((gaps p).take 3) ⟨(-8*(p:ℤ)-28),2,1⟩ ((gaps p).drop 4) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps4 (p i : ℕ) (lo : 10 ≤ i) (hi : i < 12) :
    value (gaps p) i=(-8*(p:ℤ)-26)+(((i-10)/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 4)=10 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 4)++⟨(-8*(p:ℤ)-26),1,2⟩::((gaps p).drop 5)=gaps p := by rfl
  have h := value_at ((gaps p).take 4) ⟨(-8*(p:ℤ)-26),1,2⟩ ((gaps p).drop 5) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps5 (p i : ℕ) (lo : 12 ≤ i) (hi : i < (8*p+31)) :
    value (gaps p) i=(-8*(p:ℤ)-25)+(((i-12)/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 5)=12 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 5)++⟨(-8*(p:ℤ)-25),(8*p+19),1⟩::((gaps p).drop 6)=gaps p := by rfl
  have h := value_at ((gaps p).take 5) ⟨(-8*(p:ℤ)-25),(8*p+19),1⟩ ((gaps p).drop 6) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps6 (p i : ℕ) (lo : (8*p+31) ≤ i) (hi : i < (8*p+33)) :
    value (gaps p) i=(-6)+(((i-(8*p+31))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 6)=(8*p+31) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 6)++⟨(-6),1,2⟩::((gaps p).drop 7)=gaps p := by rfl
  have h := value_at ((gaps p).take 6) ⟨(-6),1,2⟩ ((gaps p).drop 7) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps7 (p i : ℕ) (lo : (8*p+33) ≤ i) (hi : i < (8*p+35)) :
    value (gaps p) i=(-5)+(((i-(8*p+33))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 7)=(8*p+33) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 7)++⟨(-5),2,1⟩::((gaps p).drop 8)=gaps p := by rfl
  have h := value_at ((gaps p).take 7) ⟨(-5),2,1⟩ ((gaps p).drop 8) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps8 (p i : ℕ) (lo : (8*p+35) ≤ i) (hi : i < (8*p+38)) :
    value (gaps p) i=(-3)+(((i-(8*p+35))/3:ℕ):ℤ) := by
  have off : total ((gaps p).take 8)=(8*p+35) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 8)++⟨(-3),1,3⟩::((gaps p).drop 9)=gaps p := by rfl
  have h := value_at ((gaps p).take 8) ⟨(-3),1,3⟩ ((gaps p).drop 9) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps9 (p i : ℕ) (lo : (8*p+38) ≤ i) (hi : i < (8*p+39)) :
    value (gaps p) i=(-2)+(((i-(8*p+38))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 9)=(8*p+38) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 9)++⟨(-2),1,1⟩::((gaps p).drop 10)=gaps p := by rfl
  have h := value_at ((gaps p).take 9) ⟨(-2),1,1⟩ ((gaps p).drop 10) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps10 (p i : ℕ) (lo : (8*p+39) ≤ i) (hi : i < (8*p+43)) :
    value (gaps p) i=(-1)+(((i-(8*p+39))/4:ℕ):ℤ) := by
  have off : total ((gaps p).take 10)=(8*p+39) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 10)++⟨(-1),1,4⟩::((gaps p).drop 11)=gaps p := by rfl
  have h := value_at ((gaps p).take 10) ⟨(-1),1,4⟩ ((gaps p).drop 11) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps11 (p i : ℕ) (lo : (8*p+43) ≤ i) (hi : i < (8*p+50)) :
    value (gaps p) i=0+(((i-(8*p+43))/7:ℕ):ℤ) := by
  have off : total ((gaps p).take 11)=(8*p+43) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 11)++⟨0,1,7⟩::((gaps p).drop 12)=gaps p := by rfl
  have h := value_at ((gaps p).take 11) ⟨0,1,7⟩ ((gaps p).drop 12) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps12 (p i : ℕ) (lo : (8*p+50) ≤ i) (hi : i < (8*p+54)) :
    value (gaps p) i=1+(((i-(8*p+50))/4:ℕ):ℤ) := by
  have off : total ((gaps p).take 12)=(8*p+50) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 12)++⟨1,1,4⟩::((gaps p).drop 13)=gaps p := by rfl
  have h := value_at ((gaps p).take 12) ⟨1,1,4⟩ ((gaps p).drop 13) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps13 (p i : ℕ) (lo : (8*p+54) ≤ i) (hi : i < (8*p+55)) :
    value (gaps p) i=2+(((i-(8*p+54))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 13)=(8*p+54) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 13)++⟨2,1,1⟩::((gaps p).drop 14)=gaps p := by rfl
  have h := value_at ((gaps p).take 13) ⟨2,1,1⟩ ((gaps p).drop 14) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps14 (p i : ℕ) (lo : (8*p+55) ≤ i) (hi : i < (8*p+58)) :
    value (gaps p) i=3+(((i-(8*p+55))/3:ℕ):ℤ) := by
  have off : total ((gaps p).take 14)=(8*p+55) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 14)++⟨3,1,3⟩::((gaps p).drop 15)=gaps p := by rfl
  have h := value_at ((gaps p).take 14) ⟨3,1,3⟩ ((gaps p).drop 15) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps15 (p i : ℕ) (lo : (8*p+58) ≤ i) (hi : i < (8*p+60)) :
    value (gaps p) i=4+(((i-(8*p+58))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 15)=(8*p+58) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 15)++⟨4,2,1⟩::((gaps p).drop 16)=gaps p := by rfl
  have h := value_at ((gaps p).take 15) ⟨4,2,1⟩ ((gaps p).drop 16) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps16 (p i : ℕ) (lo : (8*p+60) ≤ i) (hi : i < (8*p+62)) :
    value (gaps p) i=6+(((i-(8*p+60))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 16)=(8*p+60) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 16)++⟨6,1,2⟩::((gaps p).drop 17)=gaps p := by rfl
  have h := value_at ((gaps p).take 16) ⟨6,1,2⟩ ((gaps p).drop 17) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps17 (p i : ℕ) (lo : (8*p+62) ≤ i) (hi : i < (16*p+81)) :
    value (gaps p) i=7+(((i-(8*p+62))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 17)=(8*p+62) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 17)++⟨7,(8*p+19),1⟩::((gaps p).drop 18)=gaps p := by rfl
  have h := value_at ((gaps p).take 17) ⟨7,(8*p+19),1⟩ ((gaps p).drop 18) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps18 (p i : ℕ) (lo : (16*p+81) ≤ i) (hi : i < (16*p+83)) :
    value (gaps p) i=(8*(p:ℤ)+26)+(((i-(16*p+81))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 18)=(16*p+81) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 18)++⟨(8*(p:ℤ)+26),1,2⟩::((gaps p).drop 19)=gaps p := by rfl
  have h := value_at ((gaps p).take 18) ⟨(8*(p:ℤ)+26),1,2⟩ ((gaps p).drop 19) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps19 (p i : ℕ) (lo : (16*p+83) ≤ i) (hi : i < (16*p+85)) :
    value (gaps p) i=(8*(p:ℤ)+27)+(((i-(16*p+83))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 19)=(16*p+83) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 19)++⟨(8*(p:ℤ)+27),2,1⟩::((gaps p).drop 20)=gaps p := by rfl
  have h := value_at ((gaps p).take 19) ⟨(8*(p:ℤ)+27),2,1⟩ ((gaps p).drop 20) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps20 (p i : ℕ) (lo : (16*p+85) ≤ i) (hi : i < (16*p+88)) :
    value (gaps p) i=(8*(p:ℤ)+29)+(((i-(16*p+85))/3:ℕ):ℤ) := by
  have off : total ((gaps p).take 20)=(16*p+85) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 20)++⟨(8*(p:ℤ)+29),1,3⟩::((gaps p).drop 21)=gaps p := by rfl
  have h := value_at ((gaps p).take 20) ⟨(8*(p:ℤ)+29),1,3⟩ ((gaps p).drop 21) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps21 (p i : ℕ) (lo : (16*p+88) ≤ i) (hi : i < (16*p+89)) :
    value (gaps p) i=(8*(p:ℤ)+30)+(((i-(16*p+88))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 21)=(16*p+88) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 21)++⟨(8*(p:ℤ)+30),1,1⟩::((gaps p).drop 22)=gaps p := by rfl
  have h := value_at ((gaps p).take 21) ⟨(8*(p:ℤ)+30),1,1⟩ ((gaps p).drop 22) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps22 (p i : ℕ) (lo : (16*p+89) ≤ i) (hi : i < (16*p+93)) :
    value (gaps p) i=(8*(p:ℤ)+31)+(((i-(16*p+89))/4:ℕ):ℤ) := by
  have off : total ((gaps p).take 22)=(16*p+89) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 22)++⟨(8*(p:ℤ)+31),1,4⟩::((gaps p).drop 23)=gaps p := by rfl
  have h := value_at ((gaps p).take 22) ⟨(8*(p:ℤ)+31),1,4⟩ ((gaps p).drop 23) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

theorem rank_identity (p i : ℕ) (hi : i<total (source p)) :
    value (source p) (total (source p)-1-i)-value (source p) i = -value (gaps p) i := by
  have size : total (source p)=16*p+93 := by simp [source,total,span]; omega
  rw [size] at hi ⊢
  by_cases cut0 : i < 4
  · rw [source7 p (16*p+93-1-i) (by omega) (by omega),source0 p i (by omega) (by omega),gaps0 p i (by omega) (by omega)]; omega
  by_cases cut1 : i < 5
  · rw [source7 p (16*p+93-1-i) (by omega) (by omega),source0 p i (by omega) (by omega),gaps1 p i (by omega) (by omega)]; omega
  by_cases cut2 : i < 8
  · rw [source6 p (16*p+93-1-i) (by omega) (by omega),source0 p i (by omega) (by omega),gaps2 p i (by omega) (by omega)]; omega
  by_cases cut3 : i < 10
  · rw [source6 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps3 p i (by omega) (by omega)]; omega
  by_cases cut4 : i < 12
  · rw [source6 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps4 p i (by omega) (by omega)]; omega
  by_cases cut5 : i < 13
  · rw [source6 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps5 p i (by omega) (by omega)]; omega
  by_cases cut6 : i < (8*p+30)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps5 p i (by omega) (by omega)]; omega
  by_cases cut7 : i < (8*p+31)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps5 p i (by omega) (by omega)]; omega
  by_cases cut8 : i < (8*p+33)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps6 p i (by omega) (by omega)]; omega
  by_cases cut9 : i < (8*p+35)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps7 p i (by omega) (by omega)]; omega
  by_cases cut10 : i < (8*p+38)
  · rw [source4 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps8 p i (by omega) (by omega)]; omega
  by_cases cut11 : i < (8*p+39)
  · rw [source4 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps9 p i (by omega) (by omega)]; omega
  by_cases cut12 : i < (8*p+43)
  · rw [source4 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps10 p i (by omega) (by omega)]; omega
  by_cases cut13 : i < (8*p+50)
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps11 p i (by omega) (by omega)]; omega
  by_cases cut14 : i < (8*p+54)
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source4 p i (by omega) (by omega),gaps12 p i (by omega) (by omega)]; omega
  by_cases cut15 : i < (8*p+55)
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source4 p i (by omega) (by omega),gaps13 p i (by omega) (by omega)]; omega
  by_cases cut16 : i < (8*p+58)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source4 p i (by omega) (by omega),gaps14 p i (by omega) (by omega)]; omega
  by_cases cut17 : i < (8*p+60)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps15 p i (by omega) (by omega)]; omega
  by_cases cut18 : i < (8*p+62)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps16 p i (by omega) (by omega)]; omega
  by_cases cut19 : i < (8*p+63)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps17 p i (by omega) (by omega)]; omega
  by_cases cut20 : i < (16*p+80)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps17 p i (by omega) (by omega)]; omega
  by_cases cut21 : i < (16*p+81)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source6 p i (by omega) (by omega),gaps17 p i (by omega) (by omega)]; omega
  by_cases cut22 : i < (16*p+83)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source6 p i (by omega) (by omega),gaps18 p i (by omega) (by omega)]; omega
  by_cases cut23 : i < (16*p+85)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source6 p i (by omega) (by omega),gaps19 p i (by omega) (by omega)]; omega
  by_cases cut24 : i < (16*p+88)
  · rw [source0 p (16*p+93-1-i) (by omega) (by omega),source6 p i (by omega) (by omega),gaps20 p i (by omega) (by omega)]; omega
  by_cases cut25 : i < (16*p+89)
  · rw [source0 p (16*p+93-1-i) (by omega) (by omega),source7 p i (by omega) (by omega),gaps21 p i (by omega) (by omega)]; omega
  rw [source0 p (16*p+93-1-i) (by omega) (by omega),source7 p i (by omega) (by omega),gaps22 p i (by omega) (by omega)]; omega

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
  · rw [gapsAt10 p (-1) (by omega) (by omega)]
    decide
  intro j lo hi
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hi ⊢
  by_cases c0 : j < 2
  · rw [targetAt0 p (j) (by omega) (by omega), if_neg (by omega), gapsAt10 p (-j) (by omega) (by omega), gapsAt22 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c1 : j < 3
  · rw [targetAt1 p (j) (by omega) (by omega), if_neg (by omega), gapsAt9 p (-j) (by omega) (by omega), gapsAt21 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c2 : j < 4
  · rw [targetAt2 p (j) (by omega) (by omega), if_neg (by omega), gapsAt8 p (-j) (by omega) (by omega), gapsAt20 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c3 : j < 6
  · rw [targetAt3 p (j) (by omega) (by omega), if_neg (by omega), gapsAt7 p (-j) (by omega) (by omega), gapsAt19 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c4 : j < 7
  · rw [targetAt4 p (j) (by omega) (by omega), if_neg (by omega), gapsAt6 p (-j) (by omega) (by omega), gapsAt18 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c5 : j < (8*(p:ℤ)+26)
  · rw [targetAt5 p (j) (by omega) (by omega), if_neg (by omega), gapsAt5 p (-j) (by omega) (by omega), gapsAt17 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c6 : j < (8*(p:ℤ)+27)
  · rw [targetAt6 p (j) (by omega) (by omega), if_neg (by omega), gapsAt4 p (-j) (by omega) (by omega), gapsAt16 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c7 : j < (8*(p:ℤ)+29)
  · rw [targetAt7 p (j) (by omega) (by omega), if_neg (by omega), gapsAt3 p (-j) (by omega) (by omega), gapsAt15 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c8 : j < (8*(p:ℤ)+30)
  · rw [targetAt8 p (j) (by omega) (by omega), if_neg (by omega), gapsAt2 p (-j) (by omega) (by omega), gapsAt14 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c9 : j < (8*(p:ℤ)+31)
  · rw [targetAt9 p (j) (by omega) (by omega), if_neg (by omega), gapsAt1 p (-j) (by omega) (by omega), gapsAt13 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c10 : j < (8*(p:ℤ)+32)
  · rw [targetAt10 p (j) (by omega) (by omega), if_neg (by omega), gapsAt0 p (-j) (by omega) (by omega), gapsAt12 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  rw [targetAt11 p (j) (by omega) (by omega), if_pos (by omega), gapsAt11 p (0) (by omega) (by omega)]

end DyadicGapCase3
