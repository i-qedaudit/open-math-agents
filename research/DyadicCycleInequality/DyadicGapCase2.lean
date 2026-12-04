import RankRunStep

/-! An exceptional transition of the excess-thirty dyadic family. -/
namespace DyadicGapCase2
open RankRuns LiftCore LiftBags

def source (p : ℕ) : List Run :=
  [⟨1,(2*p+7),2⟩,
   ⟨(2*(p:ℤ)+8),1,11⟩,
   ⟨(2*(p:ℤ)+9),(2*p+7),2⟩,
   ⟨(4*(p:ℤ)+16),1,10⟩,
   ⟨(4*(p:ℤ)+17),(2*p+7),2⟩,
   ⟨(6*(p:ℤ)+24),1,11⟩,
   ⟨(6*(p:ℤ)+25),(2*p+7),2⟩,
   ⟨(8*(p:ℤ)+32),1,5⟩]

def gaps (p : ℕ) : List Run :=
  [⟨(-8*(p:ℤ)-31),2,2⟩,
   ⟨(-8*(p:ℤ)-29),(4*p+11),1⟩,
   ⟨(-4*(p:ℤ)-18),2,2⟩,
   ⟨(-4*(p:ℤ)-16),1,6⟩,
   ⟨(-4*(p:ℤ)-15),2,2⟩,
   ⟨(-4*(p:ℤ)-13),(4*p+11),1⟩,
   ⟨(-2),2,2⟩,
   ⟨0,1,5⟩,
   ⟨1,2,2⟩,
   ⟨3,(4*p+11),1⟩,
   ⟨(4*(p:ℤ)+14),2,2⟩,
   ⟨(4*(p:ℤ)+16),1,6⟩,
   ⟨(4*(p:ℤ)+17),2,2⟩,
   ⟨(4*(p:ℤ)+19),(4*p+11),1⟩,
   ⟨(8*(p:ℤ)+30),2,2⟩]

def target (p : ℕ) : List Run :=
  [⟨1,2,4⟩,
   ⟨3,(4*p+11),2⟩,
   ⟨(4*(p:ℤ)+14),2,4⟩,
   ⟨(4*(p:ℤ)+16),1,12⟩,
   ⟨(4*(p:ℤ)+17),2,4⟩,
   ⟨(4*(p:ℤ)+19),(4*p+11),2⟩,
   ⟨(8*(p:ℤ)+30),2,4⟩,
   ⟨(8*(p:ℤ)+32),1,5⟩]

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

private theorem gapsAt0 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-31)≤d) (hi : d < (-8*(p:ℤ)-29)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 0) ⟨(-8*(p:ℤ)-31),2,2⟩ ((gaps p).drop 1) (gaps_fit p)
  change (-8*(p:ℤ)-31)≤d ∧ d < (-8*(p:ℤ)-31)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt1 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-29)≤d) (hi : d < (-4*(p:ℤ)-18)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 1) ⟨(-8*(p:ℤ)-29),(4*p+11),1⟩ ((gaps p).drop 2) (gaps_fit p)
  change (-8*(p:ℤ)-29)≤d ∧ d < (-8*(p:ℤ)-29)+((4*p+11):ℕ)
  push_cast
  omega

private theorem gapsAt2 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-18)≤d) (hi : d < (-4*(p:ℤ)-16)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 2) ⟨(-4*(p:ℤ)-18),2,2⟩ ((gaps p).drop 3) (gaps_fit p)
  change (-4*(p:ℤ)-18)≤d ∧ d < (-4*(p:ℤ)-18)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt3 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-16)≤d) (hi : d < (-4*(p:ℤ)-15)) :
    multiplicity d (gaps p)=6 := by
  apply multiplicity_at ((gaps p).take 3) ⟨(-4*(p:ℤ)-16),1,6⟩ ((gaps p).drop 4) (gaps_fit p)
  change (-4*(p:ℤ)-16)≤d ∧ d < (-4*(p:ℤ)-16)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt4 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-15)≤d) (hi : d < (-4*(p:ℤ)-13)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 4) ⟨(-4*(p:ℤ)-15),2,2⟩ ((gaps p).drop 5) (gaps_fit p)
  change (-4*(p:ℤ)-15)≤d ∧ d < (-4*(p:ℤ)-15)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt5 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-13)≤d) (hi : d < (-2)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 5) ⟨(-4*(p:ℤ)-13),(4*p+11),1⟩ ((gaps p).drop 6) (gaps_fit p)
  change (-4*(p:ℤ)-13)≤d ∧ d < (-4*(p:ℤ)-13)+((4*p+11):ℕ)
  push_cast
  omega

private theorem gapsAt6 (p : ℕ) (d : ℤ) (lo : (-2)≤d) (hi : d < 0) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 6) ⟨(-2),2,2⟩ ((gaps p).drop 7) (gaps_fit p)
  change (-2)≤d ∧ d < (-2)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt7 (p : ℕ) (d : ℤ) (lo : 0≤d) (hi : d < 1) :
    multiplicity d (gaps p)=5 := by
  apply multiplicity_at ((gaps p).take 7) ⟨0,1,5⟩ ((gaps p).drop 8) (gaps_fit p)
  change 0≤d ∧ d < 0+(1:ℕ)
  push_cast
  omega

private theorem gapsAt8 (p : ℕ) (d : ℤ) (lo : 1≤d) (hi : d < 3) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 8) ⟨1,2,2⟩ ((gaps p).drop 9) (gaps_fit p)
  change 1≤d ∧ d < 1+(2:ℕ)
  push_cast
  omega

private theorem gapsAt9 (p : ℕ) (d : ℤ) (lo : 3≤d) (hi : d < (4*(p:ℤ)+14)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 9) ⟨3,(4*p+11),1⟩ ((gaps p).drop 10) (gaps_fit p)
  change 3≤d ∧ d < 3+((4*p+11):ℕ)
  push_cast
  omega

private theorem gapsAt10 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+14)≤d) (hi : d < (4*(p:ℤ)+16)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 10) ⟨(4*(p:ℤ)+14),2,2⟩ ((gaps p).drop 11) (gaps_fit p)
  change (4*(p:ℤ)+14)≤d ∧ d < (4*(p:ℤ)+14)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt11 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+16)≤d) (hi : d < (4*(p:ℤ)+17)) :
    multiplicity d (gaps p)=6 := by
  apply multiplicity_at ((gaps p).take 11) ⟨(4*(p:ℤ)+16),1,6⟩ ((gaps p).drop 12) (gaps_fit p)
  change (4*(p:ℤ)+16)≤d ∧ d < (4*(p:ℤ)+16)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt12 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+17)≤d) (hi : d < (4*(p:ℤ)+19)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 12) ⟨(4*(p:ℤ)+17),2,2⟩ ((gaps p).drop 13) (gaps_fit p)
  change (4*(p:ℤ)+17)≤d ∧ d < (4*(p:ℤ)+17)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt13 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+19)≤d) (hi : d < (8*(p:ℤ)+30)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 13) ⟨(4*(p:ℤ)+19),(4*p+11),1⟩ ((gaps p).drop 14) (gaps_fit p)
  change (4*(p:ℤ)+19)≤d ∧ d < (4*(p:ℤ)+19)+((4*p+11):ℕ)
  push_cast
  omega

private theorem gapsAt14 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+30)≤d) (hi : d < (8*(p:ℤ)+32)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 14) ⟨(8*(p:ℤ)+30),2,2⟩ ((gaps p).drop 15) (gaps_fit p)
  change (8*(p:ℤ)+30)≤d ∧ d < (8*(p:ℤ)+30)+(2:ℕ)
  push_cast
  omega

private theorem targetAt0 (p : ℕ) (d : ℤ) (lo : 1≤d) (hi : d < 3) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 0) ⟨1,2,4⟩ ((target p).drop 1) (target_fit p)
  change 1≤d ∧ d < 1+(2:ℕ)
  push_cast
  omega

private theorem targetAt1 (p : ℕ) (d : ℤ) (lo : 3≤d) (hi : d < (4*(p:ℤ)+14)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 1) ⟨3,(4*p+11),2⟩ ((target p).drop 2) (target_fit p)
  change 3≤d ∧ d < 3+((4*p+11):ℕ)
  push_cast
  omega

private theorem targetAt2 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+14)≤d) (hi : d < (4*(p:ℤ)+16)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 2) ⟨(4*(p:ℤ)+14),2,4⟩ ((target p).drop 3) (target_fit p)
  change (4*(p:ℤ)+14)≤d ∧ d < (4*(p:ℤ)+14)+(2:ℕ)
  push_cast
  omega

private theorem targetAt3 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+16)≤d) (hi : d < (4*(p:ℤ)+17)) :
    multiplicity d (target p)=12 := by
  apply multiplicity_at ((target p).take 3) ⟨(4*(p:ℤ)+16),1,12⟩ ((target p).drop 4) (target_fit p)
  change (4*(p:ℤ)+16)≤d ∧ d < (4*(p:ℤ)+16)+(1:ℕ)
  push_cast
  omega

private theorem targetAt4 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+17)≤d) (hi : d < (4*(p:ℤ)+19)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 4) ⟨(4*(p:ℤ)+17),2,4⟩ ((target p).drop 5) (target_fit p)
  change (4*(p:ℤ)+17)≤d ∧ d < (4*(p:ℤ)+17)+(2:ℕ)
  push_cast
  omega

private theorem targetAt5 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+19)≤d) (hi : d < (8*(p:ℤ)+30)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 5) ⟨(4*(p:ℤ)+19),(4*p+11),2⟩ ((target p).drop 6) (target_fit p)
  change (4*(p:ℤ)+19)≤d ∧ d < (4*(p:ℤ)+19)+((4*p+11):ℕ)
  push_cast
  omega

private theorem targetAt6 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+30)≤d) (hi : d < (8*(p:ℤ)+32)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 6) ⟨(8*(p:ℤ)+30),2,4⟩ ((target p).drop 7) (target_fit p)
  change (8*(p:ℤ)+30)≤d ∧ d < (8*(p:ℤ)+30)+(2:ℕ)
  push_cast
  omega

private theorem targetAt7 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+32)≤d) (hi : d < (8*(p:ℤ)+33)) :
    multiplicity d (target p)=5 := by
  apply multiplicity_at ((target p).take 7) ⟨(8*(p:ℤ)+32),1,5⟩ ((target p).drop 8) (target_fit p)
  change (8*(p:ℤ)+32)≤d ∧ d < (8*(p:ℤ)+32)+(1:ℕ)
  push_cast
  omega


private theorem source0 (p i : ℕ) (lo : 0 ≤ i) (hi : i < (4*p+14)) :
    value (source p) i=1+(((i-0)/2:ℕ):ℤ) := by
  have off : total ((source p).take 0)=0 := by norm_num [source,total,span,List.take]
  have parts : ((source p).take 0)++⟨1,(2*p+7),2⟩::((source p).drop 1)=source p := by rfl
  have h := value_at ((source p).take 0) ⟨1,(2*p+7),2⟩ ((source p).drop 1) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source1 (p i : ℕ) (lo : (4*p+14) ≤ i) (hi : i < (4*p+25)) :
    value (source p) i=(2*(p:ℤ)+8)+(((i-(4*p+14))/11:ℕ):ℤ) := by
  have off : total ((source p).take 1)=(4*p+14) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 1)++⟨(2*(p:ℤ)+8),1,11⟩::((source p).drop 2)=source p := by rfl
  have h := value_at ((source p).take 1) ⟨(2*(p:ℤ)+8),1,11⟩ ((source p).drop 2) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source2 (p i : ℕ) (lo : (4*p+25) ≤ i) (hi : i < (8*p+39)) :
    value (source p) i=(2*(p:ℤ)+9)+(((i-(4*p+25))/2:ℕ):ℤ) := by
  have off : total ((source p).take 2)=(4*p+25) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 2)++⟨(2*(p:ℤ)+9),(2*p+7),2⟩::((source p).drop 3)=source p := by rfl
  have h := value_at ((source p).take 2) ⟨(2*(p:ℤ)+9),(2*p+7),2⟩ ((source p).drop 3) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source3 (p i : ℕ) (lo : (8*p+39) ≤ i) (hi : i < (8*p+49)) :
    value (source p) i=(4*(p:ℤ)+16)+(((i-(8*p+39))/10:ℕ):ℤ) := by
  have off : total ((source p).take 3)=(8*p+39) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 3)++⟨(4*(p:ℤ)+16),1,10⟩::((source p).drop 4)=source p := by rfl
  have h := value_at ((source p).take 3) ⟨(4*(p:ℤ)+16),1,10⟩ ((source p).drop 4) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source4 (p i : ℕ) (lo : (8*p+49) ≤ i) (hi : i < (12*p+63)) :
    value (source p) i=(4*(p:ℤ)+17)+(((i-(8*p+49))/2:ℕ):ℤ) := by
  have off : total ((source p).take 4)=(8*p+49) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 4)++⟨(4*(p:ℤ)+17),(2*p+7),2⟩::((source p).drop 5)=source p := by rfl
  have h := value_at ((source p).take 4) ⟨(4*(p:ℤ)+17),(2*p+7),2⟩ ((source p).drop 5) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source5 (p i : ℕ) (lo : (12*p+63) ≤ i) (hi : i < (12*p+74)) :
    value (source p) i=(6*(p:ℤ)+24)+(((i-(12*p+63))/11:ℕ):ℤ) := by
  have off : total ((source p).take 5)=(12*p+63) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 5)++⟨(6*(p:ℤ)+24),1,11⟩::((source p).drop 6)=source p := by rfl
  have h := value_at ((source p).take 5) ⟨(6*(p:ℤ)+24),1,11⟩ ((source p).drop 6) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source6 (p i : ℕ) (lo : (12*p+74) ≤ i) (hi : i < (16*p+88)) :
    value (source p) i=(6*(p:ℤ)+25)+(((i-(12*p+74))/2:ℕ):ℤ) := by
  have off : total ((source p).take 6)=(12*p+74) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 6)++⟨(6*(p:ℤ)+25),(2*p+7),2⟩::((source p).drop 7)=source p := by rfl
  have h := value_at ((source p).take 6) ⟨(6*(p:ℤ)+25),(2*p+7),2⟩ ((source p).drop 7) i (off.symm ▸ lo)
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
    value (gaps p) i=(-8*(p:ℤ)-31)+(((i-0)/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 0)=0 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 0)++⟨(-8*(p:ℤ)-31),2,2⟩::((gaps p).drop 1)=gaps p := by rfl
  have h := value_at ((gaps p).take 0) ⟨(-8*(p:ℤ)-31),2,2⟩ ((gaps p).drop 1) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps1 (p i : ℕ) (lo : 4 ≤ i) (hi : i < (4*p+15)) :
    value (gaps p) i=(-8*(p:ℤ)-29)+(((i-4)/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 1)=4 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 1)++⟨(-8*(p:ℤ)-29),(4*p+11),1⟩::((gaps p).drop 2)=gaps p := by rfl
  have h := value_at ((gaps p).take 1) ⟨(-8*(p:ℤ)-29),(4*p+11),1⟩ ((gaps p).drop 2) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps2 (p i : ℕ) (lo : (4*p+15) ≤ i) (hi : i < (4*p+19)) :
    value (gaps p) i=(-4*(p:ℤ)-18)+(((i-(4*p+15))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 2)=(4*p+15) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 2)++⟨(-4*(p:ℤ)-18),2,2⟩::((gaps p).drop 3)=gaps p := by rfl
  have h := value_at ((gaps p).take 2) ⟨(-4*(p:ℤ)-18),2,2⟩ ((gaps p).drop 3) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps3 (p i : ℕ) (lo : (4*p+19) ≤ i) (hi : i < (4*p+25)) :
    value (gaps p) i=(-4*(p:ℤ)-16)+(((i-(4*p+19))/6:ℕ):ℤ) := by
  have off : total ((gaps p).take 3)=(4*p+19) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 3)++⟨(-4*(p:ℤ)-16),1,6⟩::((gaps p).drop 4)=gaps p := by rfl
  have h := value_at ((gaps p).take 3) ⟨(-4*(p:ℤ)-16),1,6⟩ ((gaps p).drop 4) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps4 (p i : ℕ) (lo : (4*p+25) ≤ i) (hi : i < (4*p+29)) :
    value (gaps p) i=(-4*(p:ℤ)-15)+(((i-(4*p+25))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 4)=(4*p+25) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 4)++⟨(-4*(p:ℤ)-15),2,2⟩::((gaps p).drop 5)=gaps p := by rfl
  have h := value_at ((gaps p).take 4) ⟨(-4*(p:ℤ)-15),2,2⟩ ((gaps p).drop 5) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps5 (p i : ℕ) (lo : (4*p+29) ≤ i) (hi : i < (8*p+40)) :
    value (gaps p) i=(-4*(p:ℤ)-13)+(((i-(4*p+29))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 5)=(4*p+29) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 5)++⟨(-4*(p:ℤ)-13),(4*p+11),1⟩::((gaps p).drop 6)=gaps p := by rfl
  have h := value_at ((gaps p).take 5) ⟨(-4*(p:ℤ)-13),(4*p+11),1⟩ ((gaps p).drop 6) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps6 (p i : ℕ) (lo : (8*p+40) ≤ i) (hi : i < (8*p+44)) :
    value (gaps p) i=(-2)+(((i-(8*p+40))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 6)=(8*p+40) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 6)++⟨(-2),2,2⟩::((gaps p).drop 7)=gaps p := by rfl
  have h := value_at ((gaps p).take 6) ⟨(-2),2,2⟩ ((gaps p).drop 7) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps7 (p i : ℕ) (lo : (8*p+44) ≤ i) (hi : i < (8*p+49)) :
    value (gaps p) i=0+(((i-(8*p+44))/5:ℕ):ℤ) := by
  have off : total ((gaps p).take 7)=(8*p+44) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 7)++⟨0,1,5⟩::((gaps p).drop 8)=gaps p := by rfl
  have h := value_at ((gaps p).take 7) ⟨0,1,5⟩ ((gaps p).drop 8) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps8 (p i : ℕ) (lo : (8*p+49) ≤ i) (hi : i < (8*p+53)) :
    value (gaps p) i=1+(((i-(8*p+49))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 8)=(8*p+49) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 8)++⟨1,2,2⟩::((gaps p).drop 9)=gaps p := by rfl
  have h := value_at ((gaps p).take 8) ⟨1,2,2⟩ ((gaps p).drop 9) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps9 (p i : ℕ) (lo : (8*p+53) ≤ i) (hi : i < (12*p+64)) :
    value (gaps p) i=3+(((i-(8*p+53))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 9)=(8*p+53) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 9)++⟨3,(4*p+11),1⟩::((gaps p).drop 10)=gaps p := by rfl
  have h := value_at ((gaps p).take 9) ⟨3,(4*p+11),1⟩ ((gaps p).drop 10) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps10 (p i : ℕ) (lo : (12*p+64) ≤ i) (hi : i < (12*p+68)) :
    value (gaps p) i=(4*(p:ℤ)+14)+(((i-(12*p+64))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 10)=(12*p+64) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 10)++⟨(4*(p:ℤ)+14),2,2⟩::((gaps p).drop 11)=gaps p := by rfl
  have h := value_at ((gaps p).take 10) ⟨(4*(p:ℤ)+14),2,2⟩ ((gaps p).drop 11) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps11 (p i : ℕ) (lo : (12*p+68) ≤ i) (hi : i < (12*p+74)) :
    value (gaps p) i=(4*(p:ℤ)+16)+(((i-(12*p+68))/6:ℕ):ℤ) := by
  have off : total ((gaps p).take 11)=(12*p+68) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 11)++⟨(4*(p:ℤ)+16),1,6⟩::((gaps p).drop 12)=gaps p := by rfl
  have h := value_at ((gaps p).take 11) ⟨(4*(p:ℤ)+16),1,6⟩ ((gaps p).drop 12) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps12 (p i : ℕ) (lo : (12*p+74) ≤ i) (hi : i < (12*p+78)) :
    value (gaps p) i=(4*(p:ℤ)+17)+(((i-(12*p+74))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 12)=(12*p+74) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 12)++⟨(4*(p:ℤ)+17),2,2⟩::((gaps p).drop 13)=gaps p := by rfl
  have h := value_at ((gaps p).take 12) ⟨(4*(p:ℤ)+17),2,2⟩ ((gaps p).drop 13) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps13 (p i : ℕ) (lo : (12*p+78) ≤ i) (hi : i < (16*p+89)) :
    value (gaps p) i=(4*(p:ℤ)+19)+(((i-(12*p+78))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 13)=(12*p+78) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 13)++⟨(4*(p:ℤ)+19),(4*p+11),1⟩::((gaps p).drop 14)=gaps p := by rfl
  have h := value_at ((gaps p).take 13) ⟨(4*(p:ℤ)+19),(4*p+11),1⟩ ((gaps p).drop 14) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps14 (p i : ℕ) (lo : (16*p+89) ≤ i) (hi : i < (16*p+93)) :
    value (gaps p) i=(8*(p:ℤ)+30)+(((i-(16*p+89))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 14)=(16*p+89) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 14)++⟨(8*(p:ℤ)+30),2,2⟩::((gaps p).drop 15)=gaps p := by rfl
  have h := value_at ((gaps p).take 14) ⟨(8*(p:ℤ)+30),2,2⟩ ((gaps p).drop 15) i (off.symm ▸ lo)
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
  by_cases cut2 : i < (4*p+14)
  · rw [source6 p (16*p+93-1-i) (by omega) (by omega),source0 p i (by omega) (by omega),gaps1 p i (by omega) (by omega)]; omega
  by_cases cut3 : i < (4*p+15)
  · rw [source6 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps1 p i (by omega) (by omega)]; omega
  by_cases cut4 : i < (4*p+19)
  · rw [source6 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps2 p i (by omega) (by omega)]; omega
  by_cases cut5 : i < (4*p+25)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps3 p i (by omega) (by omega)]; omega
  by_cases cut6 : i < (4*p+29)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps4 p i (by omega) (by omega)]; omega
  by_cases cut7 : i < (4*p+30)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps5 p i (by omega) (by omega)]; omega
  by_cases cut8 : i < (8*p+39)
  · rw [source4 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps5 p i (by omega) (by omega)]; omega
  by_cases cut9 : i < (8*p+40)
  · rw [source4 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps5 p i (by omega) (by omega)]; omega
  by_cases cut10 : i < (8*p+44)
  · rw [source4 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps6 p i (by omega) (by omega)]; omega
  by_cases cut11 : i < (8*p+49)
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps7 p i (by omega) (by omega)]; omega
  by_cases cut12 : i < (8*p+53)
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source4 p i (by omega) (by omega),gaps8 p i (by omega) (by omega)]; omega
  by_cases cut13 : i < (8*p+54)
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source4 p i (by omega) (by omega),gaps9 p i (by omega) (by omega)]; omega
  by_cases cut14 : i < (12*p+63)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source4 p i (by omega) (by omega),gaps9 p i (by omega) (by omega)]; omega
  by_cases cut15 : i < (12*p+64)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps9 p i (by omega) (by omega)]; omega
  by_cases cut16 : i < (12*p+68)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps10 p i (by omega) (by omega)]; omega
  by_cases cut17 : i < (12*p+74)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps11 p i (by omega) (by omega)]; omega
  by_cases cut18 : i < (12*p+78)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source6 p i (by omega) (by omega),gaps12 p i (by omega) (by omega)]; omega
  by_cases cut19 : i < (12*p+79)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source6 p i (by omega) (by omega),gaps13 p i (by omega) (by omega)]; omega
  by_cases cut20 : i < (16*p+88)
  · rw [source0 p (16*p+93-1-i) (by omega) (by omega),source6 p i (by omega) (by omega),gaps13 p i (by omega) (by omega)]; omega
  by_cases cut21 : i < (16*p+89)
  · rw [source0 p (16*p+93-1-i) (by omega) (by omega),source7 p i (by omega) (by omega),gaps13 p i (by omega) (by omega)]; omega
  rw [source0 p (16*p+93-1-i) (by omega) (by omega),source7 p i (by omega) (by omega),gaps14 p i (by omega) (by omega)]; omega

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
  · rw [gapsAt6 p (-1) (by omega) (by omega)]
    decide
  intro j lo hi
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hi ⊢
  by_cases c0 : j < 3
  · rw [targetAt0 p (j) (by omega) (by omega), if_neg (by omega), gapsAt6 p (-j) (by omega) (by omega), gapsAt14 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c1 : j < (4*(p:ℤ)+14)
  · rw [targetAt1 p (j) (by omega) (by omega), if_neg (by omega), gapsAt5 p (-j) (by omega) (by omega), gapsAt13 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c2 : j < (4*(p:ℤ)+16)
  · rw [targetAt2 p (j) (by omega) (by omega), if_neg (by omega), gapsAt4 p (-j) (by omega) (by omega), gapsAt12 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c3 : j < (4*(p:ℤ)+17)
  · rw [targetAt3 p (j) (by omega) (by omega), if_neg (by omega), gapsAt3 p (-j) (by omega) (by omega), gapsAt11 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c4 : j < (4*(p:ℤ)+19)
  · rw [targetAt4 p (j) (by omega) (by omega), if_neg (by omega), gapsAt2 p (-j) (by omega) (by omega), gapsAt10 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c5 : j < (8*(p:ℤ)+30)
  · rw [targetAt5 p (j) (by omega) (by omega), if_neg (by omega), gapsAt1 p (-j) (by omega) (by omega), gapsAt9 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c6 : j < (8*(p:ℤ)+32)
  · rw [targetAt6 p (j) (by omega) (by omega), if_neg (by omega), gapsAt0 p (-j) (by omega) (by omega), gapsAt8 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  rw [targetAt7 p (j) (by omega) (by omega), if_pos (by omega), gapsAt7 p (0) (by omega) (by omega)]

end DyadicGapCase2
