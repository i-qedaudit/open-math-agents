import RankRunStep

/-! An exceptional transition of the excess-thirty dyadic family. -/
namespace DyadicGapCase5
open RankRuns LiftCore LiftBags

def source (p : ℕ) : List Run :=
  [⟨1,(p+3),2⟩,
   ⟨((p:ℤ)+4),1,11⟩,
   ⟨((p:ℤ)+5),(2*p+7),2⟩,
   ⟨(3*(p:ℤ)+12),1,3⟩,
   ⟨(3*(p:ℤ)+13),(p+3),2⟩,
   ⟨(4*(p:ℤ)+16),1,10⟩,
   ⟨(4*(p:ℤ)+17),(p+3),2⟩,
   ⟨(5*(p:ℤ)+20),1,3⟩,
   ⟨(5*(p:ℤ)+21),(2*p+7),2⟩,
   ⟨(7*(p:ℤ)+28),1,11⟩,
   ⟨(7*(p:ℤ)+29),(p+3),2⟩,
   ⟨(8*(p:ℤ)+32),1,3⟩]

def gaps (p : ℕ) : List Run :=
  [⟨(-8*(p:ℤ)-31),1,2⟩,
   ⟨(-8*(p:ℤ)-30),(2*p+5),1⟩,
   ⟨(-6*(p:ℤ)-25),1,2⟩,
   ⟨(-6*(p:ℤ)-24),1,8⟩,
   ⟨(-6*(p:ℤ)-23),1,2⟩,
   ⟨(-6*(p:ℤ)-22),(4*p+13),1⟩,
   ⟨(-2*(p:ℤ)-9),1,2⟩,
   ⟨(-2*(p:ℤ)-7),1,2⟩,
   ⟨(-2*(p:ℤ)-6),(2*p+5),1⟩,
   ⟨(-1),1,2⟩,
   ⟨0,1,7⟩,
   ⟨1,1,2⟩,
   ⟨2,(2*p+5),1⟩,
   ⟨(2*(p:ℤ)+7),1,2⟩,
   ⟨(2*(p:ℤ)+9),1,2⟩,
   ⟨(2*(p:ℤ)+10),(4*p+13),1⟩,
   ⟨(6*(p:ℤ)+23),1,2⟩,
   ⟨(6*(p:ℤ)+24),1,8⟩,
   ⟨(6*(p:ℤ)+25),1,2⟩,
   ⟨(6*(p:ℤ)+26),(2*p+5),1⟩,
   ⟨(8*(p:ℤ)+31),1,2⟩]

def target (p : ℕ) : List Run :=
  [⟨1,1,4⟩,
   ⟨2,(2*p+5),2⟩,
   ⟨(2*(p:ℤ)+7),1,4⟩,
   ⟨(2*(p:ℤ)+8),1,8⟩,
   ⟨(2*(p:ℤ)+9),1,4⟩,
   ⟨(2*(p:ℤ)+10),(4*p+13),2⟩,
   ⟨(6*(p:ℤ)+23),1,4⟩,
   ⟨(6*(p:ℤ)+24),1,8⟩,
   ⟨(6*(p:ℤ)+25),1,4⟩,
   ⟨(6*(p:ℤ)+26),(2*p+5),2⟩,
   ⟨(8*(p:ℤ)+31),1,4⟩,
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
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 0) ⟨(-8*(p:ℤ)-31),1,2⟩ ((gaps p).drop 1) (gaps_fit p)
  change (-8*(p:ℤ)-31)≤d ∧ d < (-8*(p:ℤ)-31)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt1 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-30)≤d) (hi : d < (-6*(p:ℤ)-25)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 1) ⟨(-8*(p:ℤ)-30),(2*p+5),1⟩ ((gaps p).drop 2) (gaps_fit p)
  change (-8*(p:ℤ)-30)≤d ∧ d < (-8*(p:ℤ)-30)+((2*p+5):ℕ)
  push_cast
  omega

private theorem gapsAt2 (p : ℕ) (d : ℤ) (lo : (-6*(p:ℤ)-25)≤d) (hi : d < (-6*(p:ℤ)-24)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 2) ⟨(-6*(p:ℤ)-25),1,2⟩ ((gaps p).drop 3) (gaps_fit p)
  change (-6*(p:ℤ)-25)≤d ∧ d < (-6*(p:ℤ)-25)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt3 (p : ℕ) (d : ℤ) (lo : (-6*(p:ℤ)-24)≤d) (hi : d < (-6*(p:ℤ)-23)) :
    multiplicity d (gaps p)=8 := by
  apply multiplicity_at ((gaps p).take 3) ⟨(-6*(p:ℤ)-24),1,8⟩ ((gaps p).drop 4) (gaps_fit p)
  change (-6*(p:ℤ)-24)≤d ∧ d < (-6*(p:ℤ)-24)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt4 (p : ℕ) (d : ℤ) (lo : (-6*(p:ℤ)-23)≤d) (hi : d < (-6*(p:ℤ)-22)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 4) ⟨(-6*(p:ℤ)-23),1,2⟩ ((gaps p).drop 5) (gaps_fit p)
  change (-6*(p:ℤ)-23)≤d ∧ d < (-6*(p:ℤ)-23)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt5 (p : ℕ) (d : ℤ) (lo : (-6*(p:ℤ)-22)≤d) (hi : d < (-2*(p:ℤ)-9)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 5) ⟨(-6*(p:ℤ)-22),(4*p+13),1⟩ ((gaps p).drop 6) (gaps_fit p)
  change (-6*(p:ℤ)-22)≤d ∧ d < (-6*(p:ℤ)-22)+((4*p+13):ℕ)
  push_cast
  omega

private theorem gapsAt6 (p : ℕ) (d : ℤ) (lo : (-2*(p:ℤ)-9)≤d) (hi : d < (-2*(p:ℤ)-8)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 6) ⟨(-2*(p:ℤ)-9),1,2⟩ ((gaps p).drop 7) (gaps_fit p)
  change (-2*(p:ℤ)-9)≤d ∧ d < (-2*(p:ℤ)-9)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt7 (p : ℕ) (d : ℤ) (lo : (-2*(p:ℤ)-7)≤d) (hi : d < (-2*(p:ℤ)-6)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 7) ⟨(-2*(p:ℤ)-7),1,2⟩ ((gaps p).drop 8) (gaps_fit p)
  change (-2*(p:ℤ)-7)≤d ∧ d < (-2*(p:ℤ)-7)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt8 (p : ℕ) (d : ℤ) (lo : (-2*(p:ℤ)-6)≤d) (hi : d < (-1)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 8) ⟨(-2*(p:ℤ)-6),(2*p+5),1⟩ ((gaps p).drop 9) (gaps_fit p)
  change (-2*(p:ℤ)-6)≤d ∧ d < (-2*(p:ℤ)-6)+((2*p+5):ℕ)
  push_cast
  omega

private theorem gapsAt9 (p : ℕ) (d : ℤ) (lo : (-1)≤d) (hi : d < 0) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 9) ⟨(-1),1,2⟩ ((gaps p).drop 10) (gaps_fit p)
  change (-1)≤d ∧ d < (-1)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt10 (p : ℕ) (d : ℤ) (lo : 0≤d) (hi : d < 1) :
    multiplicity d (gaps p)=7 := by
  apply multiplicity_at ((gaps p).take 10) ⟨0,1,7⟩ ((gaps p).drop 11) (gaps_fit p)
  change 0≤d ∧ d < 0+(1:ℕ)
  push_cast
  omega

private theorem gapsAt11 (p : ℕ) (d : ℤ) (lo : 1≤d) (hi : d < 2) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 11) ⟨1,1,2⟩ ((gaps p).drop 12) (gaps_fit p)
  change 1≤d ∧ d < 1+(1:ℕ)
  push_cast
  omega

private theorem gapsAt12 (p : ℕ) (d : ℤ) (lo : 2≤d) (hi : d < (2*(p:ℤ)+7)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 12) ⟨2,(2*p+5),1⟩ ((gaps p).drop 13) (gaps_fit p)
  change 2≤d ∧ d < 2+((2*p+5):ℕ)
  push_cast
  omega

private theorem gapsAt13 (p : ℕ) (d : ℤ) (lo : (2*(p:ℤ)+7)≤d) (hi : d < (2*(p:ℤ)+8)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 13) ⟨(2*(p:ℤ)+7),1,2⟩ ((gaps p).drop 14) (gaps_fit p)
  change (2*(p:ℤ)+7)≤d ∧ d < (2*(p:ℤ)+7)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt14 (p : ℕ) (d : ℤ) (lo : (2*(p:ℤ)+9)≤d) (hi : d < (2*(p:ℤ)+10)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 14) ⟨(2*(p:ℤ)+9),1,2⟩ ((gaps p).drop 15) (gaps_fit p)
  change (2*(p:ℤ)+9)≤d ∧ d < (2*(p:ℤ)+9)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt15 (p : ℕ) (d : ℤ) (lo : (2*(p:ℤ)+10)≤d) (hi : d < (6*(p:ℤ)+23)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 15) ⟨(2*(p:ℤ)+10),(4*p+13),1⟩ ((gaps p).drop 16) (gaps_fit p)
  change (2*(p:ℤ)+10)≤d ∧ d < (2*(p:ℤ)+10)+((4*p+13):ℕ)
  push_cast
  omega

private theorem gapsAt16 (p : ℕ) (d : ℤ) (lo : (6*(p:ℤ)+23)≤d) (hi : d < (6*(p:ℤ)+24)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 16) ⟨(6*(p:ℤ)+23),1,2⟩ ((gaps p).drop 17) (gaps_fit p)
  change (6*(p:ℤ)+23)≤d ∧ d < (6*(p:ℤ)+23)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt17 (p : ℕ) (d : ℤ) (lo : (6*(p:ℤ)+24)≤d) (hi : d < (6*(p:ℤ)+25)) :
    multiplicity d (gaps p)=8 := by
  apply multiplicity_at ((gaps p).take 17) ⟨(6*(p:ℤ)+24),1,8⟩ ((gaps p).drop 18) (gaps_fit p)
  change (6*(p:ℤ)+24)≤d ∧ d < (6*(p:ℤ)+24)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt18 (p : ℕ) (d : ℤ) (lo : (6*(p:ℤ)+25)≤d) (hi : d < (6*(p:ℤ)+26)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 18) ⟨(6*(p:ℤ)+25),1,2⟩ ((gaps p).drop 19) (gaps_fit p)
  change (6*(p:ℤ)+25)≤d ∧ d < (6*(p:ℤ)+25)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt19 (p : ℕ) (d : ℤ) (lo : (6*(p:ℤ)+26)≤d) (hi : d < (8*(p:ℤ)+31)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 19) ⟨(6*(p:ℤ)+26),(2*p+5),1⟩ ((gaps p).drop 20) (gaps_fit p)
  change (6*(p:ℤ)+26)≤d ∧ d < (6*(p:ℤ)+26)+((2*p+5):ℕ)
  push_cast
  omega

private theorem gapsAt20 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+31)≤d) (hi : d < (8*(p:ℤ)+32)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 20) ⟨(8*(p:ℤ)+31),1,2⟩ ((gaps p).drop 21) (gaps_fit p)
  change (8*(p:ℤ)+31)≤d ∧ d < (8*(p:ℤ)+31)+(1:ℕ)
  push_cast
  omega

private theorem gapsHole6 (p : ℕ) (d : ℤ) (lo : (-2*(p:ℤ)-8)≤d) (hi : d < (-2*(p:ℤ)-7)) :
    multiplicity d (gaps p)=0 := by
  simp (disch := omega) [gaps,RankRuns.multiplicity,if_neg]

private theorem gapsHole13 (p : ℕ) (d : ℤ) (lo : (2*(p:ℤ)+8)≤d) (hi : d < (2*(p:ℤ)+9)) :
    multiplicity d (gaps p)=0 := by
  simp (disch := omega) [gaps,RankRuns.multiplicity,if_neg]

private theorem targetAt0 (p : ℕ) (d : ℤ) (lo : 1≤d) (hi : d < 2) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 0) ⟨1,1,4⟩ ((target p).drop 1) (target_fit p)
  change 1≤d ∧ d < 1+(1:ℕ)
  push_cast
  omega

private theorem targetAt1 (p : ℕ) (d : ℤ) (lo : 2≤d) (hi : d < (2*(p:ℤ)+7)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 1) ⟨2,(2*p+5),2⟩ ((target p).drop 2) (target_fit p)
  change 2≤d ∧ d < 2+((2*p+5):ℕ)
  push_cast
  omega

private theorem targetAt2 (p : ℕ) (d : ℤ) (lo : (2*(p:ℤ)+7)≤d) (hi : d < (2*(p:ℤ)+8)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 2) ⟨(2*(p:ℤ)+7),1,4⟩ ((target p).drop 3) (target_fit p)
  change (2*(p:ℤ)+7)≤d ∧ d < (2*(p:ℤ)+7)+(1:ℕ)
  push_cast
  omega

private theorem targetAt3 (p : ℕ) (d : ℤ) (lo : (2*(p:ℤ)+8)≤d) (hi : d < (2*(p:ℤ)+9)) :
    multiplicity d (target p)=8 := by
  apply multiplicity_at ((target p).take 3) ⟨(2*(p:ℤ)+8),1,8⟩ ((target p).drop 4) (target_fit p)
  change (2*(p:ℤ)+8)≤d ∧ d < (2*(p:ℤ)+8)+(1:ℕ)
  push_cast
  omega

private theorem targetAt4 (p : ℕ) (d : ℤ) (lo : (2*(p:ℤ)+9)≤d) (hi : d < (2*(p:ℤ)+10)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 4) ⟨(2*(p:ℤ)+9),1,4⟩ ((target p).drop 5) (target_fit p)
  change (2*(p:ℤ)+9)≤d ∧ d < (2*(p:ℤ)+9)+(1:ℕ)
  push_cast
  omega

private theorem targetAt5 (p : ℕ) (d : ℤ) (lo : (2*(p:ℤ)+10)≤d) (hi : d < (6*(p:ℤ)+23)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 5) ⟨(2*(p:ℤ)+10),(4*p+13),2⟩ ((target p).drop 6) (target_fit p)
  change (2*(p:ℤ)+10)≤d ∧ d < (2*(p:ℤ)+10)+((4*p+13):ℕ)
  push_cast
  omega

private theorem targetAt6 (p : ℕ) (d : ℤ) (lo : (6*(p:ℤ)+23)≤d) (hi : d < (6*(p:ℤ)+24)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 6) ⟨(6*(p:ℤ)+23),1,4⟩ ((target p).drop 7) (target_fit p)
  change (6*(p:ℤ)+23)≤d ∧ d < (6*(p:ℤ)+23)+(1:ℕ)
  push_cast
  omega

private theorem targetAt7 (p : ℕ) (d : ℤ) (lo : (6*(p:ℤ)+24)≤d) (hi : d < (6*(p:ℤ)+25)) :
    multiplicity d (target p)=8 := by
  apply multiplicity_at ((target p).take 7) ⟨(6*(p:ℤ)+24),1,8⟩ ((target p).drop 8) (target_fit p)
  change (6*(p:ℤ)+24)≤d ∧ d < (6*(p:ℤ)+24)+(1:ℕ)
  push_cast
  omega

private theorem targetAt8 (p : ℕ) (d : ℤ) (lo : (6*(p:ℤ)+25)≤d) (hi : d < (6*(p:ℤ)+26)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 8) ⟨(6*(p:ℤ)+25),1,4⟩ ((target p).drop 9) (target_fit p)
  change (6*(p:ℤ)+25)≤d ∧ d < (6*(p:ℤ)+25)+(1:ℕ)
  push_cast
  omega

private theorem targetAt9 (p : ℕ) (d : ℤ) (lo : (6*(p:ℤ)+26)≤d) (hi : d < (8*(p:ℤ)+31)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 9) ⟨(6*(p:ℤ)+26),(2*p+5),2⟩ ((target p).drop 10) (target_fit p)
  change (6*(p:ℤ)+26)≤d ∧ d < (6*(p:ℤ)+26)+((2*p+5):ℕ)
  push_cast
  omega

private theorem targetAt10 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+31)≤d) (hi : d < (8*(p:ℤ)+32)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 10) ⟨(8*(p:ℤ)+31),1,4⟩ ((target p).drop 11) (target_fit p)
  change (8*(p:ℤ)+31)≤d ∧ d < (8*(p:ℤ)+31)+(1:ℕ)
  push_cast
  omega

private theorem targetAt11 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+32)≤d) (hi : d < (8*(p:ℤ)+33)) :
    multiplicity d (target p)=7 := by
  apply multiplicity_at ((target p).take 11) ⟨(8*(p:ℤ)+32),1,7⟩ ((target p).drop 12) (target_fit p)
  change (8*(p:ℤ)+32)≤d ∧ d < (8*(p:ℤ)+32)+(1:ℕ)
  push_cast
  omega


private theorem source0 (p i : ℕ) (lo : 0 ≤ i) (hi : i < (2*p+6)) :
    value (source p) i=1+(((i-0)/2:ℕ):ℤ) := by
  have off : total ((source p).take 0)=0 := by norm_num [source,total,span,List.take]
  have parts : ((source p).take 0)++⟨1,(p+3),2⟩::((source p).drop 1)=source p := by rfl
  have h := value_at ((source p).take 0) ⟨1,(p+3),2⟩ ((source p).drop 1) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source1 (p i : ℕ) (lo : (2*p+6) ≤ i) (hi : i < (2*p+17)) :
    value (source p) i=((p:ℤ)+4)+(((i-(2*p+6))/11:ℕ):ℤ) := by
  have off : total ((source p).take 1)=(2*p+6) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 1)++⟨((p:ℤ)+4),1,11⟩::((source p).drop 2)=source p := by rfl
  have h := value_at ((source p).take 1) ⟨((p:ℤ)+4),1,11⟩ ((source p).drop 2) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source2 (p i : ℕ) (lo : (2*p+17) ≤ i) (hi : i < (6*p+31)) :
    value (source p) i=((p:ℤ)+5)+(((i-(2*p+17))/2:ℕ):ℤ) := by
  have off : total ((source p).take 2)=(2*p+17) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 2)++⟨((p:ℤ)+5),(2*p+7),2⟩::((source p).drop 3)=source p := by rfl
  have h := value_at ((source p).take 2) ⟨((p:ℤ)+5),(2*p+7),2⟩ ((source p).drop 3) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source3 (p i : ℕ) (lo : (6*p+31) ≤ i) (hi : i < (6*p+34)) :
    value (source p) i=(3*(p:ℤ)+12)+(((i-(6*p+31))/3:ℕ):ℤ) := by
  have off : total ((source p).take 3)=(6*p+31) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 3)++⟨(3*(p:ℤ)+12),1,3⟩::((source p).drop 4)=source p := by rfl
  have h := value_at ((source p).take 3) ⟨(3*(p:ℤ)+12),1,3⟩ ((source p).drop 4) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source4 (p i : ℕ) (lo : (6*p+34) ≤ i) (hi : i < (8*p+40)) :
    value (source p) i=(3*(p:ℤ)+13)+(((i-(6*p+34))/2:ℕ):ℤ) := by
  have off : total ((source p).take 4)=(6*p+34) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 4)++⟨(3*(p:ℤ)+13),(p+3),2⟩::((source p).drop 5)=source p := by rfl
  have h := value_at ((source p).take 4) ⟨(3*(p:ℤ)+13),(p+3),2⟩ ((source p).drop 5) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source5 (p i : ℕ) (lo : (8*p+40) ≤ i) (hi : i < (8*p+50)) :
    value (source p) i=(4*(p:ℤ)+16)+(((i-(8*p+40))/10:ℕ):ℤ) := by
  have off : total ((source p).take 5)=(8*p+40) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 5)++⟨(4*(p:ℤ)+16),1,10⟩::((source p).drop 6)=source p := by rfl
  have h := value_at ((source p).take 5) ⟨(4*(p:ℤ)+16),1,10⟩ ((source p).drop 6) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source6 (p i : ℕ) (lo : (8*p+50) ≤ i) (hi : i < (10*p+56)) :
    value (source p) i=(4*(p:ℤ)+17)+(((i-(8*p+50))/2:ℕ):ℤ) := by
  have off : total ((source p).take 6)=(8*p+50) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 6)++⟨(4*(p:ℤ)+17),(p+3),2⟩::((source p).drop 7)=source p := by rfl
  have h := value_at ((source p).take 6) ⟨(4*(p:ℤ)+17),(p+3),2⟩ ((source p).drop 7) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source7 (p i : ℕ) (lo : (10*p+56) ≤ i) (hi : i < (10*p+59)) :
    value (source p) i=(5*(p:ℤ)+20)+(((i-(10*p+56))/3:ℕ):ℤ) := by
  have off : total ((source p).take 7)=(10*p+56) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 7)++⟨(5*(p:ℤ)+20),1,3⟩::((source p).drop 8)=source p := by rfl
  have h := value_at ((source p).take 7) ⟨(5*(p:ℤ)+20),1,3⟩ ((source p).drop 8) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source8 (p i : ℕ) (lo : (10*p+59) ≤ i) (hi : i < (14*p+73)) :
    value (source p) i=(5*(p:ℤ)+21)+(((i-(10*p+59))/2:ℕ):ℤ) := by
  have off : total ((source p).take 8)=(10*p+59) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 8)++⟨(5*(p:ℤ)+21),(2*p+7),2⟩::((source p).drop 9)=source p := by rfl
  have h := value_at ((source p).take 8) ⟨(5*(p:ℤ)+21),(2*p+7),2⟩ ((source p).drop 9) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source9 (p i : ℕ) (lo : (14*p+73) ≤ i) (hi : i < (14*p+84)) :
    value (source p) i=(7*(p:ℤ)+28)+(((i-(14*p+73))/11:ℕ):ℤ) := by
  have off : total ((source p).take 9)=(14*p+73) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 9)++⟨(7*(p:ℤ)+28),1,11⟩::((source p).drop 10)=source p := by rfl
  have h := value_at ((source p).take 9) ⟨(7*(p:ℤ)+28),1,11⟩ ((source p).drop 10) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source10 (p i : ℕ) (lo : (14*p+84) ≤ i) (hi : i < (16*p+90)) :
    value (source p) i=(7*(p:ℤ)+29)+(((i-(14*p+84))/2:ℕ):ℤ) := by
  have off : total ((source p).take 10)=(14*p+84) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 10)++⟨(7*(p:ℤ)+29),(p+3),2⟩::((source p).drop 11)=source p := by rfl
  have h := value_at ((source p).take 10) ⟨(7*(p:ℤ)+29),(p+3),2⟩ ((source p).drop 11) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source11 (p i : ℕ) (lo : (16*p+90) ≤ i) (hi : i < (16*p+93)) :
    value (source p) i=(8*(p:ℤ)+32)+(((i-(16*p+90))/3:ℕ):ℤ) := by
  have off : total ((source p).take 11)=(16*p+90) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 11)++⟨(8*(p:ℤ)+32),1,3⟩::((source p).drop 12)=source p := by rfl
  have h := value_at ((source p).take 11) ⟨(8*(p:ℤ)+32),1,3⟩ ((source p).drop 12) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps0 (p i : ℕ) (lo : 0 ≤ i) (hi : i < 2) :
    value (gaps p) i=(-8*(p:ℤ)-31)+(((i-0)/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 0)=0 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 0)++⟨(-8*(p:ℤ)-31),1,2⟩::((gaps p).drop 1)=gaps p := by rfl
  have h := value_at ((gaps p).take 0) ⟨(-8*(p:ℤ)-31),1,2⟩ ((gaps p).drop 1) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps1 (p i : ℕ) (lo : 2 ≤ i) (hi : i < (2*p+7)) :
    value (gaps p) i=(-8*(p:ℤ)-30)+(((i-2)/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 1)=2 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 1)++⟨(-8*(p:ℤ)-30),(2*p+5),1⟩::((gaps p).drop 2)=gaps p := by rfl
  have h := value_at ((gaps p).take 1) ⟨(-8*(p:ℤ)-30),(2*p+5),1⟩ ((gaps p).drop 2) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps2 (p i : ℕ) (lo : (2*p+7) ≤ i) (hi : i < (2*p+9)) :
    value (gaps p) i=(-6*(p:ℤ)-25)+(((i-(2*p+7))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 2)=(2*p+7) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 2)++⟨(-6*(p:ℤ)-25),1,2⟩::((gaps p).drop 3)=gaps p := by rfl
  have h := value_at ((gaps p).take 2) ⟨(-6*(p:ℤ)-25),1,2⟩ ((gaps p).drop 3) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps3 (p i : ℕ) (lo : (2*p+9) ≤ i) (hi : i < (2*p+17)) :
    value (gaps p) i=(-6*(p:ℤ)-24)+(((i-(2*p+9))/8:ℕ):ℤ) := by
  have off : total ((gaps p).take 3)=(2*p+9) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 3)++⟨(-6*(p:ℤ)-24),1,8⟩::((gaps p).drop 4)=gaps p := by rfl
  have h := value_at ((gaps p).take 3) ⟨(-6*(p:ℤ)-24),1,8⟩ ((gaps p).drop 4) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps4 (p i : ℕ) (lo : (2*p+17) ≤ i) (hi : i < (2*p+19)) :
    value (gaps p) i=(-6*(p:ℤ)-23)+(((i-(2*p+17))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 4)=(2*p+17) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 4)++⟨(-6*(p:ℤ)-23),1,2⟩::((gaps p).drop 5)=gaps p := by rfl
  have h := value_at ((gaps p).take 4) ⟨(-6*(p:ℤ)-23),1,2⟩ ((gaps p).drop 5) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps5 (p i : ℕ) (lo : (2*p+19) ≤ i) (hi : i < (6*p+32)) :
    value (gaps p) i=(-6*(p:ℤ)-22)+(((i-(2*p+19))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 5)=(2*p+19) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 5)++⟨(-6*(p:ℤ)-22),(4*p+13),1⟩::((gaps p).drop 6)=gaps p := by rfl
  have h := value_at ((gaps p).take 5) ⟨(-6*(p:ℤ)-22),(4*p+13),1⟩ ((gaps p).drop 6) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps6 (p i : ℕ) (lo : (6*p+32) ≤ i) (hi : i < (6*p+34)) :
    value (gaps p) i=(-2*(p:ℤ)-9)+(((i-(6*p+32))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 6)=(6*p+32) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 6)++⟨(-2*(p:ℤ)-9),1,2⟩::((gaps p).drop 7)=gaps p := by rfl
  have h := value_at ((gaps p).take 6) ⟨(-2*(p:ℤ)-9),1,2⟩ ((gaps p).drop 7) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps7 (p i : ℕ) (lo : (6*p+34) ≤ i) (hi : i < (6*p+36)) :
    value (gaps p) i=(-2*(p:ℤ)-7)+(((i-(6*p+34))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 7)=(6*p+34) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 7)++⟨(-2*(p:ℤ)-7),1,2⟩::((gaps p).drop 8)=gaps p := by rfl
  have h := value_at ((gaps p).take 7) ⟨(-2*(p:ℤ)-7),1,2⟩ ((gaps p).drop 8) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps8 (p i : ℕ) (lo : (6*p+36) ≤ i) (hi : i < (8*p+41)) :
    value (gaps p) i=(-2*(p:ℤ)-6)+(((i-(6*p+36))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 8)=(6*p+36) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 8)++⟨(-2*(p:ℤ)-6),(2*p+5),1⟩::((gaps p).drop 9)=gaps p := by rfl
  have h := value_at ((gaps p).take 8) ⟨(-2*(p:ℤ)-6),(2*p+5),1⟩ ((gaps p).drop 9) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps9 (p i : ℕ) (lo : (8*p+41) ≤ i) (hi : i < (8*p+43)) :
    value (gaps p) i=(-1)+(((i-(8*p+41))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 9)=(8*p+41) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 9)++⟨(-1),1,2⟩::((gaps p).drop 10)=gaps p := by rfl
  have h := value_at ((gaps p).take 9) ⟨(-1),1,2⟩ ((gaps p).drop 10) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps10 (p i : ℕ) (lo : (8*p+43) ≤ i) (hi : i < (8*p+50)) :
    value (gaps p) i=0+(((i-(8*p+43))/7:ℕ):ℤ) := by
  have off : total ((gaps p).take 10)=(8*p+43) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 10)++⟨0,1,7⟩::((gaps p).drop 11)=gaps p := by rfl
  have h := value_at ((gaps p).take 10) ⟨0,1,7⟩ ((gaps p).drop 11) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps11 (p i : ℕ) (lo : (8*p+50) ≤ i) (hi : i < (8*p+52)) :
    value (gaps p) i=1+(((i-(8*p+50))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 11)=(8*p+50) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 11)++⟨1,1,2⟩::((gaps p).drop 12)=gaps p := by rfl
  have h := value_at ((gaps p).take 11) ⟨1,1,2⟩ ((gaps p).drop 12) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps12 (p i : ℕ) (lo : (8*p+52) ≤ i) (hi : i < (10*p+57)) :
    value (gaps p) i=2+(((i-(8*p+52))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 12)=(8*p+52) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 12)++⟨2,(2*p+5),1⟩::((gaps p).drop 13)=gaps p := by rfl
  have h := value_at ((gaps p).take 12) ⟨2,(2*p+5),1⟩ ((gaps p).drop 13) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps13 (p i : ℕ) (lo : (10*p+57) ≤ i) (hi : i < (10*p+59)) :
    value (gaps p) i=(2*(p:ℤ)+7)+(((i-(10*p+57))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 13)=(10*p+57) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 13)++⟨(2*(p:ℤ)+7),1,2⟩::((gaps p).drop 14)=gaps p := by rfl
  have h := value_at ((gaps p).take 13) ⟨(2*(p:ℤ)+7),1,2⟩ ((gaps p).drop 14) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps14 (p i : ℕ) (lo : (10*p+59) ≤ i) (hi : i < (10*p+61)) :
    value (gaps p) i=(2*(p:ℤ)+9)+(((i-(10*p+59))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 14)=(10*p+59) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 14)++⟨(2*(p:ℤ)+9),1,2⟩::((gaps p).drop 15)=gaps p := by rfl
  have h := value_at ((gaps p).take 14) ⟨(2*(p:ℤ)+9),1,2⟩ ((gaps p).drop 15) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps15 (p i : ℕ) (lo : (10*p+61) ≤ i) (hi : i < (14*p+74)) :
    value (gaps p) i=(2*(p:ℤ)+10)+(((i-(10*p+61))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 15)=(10*p+61) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 15)++⟨(2*(p:ℤ)+10),(4*p+13),1⟩::((gaps p).drop 16)=gaps p := by rfl
  have h := value_at ((gaps p).take 15) ⟨(2*(p:ℤ)+10),(4*p+13),1⟩ ((gaps p).drop 16) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps16 (p i : ℕ) (lo : (14*p+74) ≤ i) (hi : i < (14*p+76)) :
    value (gaps p) i=(6*(p:ℤ)+23)+(((i-(14*p+74))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 16)=(14*p+74) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 16)++⟨(6*(p:ℤ)+23),1,2⟩::((gaps p).drop 17)=gaps p := by rfl
  have h := value_at ((gaps p).take 16) ⟨(6*(p:ℤ)+23),1,2⟩ ((gaps p).drop 17) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps17 (p i : ℕ) (lo : (14*p+76) ≤ i) (hi : i < (14*p+84)) :
    value (gaps p) i=(6*(p:ℤ)+24)+(((i-(14*p+76))/8:ℕ):ℤ) := by
  have off : total ((gaps p).take 17)=(14*p+76) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 17)++⟨(6*(p:ℤ)+24),1,8⟩::((gaps p).drop 18)=gaps p := by rfl
  have h := value_at ((gaps p).take 17) ⟨(6*(p:ℤ)+24),1,8⟩ ((gaps p).drop 18) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps18 (p i : ℕ) (lo : (14*p+84) ≤ i) (hi : i < (14*p+86)) :
    value (gaps p) i=(6*(p:ℤ)+25)+(((i-(14*p+84))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 18)=(14*p+84) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 18)++⟨(6*(p:ℤ)+25),1,2⟩::((gaps p).drop 19)=gaps p := by rfl
  have h := value_at ((gaps p).take 18) ⟨(6*(p:ℤ)+25),1,2⟩ ((gaps p).drop 19) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps19 (p i : ℕ) (lo : (14*p+86) ≤ i) (hi : i < (16*p+91)) :
    value (gaps p) i=(6*(p:ℤ)+26)+(((i-(14*p+86))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 19)=(14*p+86) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 19)++⟨(6*(p:ℤ)+26),(2*p+5),1⟩::((gaps p).drop 20)=gaps p := by rfl
  have h := value_at ((gaps p).take 19) ⟨(6*(p:ℤ)+26),(2*p+5),1⟩ ((gaps p).drop 20) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps20 (p i : ℕ) (lo : (16*p+91) ≤ i) (hi : i < (16*p+93)) :
    value (gaps p) i=(8*(p:ℤ)+31)+(((i-(16*p+91))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 20)=(16*p+91) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 20)++⟨(8*(p:ℤ)+31),1,2⟩::((gaps p).drop 21)=gaps p := by rfl
  have h := value_at ((gaps p).take 20) ⟨(8*(p:ℤ)+31),1,2⟩ ((gaps p).drop 21) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

theorem rank_identity (p i : ℕ) (hi : i<total (source p)) :
    value (source p) (total (source p)-1-i)-value (source p) i = -value (gaps p) i := by
  have size : total (source p)=16*p+93 := by simp [source,total,span]; omega
  rw [size] at hi ⊢
  by_cases cut0 : i < 2
  · rw [source11 p (16*p+93-1-i) (by omega) (by omega),source0 p i (by omega) (by omega),gaps0 p i (by omega) (by omega)]; omega
  by_cases cut1 : i < 3
  · rw [source11 p (16*p+93-1-i) (by omega) (by omega),source0 p i (by omega) (by omega),gaps1 p i (by omega) (by omega)]; omega
  by_cases cut2 : i < (2*p+6)
  · rw [source10 p (16*p+93-1-i) (by omega) (by omega),source0 p i (by omega) (by omega),gaps1 p i (by omega) (by omega)]; omega
  by_cases cut3 : i < (2*p+7)
  · rw [source10 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps1 p i (by omega) (by omega)]; omega
  by_cases cut4 : i < (2*p+9)
  · rw [source10 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps2 p i (by omega) (by omega)]; omega
  by_cases cut5 : i < (2*p+17)
  · rw [source9 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps3 p i (by omega) (by omega)]; omega
  by_cases cut6 : i < (2*p+19)
  · rw [source9 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps4 p i (by omega) (by omega)]; omega
  by_cases cut7 : i < (2*p+20)
  · rw [source9 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps5 p i (by omega) (by omega)]; omega
  by_cases cut8 : i < (6*p+31)
  · rw [source8 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps5 p i (by omega) (by omega)]; omega
  by_cases cut9 : i < (6*p+32)
  · rw [source8 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps5 p i (by omega) (by omega)]; omega
  by_cases cut10 : i < (6*p+34)
  · rw [source8 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps6 p i (by omega) (by omega)]; omega
  by_cases cut11 : i < (6*p+36)
  · rw [source7 p (16*p+93-1-i) (by omega) (by omega),source4 p i (by omega) (by omega),gaps7 p i (by omega) (by omega)]; omega
  by_cases cut12 : i < (6*p+37)
  · rw [source7 p (16*p+93-1-i) (by omega) (by omega),source4 p i (by omega) (by omega),gaps8 p i (by omega) (by omega)]; omega
  by_cases cut13 : i < (8*p+40)
  · rw [source6 p (16*p+93-1-i) (by omega) (by omega),source4 p i (by omega) (by omega),gaps8 p i (by omega) (by omega)]; omega
  by_cases cut14 : i < (8*p+41)
  · rw [source6 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps8 p i (by omega) (by omega)]; omega
  by_cases cut15 : i < (8*p+43)
  · rw [source6 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps9 p i (by omega) (by omega)]; omega
  by_cases cut16 : i < (8*p+50)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps10 p i (by omega) (by omega)]; omega
  by_cases cut17 : i < (8*p+52)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source6 p i (by omega) (by omega),gaps11 p i (by omega) (by omega)]; omega
  by_cases cut18 : i < (8*p+53)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source6 p i (by omega) (by omega),gaps12 p i (by omega) (by omega)]; omega
  by_cases cut19 : i < (10*p+56)
  · rw [source4 p (16*p+93-1-i) (by omega) (by omega),source6 p i (by omega) (by omega),gaps12 p i (by omega) (by omega)]; omega
  by_cases cut20 : i < (10*p+57)
  · rw [source4 p (16*p+93-1-i) (by omega) (by omega),source7 p i (by omega) (by omega),gaps12 p i (by omega) (by omega)]; omega
  by_cases cut21 : i < (10*p+59)
  · rw [source4 p (16*p+93-1-i) (by omega) (by omega),source7 p i (by omega) (by omega),gaps13 p i (by omega) (by omega)]; omega
  by_cases cut22 : i < (10*p+61)
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source8 p i (by omega) (by omega),gaps14 p i (by omega) (by omega)]; omega
  by_cases cut23 : i < (10*p+62)
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source8 p i (by omega) (by omega),gaps15 p i (by omega) (by omega)]; omega
  by_cases cut24 : i < (14*p+73)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source8 p i (by omega) (by omega),gaps15 p i (by omega) (by omega)]; omega
  by_cases cut25 : i < (14*p+74)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source9 p i (by omega) (by omega),gaps15 p i (by omega) (by omega)]; omega
  by_cases cut26 : i < (14*p+76)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source9 p i (by omega) (by omega),gaps16 p i (by omega) (by omega)]; omega
  by_cases cut27 : i < (14*p+84)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source9 p i (by omega) (by omega),gaps17 p i (by omega) (by omega)]; omega
  by_cases cut28 : i < (14*p+86)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source10 p i (by omega) (by omega),gaps18 p i (by omega) (by omega)]; omega
  by_cases cut29 : i < (14*p+87)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source10 p i (by omega) (by omega),gaps19 p i (by omega) (by omega)]; omega
  by_cases cut30 : i < (16*p+90)
  · rw [source0 p (16*p+93-1-i) (by omega) (by omega),source10 p i (by omega) (by omega),gaps19 p i (by omega) (by omega)]; omega
  by_cases cut31 : i < (16*p+91)
  · rw [source0 p (16*p+93-1-i) (by omega) (by omega),source11 p i (by omega) (by omega),gaps19 p i (by omega) (by omega)]; omega
  rw [source0 p (16*p+93-1-i) (by omega) (by omega),source11 p i (by omega) (by omega),gaps20 p i (by omega) (by omega)]; omega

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
  · rw [gapsAt9 p (-1) (by omega) (by omega)]
    decide
  intro j lo hi
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hi ⊢
  by_cases c0 : j < 2
  · rw [targetAt0 p (j) (by omega) (by omega), if_neg (by omega), gapsAt9 p (-j) (by omega) (by omega), gapsAt20 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c1 : j < (2*(p:ℤ)+7)
  · rw [targetAt1 p (j) (by omega) (by omega), if_neg (by omega), gapsAt8 p (-j) (by omega) (by omega), gapsAt19 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c2 : j < (2*(p:ℤ)+8)
  · rw [targetAt2 p (j) (by omega) (by omega), if_neg (by omega), gapsAt7 p (-j) (by omega) (by omega), gapsAt18 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c3 : j < (2*(p:ℤ)+9)
  · rw [targetAt3 p (j) (by omega) (by omega), if_neg (by omega), gapsHole6 p (-j) (by omega) (by omega), gapsAt17 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c4 : j < (2*(p:ℤ)+10)
  · rw [targetAt4 p (j) (by omega) (by omega), if_neg (by omega), gapsAt6 p (-j) (by omega) (by omega), gapsAt16 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c5 : j < (6*(p:ℤ)+23)
  · rw [targetAt5 p (j) (by omega) (by omega), if_neg (by omega), gapsAt5 p (-j) (by omega) (by omega), gapsAt15 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c6 : j < (6*(p:ℤ)+24)
  · rw [targetAt6 p (j) (by omega) (by omega), if_neg (by omega), gapsAt4 p (-j) (by omega) (by omega), gapsAt14 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c7 : j < (6*(p:ℤ)+25)
  · rw [targetAt7 p (j) (by omega) (by omega), if_neg (by omega), gapsAt3 p (-j) (by omega) (by omega), gapsHole13 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c8 : j < (6*(p:ℤ)+26)
  · rw [targetAt8 p (j) (by omega) (by omega), if_neg (by omega), gapsAt2 p (-j) (by omega) (by omega), gapsAt13 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c9 : j < (8*(p:ℤ)+31)
  · rw [targetAt9 p (j) (by omega) (by omega), if_neg (by omega), gapsAt1 p (-j) (by omega) (by omega), gapsAt12 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c10 : j < (8*(p:ℤ)+32)
  · rw [targetAt10 p (j) (by omega) (by omega), if_neg (by omega), gapsAt0 p (-j) (by omega) (by omega), gapsAt11 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  rw [targetAt11 p (j) (by omega) (by omega), if_pos (by omega), gapsAt10 p (0) (by omega) (by omega)]

end DyadicGapCase5
