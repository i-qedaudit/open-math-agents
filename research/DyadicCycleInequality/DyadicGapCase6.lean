import RankRunStep

/-! An exceptional transition of the excess-thirty dyadic family. -/
namespace DyadicGapCase6
open RankRuns LiftCore LiftBags

def source (p : ℕ) : List Run :=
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

def gaps (p : ℕ) : List Run :=
  [⟨(-8*(p:ℤ)-31),1,4⟩,
   ⟨(-8*(p:ℤ)-30),1,2⟩,
   ⟨(-8*(p:ℤ)-29),2,1⟩,
   ⟨(-8*(p:ℤ)-27),1,2⟩,
   ⟨(-8*(p:ℤ)-26),(4*p+5),1⟩,
   ⟨(-4*(p:ℤ)-21),1,2⟩,
   ⟨(-4*(p:ℤ)-20),2,1⟩,
   ⟨(-4*(p:ℤ)-18),1,2⟩,
   ⟨(-4*(p:ℤ)-17),1,4⟩,
   ⟨(-4*(p:ℤ)-16),1,1⟩,
   ⟨(-4*(p:ℤ)-15),1,4⟩,
   ⟨(-4*(p:ℤ)-14),1,2⟩,
   ⟨(-4*(p:ℤ)-13),2,1⟩,
   ⟨(-4*(p:ℤ)-11),1,2⟩,
   ⟨(-4*(p:ℤ)-10),(8*p+21),1⟩,
   ⟨(4*(p:ℤ)+11),1,2⟩,
   ⟨(4*(p:ℤ)+12),2,1⟩,
   ⟨(4*(p:ℤ)+14),1,2⟩,
   ⟨(4*(p:ℤ)+15),1,4⟩,
   ⟨(4*(p:ℤ)+16),1,1⟩,
   ⟨(4*(p:ℤ)+17),1,4⟩,
   ⟨(4*(p:ℤ)+18),1,2⟩,
   ⟨(4*(p:ℤ)+19),2,1⟩,
   ⟨(4*(p:ℤ)+21),1,2⟩,
   ⟨(4*(p:ℤ)+22),(4*p+5),1⟩,
   ⟨(8*(p:ℤ)+27),1,2⟩,
   ⟨(8*(p:ℤ)+28),2,1⟩,
   ⟨(8*(p:ℤ)+30),1,2⟩,
   ⟨(8*(p:ℤ)+31),1,4⟩]

def target (p : ℕ) : List Run :=
  [⟨1,1,5⟩,
   ⟨2,1,3⟩,
   ⟨3,2,2⟩,
   ⟨5,1,3⟩,
   ⟨6,(4*p+5),2⟩,
   ⟨(4*(p:ℤ)+11),1,4⟩,
   ⟨(4*(p:ℤ)+12),2,2⟩,
   ⟨(4*(p:ℤ)+14),1,4⟩,
   ⟨(4*(p:ℤ)+15),1,8⟩,
   ⟨(4*(p:ℤ)+16),1,2⟩,
   ⟨(4*(p:ℤ)+17),1,8⟩,
   ⟨(4*(p:ℤ)+18),1,4⟩,
   ⟨(4*(p:ℤ)+19),2,2⟩,
   ⟨(4*(p:ℤ)+21),1,4⟩,
   ⟨(4*(p:ℤ)+22),(4*p+5),2⟩,
   ⟨(8*(p:ℤ)+27),1,3⟩,
   ⟨(8*(p:ℤ)+28),2,2⟩,
   ⟨(8*(p:ℤ)+30),1,3⟩,
   ⟨(8*(p:ℤ)+31),1,5⟩,
   ⟨(8*(p:ℤ)+32),1,1⟩]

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
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 1) ⟨(-8*(p:ℤ)-30),1,2⟩ ((gaps p).drop 2) (gaps_fit p)
  change (-8*(p:ℤ)-30)≤d ∧ d < (-8*(p:ℤ)-30)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt2 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-29)≤d) (hi : d < (-8*(p:ℤ)-27)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 2) ⟨(-8*(p:ℤ)-29),2,1⟩ ((gaps p).drop 3) (gaps_fit p)
  change (-8*(p:ℤ)-29)≤d ∧ d < (-8*(p:ℤ)-29)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt3 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-27)≤d) (hi : d < (-8*(p:ℤ)-26)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 3) ⟨(-8*(p:ℤ)-27),1,2⟩ ((gaps p).drop 4) (gaps_fit p)
  change (-8*(p:ℤ)-27)≤d ∧ d < (-8*(p:ℤ)-27)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt4 (p : ℕ) (d : ℤ) (lo : (-8*(p:ℤ)-26)≤d) (hi : d < (-4*(p:ℤ)-21)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 4) ⟨(-8*(p:ℤ)-26),(4*p+5),1⟩ ((gaps p).drop 5) (gaps_fit p)
  change (-8*(p:ℤ)-26)≤d ∧ d < (-8*(p:ℤ)-26)+((4*p+5):ℕ)
  push_cast
  omega

private theorem gapsAt5 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-21)≤d) (hi : d < (-4*(p:ℤ)-20)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 5) ⟨(-4*(p:ℤ)-21),1,2⟩ ((gaps p).drop 6) (gaps_fit p)
  change (-4*(p:ℤ)-21)≤d ∧ d < (-4*(p:ℤ)-21)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt6 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-20)≤d) (hi : d < (-4*(p:ℤ)-18)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 6) ⟨(-4*(p:ℤ)-20),2,1⟩ ((gaps p).drop 7) (gaps_fit p)
  change (-4*(p:ℤ)-20)≤d ∧ d < (-4*(p:ℤ)-20)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt7 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-18)≤d) (hi : d < (-4*(p:ℤ)-17)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 7) ⟨(-4*(p:ℤ)-18),1,2⟩ ((gaps p).drop 8) (gaps_fit p)
  change (-4*(p:ℤ)-18)≤d ∧ d < (-4*(p:ℤ)-18)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt8 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-17)≤d) (hi : d < (-4*(p:ℤ)-16)) :
    multiplicity d (gaps p)=4 := by
  apply multiplicity_at ((gaps p).take 8) ⟨(-4*(p:ℤ)-17),1,4⟩ ((gaps p).drop 9) (gaps_fit p)
  change (-4*(p:ℤ)-17)≤d ∧ d < (-4*(p:ℤ)-17)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt9 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-16)≤d) (hi : d < (-4*(p:ℤ)-15)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 9) ⟨(-4*(p:ℤ)-16),1,1⟩ ((gaps p).drop 10) (gaps_fit p)
  change (-4*(p:ℤ)-16)≤d ∧ d < (-4*(p:ℤ)-16)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt10 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-15)≤d) (hi : d < (-4*(p:ℤ)-14)) :
    multiplicity d (gaps p)=4 := by
  apply multiplicity_at ((gaps p).take 10) ⟨(-4*(p:ℤ)-15),1,4⟩ ((gaps p).drop 11) (gaps_fit p)
  change (-4*(p:ℤ)-15)≤d ∧ d < (-4*(p:ℤ)-15)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt11 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-14)≤d) (hi : d < (-4*(p:ℤ)-13)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 11) ⟨(-4*(p:ℤ)-14),1,2⟩ ((gaps p).drop 12) (gaps_fit p)
  change (-4*(p:ℤ)-14)≤d ∧ d < (-4*(p:ℤ)-14)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt12 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-13)≤d) (hi : d < (-4*(p:ℤ)-11)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 12) ⟨(-4*(p:ℤ)-13),2,1⟩ ((gaps p).drop 13) (gaps_fit p)
  change (-4*(p:ℤ)-13)≤d ∧ d < (-4*(p:ℤ)-13)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt13 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-11)≤d) (hi : d < (-4*(p:ℤ)-10)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 13) ⟨(-4*(p:ℤ)-11),1,2⟩ ((gaps p).drop 14) (gaps_fit p)
  change (-4*(p:ℤ)-11)≤d ∧ d < (-4*(p:ℤ)-11)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt14 (p : ℕ) (d : ℤ) (lo : (-4*(p:ℤ)-10)≤d) (hi : d < (4*(p:ℤ)+11)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 14) ⟨(-4*(p:ℤ)-10),(8*p+21),1⟩ ((gaps p).drop 15) (gaps_fit p)
  change (-4*(p:ℤ)-10)≤d ∧ d < (-4*(p:ℤ)-10)+((8*p+21):ℕ)
  push_cast
  omega

private theorem gapsAt15 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+11)≤d) (hi : d < (4*(p:ℤ)+12)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 15) ⟨(4*(p:ℤ)+11),1,2⟩ ((gaps p).drop 16) (gaps_fit p)
  change (4*(p:ℤ)+11)≤d ∧ d < (4*(p:ℤ)+11)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt16 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+12)≤d) (hi : d < (4*(p:ℤ)+14)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 16) ⟨(4*(p:ℤ)+12),2,1⟩ ((gaps p).drop 17) (gaps_fit p)
  change (4*(p:ℤ)+12)≤d ∧ d < (4*(p:ℤ)+12)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt17 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+14)≤d) (hi : d < (4*(p:ℤ)+15)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 17) ⟨(4*(p:ℤ)+14),1,2⟩ ((gaps p).drop 18) (gaps_fit p)
  change (4*(p:ℤ)+14)≤d ∧ d < (4*(p:ℤ)+14)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt18 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+15)≤d) (hi : d < (4*(p:ℤ)+16)) :
    multiplicity d (gaps p)=4 := by
  apply multiplicity_at ((gaps p).take 18) ⟨(4*(p:ℤ)+15),1,4⟩ ((gaps p).drop 19) (gaps_fit p)
  change (4*(p:ℤ)+15)≤d ∧ d < (4*(p:ℤ)+15)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt19 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+16)≤d) (hi : d < (4*(p:ℤ)+17)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 19) ⟨(4*(p:ℤ)+16),1,1⟩ ((gaps p).drop 20) (gaps_fit p)
  change (4*(p:ℤ)+16)≤d ∧ d < (4*(p:ℤ)+16)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt20 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+17)≤d) (hi : d < (4*(p:ℤ)+18)) :
    multiplicity d (gaps p)=4 := by
  apply multiplicity_at ((gaps p).take 20) ⟨(4*(p:ℤ)+17),1,4⟩ ((gaps p).drop 21) (gaps_fit p)
  change (4*(p:ℤ)+17)≤d ∧ d < (4*(p:ℤ)+17)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt21 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+18)≤d) (hi : d < (4*(p:ℤ)+19)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 21) ⟨(4*(p:ℤ)+18),1,2⟩ ((gaps p).drop 22) (gaps_fit p)
  change (4*(p:ℤ)+18)≤d ∧ d < (4*(p:ℤ)+18)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt22 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+19)≤d) (hi : d < (4*(p:ℤ)+21)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 22) ⟨(4*(p:ℤ)+19),2,1⟩ ((gaps p).drop 23) (gaps_fit p)
  change (4*(p:ℤ)+19)≤d ∧ d < (4*(p:ℤ)+19)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt23 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+21)≤d) (hi : d < (4*(p:ℤ)+22)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 23) ⟨(4*(p:ℤ)+21),1,2⟩ ((gaps p).drop 24) (gaps_fit p)
  change (4*(p:ℤ)+21)≤d ∧ d < (4*(p:ℤ)+21)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt24 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+22)≤d) (hi : d < (8*(p:ℤ)+27)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 24) ⟨(4*(p:ℤ)+22),(4*p+5),1⟩ ((gaps p).drop 25) (gaps_fit p)
  change (4*(p:ℤ)+22)≤d ∧ d < (4*(p:ℤ)+22)+((4*p+5):ℕ)
  push_cast
  omega

private theorem gapsAt25 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+27)≤d) (hi : d < (8*(p:ℤ)+28)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 25) ⟨(8*(p:ℤ)+27),1,2⟩ ((gaps p).drop 26) (gaps_fit p)
  change (8*(p:ℤ)+27)≤d ∧ d < (8*(p:ℤ)+27)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt26 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+28)≤d) (hi : d < (8*(p:ℤ)+30)) :
    multiplicity d (gaps p)=1 := by
  apply multiplicity_at ((gaps p).take 26) ⟨(8*(p:ℤ)+28),2,1⟩ ((gaps p).drop 27) (gaps_fit p)
  change (8*(p:ℤ)+28)≤d ∧ d < (8*(p:ℤ)+28)+(2:ℕ)
  push_cast
  omega

private theorem gapsAt27 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+30)≤d) (hi : d < (8*(p:ℤ)+31)) :
    multiplicity d (gaps p)=2 := by
  apply multiplicity_at ((gaps p).take 27) ⟨(8*(p:ℤ)+30),1,2⟩ ((gaps p).drop 28) (gaps_fit p)
  change (8*(p:ℤ)+30)≤d ∧ d < (8*(p:ℤ)+30)+(1:ℕ)
  push_cast
  omega

private theorem gapsAt28 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+31)≤d) (hi : d < (8*(p:ℤ)+32)) :
    multiplicity d (gaps p)=4 := by
  apply multiplicity_at ((gaps p).take 28) ⟨(8*(p:ℤ)+31),1,4⟩ ((gaps p).drop 29) (gaps_fit p)
  change (8*(p:ℤ)+31)≤d ∧ d < (8*(p:ℤ)+31)+(1:ℕ)
  push_cast
  omega

private theorem targetAt0 (p : ℕ) (d : ℤ) (lo : 1≤d) (hi : d < 2) :
    multiplicity d (target p)=5 := by
  apply multiplicity_at ((target p).take 0) ⟨1,1,5⟩ ((target p).drop 1) (target_fit p)
  change 1≤d ∧ d < 1+(1:ℕ)
  push_cast
  omega

private theorem targetAt1 (p : ℕ) (d : ℤ) (lo : 2≤d) (hi : d < 3) :
    multiplicity d (target p)=3 := by
  apply multiplicity_at ((target p).take 1) ⟨2,1,3⟩ ((target p).drop 2) (target_fit p)
  change 2≤d ∧ d < 2+(1:ℕ)
  push_cast
  omega

private theorem targetAt2 (p : ℕ) (d : ℤ) (lo : 3≤d) (hi : d < 5) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 2) ⟨3,2,2⟩ ((target p).drop 3) (target_fit p)
  change 3≤d ∧ d < 3+(2:ℕ)
  push_cast
  omega

private theorem targetAt3 (p : ℕ) (d : ℤ) (lo : 5≤d) (hi : d < 6) :
    multiplicity d (target p)=3 := by
  apply multiplicity_at ((target p).take 3) ⟨5,1,3⟩ ((target p).drop 4) (target_fit p)
  change 5≤d ∧ d < 5+(1:ℕ)
  push_cast
  omega

private theorem targetAt4 (p : ℕ) (d : ℤ) (lo : 6≤d) (hi : d < (4*(p:ℤ)+11)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 4) ⟨6,(4*p+5),2⟩ ((target p).drop 5) (target_fit p)
  change 6≤d ∧ d < 6+((4*p+5):ℕ)
  push_cast
  omega

private theorem targetAt5 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+11)≤d) (hi : d < (4*(p:ℤ)+12)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 5) ⟨(4*(p:ℤ)+11),1,4⟩ ((target p).drop 6) (target_fit p)
  change (4*(p:ℤ)+11)≤d ∧ d < (4*(p:ℤ)+11)+(1:ℕ)
  push_cast
  omega

private theorem targetAt6 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+12)≤d) (hi : d < (4*(p:ℤ)+14)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 6) ⟨(4*(p:ℤ)+12),2,2⟩ ((target p).drop 7) (target_fit p)
  change (4*(p:ℤ)+12)≤d ∧ d < (4*(p:ℤ)+12)+(2:ℕ)
  push_cast
  omega

private theorem targetAt7 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+14)≤d) (hi : d < (4*(p:ℤ)+15)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 7) ⟨(4*(p:ℤ)+14),1,4⟩ ((target p).drop 8) (target_fit p)
  change (4*(p:ℤ)+14)≤d ∧ d < (4*(p:ℤ)+14)+(1:ℕ)
  push_cast
  omega

private theorem targetAt8 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+15)≤d) (hi : d < (4*(p:ℤ)+16)) :
    multiplicity d (target p)=8 := by
  apply multiplicity_at ((target p).take 8) ⟨(4*(p:ℤ)+15),1,8⟩ ((target p).drop 9) (target_fit p)
  change (4*(p:ℤ)+15)≤d ∧ d < (4*(p:ℤ)+15)+(1:ℕ)
  push_cast
  omega

private theorem targetAt9 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+16)≤d) (hi : d < (4*(p:ℤ)+17)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 9) ⟨(4*(p:ℤ)+16),1,2⟩ ((target p).drop 10) (target_fit p)
  change (4*(p:ℤ)+16)≤d ∧ d < (4*(p:ℤ)+16)+(1:ℕ)
  push_cast
  omega

private theorem targetAt10 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+17)≤d) (hi : d < (4*(p:ℤ)+18)) :
    multiplicity d (target p)=8 := by
  apply multiplicity_at ((target p).take 10) ⟨(4*(p:ℤ)+17),1,8⟩ ((target p).drop 11) (target_fit p)
  change (4*(p:ℤ)+17)≤d ∧ d < (4*(p:ℤ)+17)+(1:ℕ)
  push_cast
  omega

private theorem targetAt11 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+18)≤d) (hi : d < (4*(p:ℤ)+19)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 11) ⟨(4*(p:ℤ)+18),1,4⟩ ((target p).drop 12) (target_fit p)
  change (4*(p:ℤ)+18)≤d ∧ d < (4*(p:ℤ)+18)+(1:ℕ)
  push_cast
  omega

private theorem targetAt12 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+19)≤d) (hi : d < (4*(p:ℤ)+21)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 12) ⟨(4*(p:ℤ)+19),2,2⟩ ((target p).drop 13) (target_fit p)
  change (4*(p:ℤ)+19)≤d ∧ d < (4*(p:ℤ)+19)+(2:ℕ)
  push_cast
  omega

private theorem targetAt13 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+21)≤d) (hi : d < (4*(p:ℤ)+22)) :
    multiplicity d (target p)=4 := by
  apply multiplicity_at ((target p).take 13) ⟨(4*(p:ℤ)+21),1,4⟩ ((target p).drop 14) (target_fit p)
  change (4*(p:ℤ)+21)≤d ∧ d < (4*(p:ℤ)+21)+(1:ℕ)
  push_cast
  omega

private theorem targetAt14 (p : ℕ) (d : ℤ) (lo : (4*(p:ℤ)+22)≤d) (hi : d < (8*(p:ℤ)+27)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 14) ⟨(4*(p:ℤ)+22),(4*p+5),2⟩ ((target p).drop 15) (target_fit p)
  change (4*(p:ℤ)+22)≤d ∧ d < (4*(p:ℤ)+22)+((4*p+5):ℕ)
  push_cast
  omega

private theorem targetAt15 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+27)≤d) (hi : d < (8*(p:ℤ)+28)) :
    multiplicity d (target p)=3 := by
  apply multiplicity_at ((target p).take 15) ⟨(8*(p:ℤ)+27),1,3⟩ ((target p).drop 16) (target_fit p)
  change (8*(p:ℤ)+27)≤d ∧ d < (8*(p:ℤ)+27)+(1:ℕ)
  push_cast
  omega

private theorem targetAt16 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+28)≤d) (hi : d < (8*(p:ℤ)+30)) :
    multiplicity d (target p)=2 := by
  apply multiplicity_at ((target p).take 16) ⟨(8*(p:ℤ)+28),2,2⟩ ((target p).drop 17) (target_fit p)
  change (8*(p:ℤ)+28)≤d ∧ d < (8*(p:ℤ)+28)+(2:ℕ)
  push_cast
  omega

private theorem targetAt17 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+30)≤d) (hi : d < (8*(p:ℤ)+31)) :
    multiplicity d (target p)=3 := by
  apply multiplicity_at ((target p).take 17) ⟨(8*(p:ℤ)+30),1,3⟩ ((target p).drop 18) (target_fit p)
  change (8*(p:ℤ)+30)≤d ∧ d < (8*(p:ℤ)+30)+(1:ℕ)
  push_cast
  omega

private theorem targetAt18 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+31)≤d) (hi : d < (8*(p:ℤ)+32)) :
    multiplicity d (target p)=5 := by
  apply multiplicity_at ((target p).take 18) ⟨(8*(p:ℤ)+31),1,5⟩ ((target p).drop 19) (target_fit p)
  change (8*(p:ℤ)+31)≤d ∧ d < (8*(p:ℤ)+31)+(1:ℕ)
  push_cast
  omega

private theorem targetAt19 (p : ℕ) (d : ℤ) (lo : (8*(p:ℤ)+32)≤d) (hi : d < (8*(p:ℤ)+33)) :
    multiplicity d (target p)=1 := by
  apply multiplicity_at ((target p).take 19) ⟨(8*(p:ℤ)+32),1,1⟩ ((target p).drop 20) (target_fit p)
  change (8*(p:ℤ)+32)≤d ∧ d < (8*(p:ℤ)+32)+(1:ℕ)
  push_cast
  omega


private theorem source0 (p i : ℕ) (lo : 0 ≤ i) (hi : i < 4) :
    value (source p) i=1+(((i-0)/4:ℕ):ℤ) := by
  have off : total ((source p).take 0)=0 := by norm_num [source,total,span,List.take]
  have parts : ((source p).take 0)++⟨1,1,4⟩::((source p).drop 1)=source p := by rfl
  have h := value_at ((source p).take 0) ⟨1,1,4⟩ ((source p).drop 1) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source1 (p i : ℕ) (lo : 4 ≤ i) (hi : i < (4*p+14)) :
    value (source p) i=2+(((i-4)/2:ℕ):ℤ) := by
  have off : total ((source p).take 1)=4 := by norm_num [source,total,span,List.take]
  have parts : ((source p).take 1)++⟨2,(2*p+5),2⟩::((source p).drop 2)=source p := by rfl
  have h := value_at ((source p).take 1) ⟨2,(2*p+5),2⟩ ((source p).drop 2) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source2 (p i : ℕ) (lo : (4*p+14) ≤ i) (hi : i < (4*p+18)) :
    value (source p) i=(2*(p:ℤ)+7)+(((i-(4*p+14))/4:ℕ):ℤ) := by
  have off : total ((source p).take 2)=(4*p+14) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 2)++⟨(2*(p:ℤ)+7),1,4⟩::((source p).drop 3)=source p := by rfl
  have h := value_at ((source p).take 2) ⟨(2*(p:ℤ)+7),1,4⟩ ((source p).drop 3) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source3 (p i : ℕ) (lo : (4*p+18) ≤ i) (hi : i < (4*p+26)) :
    value (source p) i=(2*(p:ℤ)+8)+(((i-(4*p+18))/8:ℕ):ℤ) := by
  have off : total ((source p).take 3)=(4*p+18) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 3)++⟨(2*(p:ℤ)+8),1,8⟩::((source p).drop 4)=source p := by rfl
  have h := value_at ((source p).take 3) ⟨(2*(p:ℤ)+8),1,8⟩ ((source p).drop 4) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source4 (p i : ℕ) (lo : (4*p+26) ≤ i) (hi : i < (4*p+30)) :
    value (source p) i=(2*(p:ℤ)+9)+(((i-(4*p+26))/4:ℕ):ℤ) := by
  have off : total ((source p).take 4)=(4*p+26) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 4)++⟨(2*(p:ℤ)+9),1,4⟩::((source p).drop 5)=source p := by rfl
  have h := value_at ((source p).take 4) ⟨(2*(p:ℤ)+9),1,4⟩ ((source p).drop 5) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source5 (p i : ℕ) (lo : (4*p+30) ≤ i) (hi : i < (12*p+56)) :
    value (source p) i=(2*(p:ℤ)+10)+(((i-(4*p+30))/2:ℕ):ℤ) := by
  have off : total ((source p).take 5)=(4*p+30) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 5)++⟨(2*(p:ℤ)+10),(4*p+13),2⟩::((source p).drop 6)=source p := by rfl
  have h := value_at ((source p).take 5) ⟨(2*(p:ℤ)+10),(4*p+13),2⟩ ((source p).drop 6) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source6 (p i : ℕ) (lo : (12*p+56) ≤ i) (hi : i < (12*p+60)) :
    value (source p) i=(6*(p:ℤ)+23)+(((i-(12*p+56))/4:ℕ):ℤ) := by
  have off : total ((source p).take 6)=(12*p+56) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 6)++⟨(6*(p:ℤ)+23),1,4⟩::((source p).drop 7)=source p := by rfl
  have h := value_at ((source p).take 6) ⟨(6*(p:ℤ)+23),1,4⟩ ((source p).drop 7) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source7 (p i : ℕ) (lo : (12*p+60) ≤ i) (hi : i < (12*p+68)) :
    value (source p) i=(6*(p:ℤ)+24)+(((i-(12*p+60))/8:ℕ):ℤ) := by
  have off : total ((source p).take 7)=(12*p+60) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 7)++⟨(6*(p:ℤ)+24),1,8⟩::((source p).drop 8)=source p := by rfl
  have h := value_at ((source p).take 7) ⟨(6*(p:ℤ)+24),1,8⟩ ((source p).drop 8) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source8 (p i : ℕ) (lo : (12*p+68) ≤ i) (hi : i < (12*p+72)) :
    value (source p) i=(6*(p:ℤ)+25)+(((i-(12*p+68))/4:ℕ):ℤ) := by
  have off : total ((source p).take 8)=(12*p+68) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 8)++⟨(6*(p:ℤ)+25),1,4⟩::((source p).drop 9)=source p := by rfl
  have h := value_at ((source p).take 8) ⟨(6*(p:ℤ)+25),1,4⟩ ((source p).drop 9) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source9 (p i : ℕ) (lo : (12*p+72) ≤ i) (hi : i < (16*p+82)) :
    value (source p) i=(6*(p:ℤ)+26)+(((i-(12*p+72))/2:ℕ):ℤ) := by
  have off : total ((source p).take 9)=(12*p+72) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 9)++⟨(6*(p:ℤ)+26),(2*p+5),2⟩::((source p).drop 10)=source p := by rfl
  have h := value_at ((source p).take 9) ⟨(6*(p:ℤ)+26),(2*p+5),2⟩ ((source p).drop 10) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source10 (p i : ℕ) (lo : (16*p+82) ≤ i) (hi : i < (16*p+86)) :
    value (source p) i=(8*(p:ℤ)+31)+(((i-(16*p+82))/4:ℕ):ℤ) := by
  have off : total ((source p).take 10)=(16*p+82) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 10)++⟨(8*(p:ℤ)+31),1,4⟩::((source p).drop 11)=source p := by rfl
  have h := value_at ((source p).take 10) ⟨(8*(p:ℤ)+31),1,4⟩ ((source p).drop 11) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem source11 (p i : ℕ) (lo : (16*p+86) ≤ i) (hi : i < (16*p+93)) :
    value (source p) i=(8*(p:ℤ)+32)+(((i-(16*p+86))/7:ℕ):ℤ) := by
  have off : total ((source p).take 11)=(16*p+86) := by norm_num [source,total,span,List.take]; omega
  have parts : ((source p).take 11)++⟨(8*(p:ℤ)+32),1,7⟩::((source p).drop 12)=source p := by rfl
  have h := value_at ((source p).take 11) ⟨(8*(p:ℤ)+32),1,7⟩ ((source p).drop 12) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps0 (p i : ℕ) (lo : 0 ≤ i) (hi : i < 4) :
    value (gaps p) i=(-8*(p:ℤ)-31)+(((i-0)/4:ℕ):ℤ) := by
  have off : total ((gaps p).take 0)=0 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 0)++⟨(-8*(p:ℤ)-31),1,4⟩::((gaps p).drop 1)=gaps p := by rfl
  have h := value_at ((gaps p).take 0) ⟨(-8*(p:ℤ)-31),1,4⟩ ((gaps p).drop 1) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps1 (p i : ℕ) (lo : 4 ≤ i) (hi : i < 6) :
    value (gaps p) i=(-8*(p:ℤ)-30)+(((i-4)/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 1)=4 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 1)++⟨(-8*(p:ℤ)-30),1,2⟩::((gaps p).drop 2)=gaps p := by rfl
  have h := value_at ((gaps p).take 1) ⟨(-8*(p:ℤ)-30),1,2⟩ ((gaps p).drop 2) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps2 (p i : ℕ) (lo : 6 ≤ i) (hi : i < 8) :
    value (gaps p) i=(-8*(p:ℤ)-29)+(((i-6)/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 2)=6 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 2)++⟨(-8*(p:ℤ)-29),2,1⟩::((gaps p).drop 3)=gaps p := by rfl
  have h := value_at ((gaps p).take 2) ⟨(-8*(p:ℤ)-29),2,1⟩ ((gaps p).drop 3) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps3 (p i : ℕ) (lo : 8 ≤ i) (hi : i < 10) :
    value (gaps p) i=(-8*(p:ℤ)-27)+(((i-8)/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 3)=8 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 3)++⟨(-8*(p:ℤ)-27),1,2⟩::((gaps p).drop 4)=gaps p := by rfl
  have h := value_at ((gaps p).take 3) ⟨(-8*(p:ℤ)-27),1,2⟩ ((gaps p).drop 4) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps4 (p i : ℕ) (lo : 10 ≤ i) (hi : i < (4*p+15)) :
    value (gaps p) i=(-8*(p:ℤ)-26)+(((i-10)/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 4)=10 := by norm_num [gaps,total,span,List.take]
  have parts : ((gaps p).take 4)++⟨(-8*(p:ℤ)-26),(4*p+5),1⟩::((gaps p).drop 5)=gaps p := by rfl
  have h := value_at ((gaps p).take 4) ⟨(-8*(p:ℤ)-26),(4*p+5),1⟩ ((gaps p).drop 5) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps5 (p i : ℕ) (lo : (4*p+15) ≤ i) (hi : i < (4*p+17)) :
    value (gaps p) i=(-4*(p:ℤ)-21)+(((i-(4*p+15))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 5)=(4*p+15) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 5)++⟨(-4*(p:ℤ)-21),1,2⟩::((gaps p).drop 6)=gaps p := by rfl
  have h := value_at ((gaps p).take 5) ⟨(-4*(p:ℤ)-21),1,2⟩ ((gaps p).drop 6) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps6 (p i : ℕ) (lo : (4*p+17) ≤ i) (hi : i < (4*p+19)) :
    value (gaps p) i=(-4*(p:ℤ)-20)+(((i-(4*p+17))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 6)=(4*p+17) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 6)++⟨(-4*(p:ℤ)-20),2,1⟩::((gaps p).drop 7)=gaps p := by rfl
  have h := value_at ((gaps p).take 6) ⟨(-4*(p:ℤ)-20),2,1⟩ ((gaps p).drop 7) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps7 (p i : ℕ) (lo : (4*p+19) ≤ i) (hi : i < (4*p+21)) :
    value (gaps p) i=(-4*(p:ℤ)-18)+(((i-(4*p+19))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 7)=(4*p+19) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 7)++⟨(-4*(p:ℤ)-18),1,2⟩::((gaps p).drop 8)=gaps p := by rfl
  have h := value_at ((gaps p).take 7) ⟨(-4*(p:ℤ)-18),1,2⟩ ((gaps p).drop 8) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps8 (p i : ℕ) (lo : (4*p+21) ≤ i) (hi : i < (4*p+25)) :
    value (gaps p) i=(-4*(p:ℤ)-17)+(((i-(4*p+21))/4:ℕ):ℤ) := by
  have off : total ((gaps p).take 8)=(4*p+21) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 8)++⟨(-4*(p:ℤ)-17),1,4⟩::((gaps p).drop 9)=gaps p := by rfl
  have h := value_at ((gaps p).take 8) ⟨(-4*(p:ℤ)-17),1,4⟩ ((gaps p).drop 9) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps9 (p i : ℕ) (lo : (4*p+25) ≤ i) (hi : i < (4*p+26)) :
    value (gaps p) i=(-4*(p:ℤ)-16)+(((i-(4*p+25))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 9)=(4*p+25) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 9)++⟨(-4*(p:ℤ)-16),1,1⟩::((gaps p).drop 10)=gaps p := by rfl
  have h := value_at ((gaps p).take 9) ⟨(-4*(p:ℤ)-16),1,1⟩ ((gaps p).drop 10) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps10 (p i : ℕ) (lo : (4*p+26) ≤ i) (hi : i < (4*p+30)) :
    value (gaps p) i=(-4*(p:ℤ)-15)+(((i-(4*p+26))/4:ℕ):ℤ) := by
  have off : total ((gaps p).take 10)=(4*p+26) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 10)++⟨(-4*(p:ℤ)-15),1,4⟩::((gaps p).drop 11)=gaps p := by rfl
  have h := value_at ((gaps p).take 10) ⟨(-4*(p:ℤ)-15),1,4⟩ ((gaps p).drop 11) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps11 (p i : ℕ) (lo : (4*p+30) ≤ i) (hi : i < (4*p+32)) :
    value (gaps p) i=(-4*(p:ℤ)-14)+(((i-(4*p+30))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 11)=(4*p+30) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 11)++⟨(-4*(p:ℤ)-14),1,2⟩::((gaps p).drop 12)=gaps p := by rfl
  have h := value_at ((gaps p).take 11) ⟨(-4*(p:ℤ)-14),1,2⟩ ((gaps p).drop 12) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps12 (p i : ℕ) (lo : (4*p+32) ≤ i) (hi : i < (4*p+34)) :
    value (gaps p) i=(-4*(p:ℤ)-13)+(((i-(4*p+32))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 12)=(4*p+32) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 12)++⟨(-4*(p:ℤ)-13),2,1⟩::((gaps p).drop 13)=gaps p := by rfl
  have h := value_at ((gaps p).take 12) ⟨(-4*(p:ℤ)-13),2,1⟩ ((gaps p).drop 13) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps13 (p i : ℕ) (lo : (4*p+34) ≤ i) (hi : i < (4*p+36)) :
    value (gaps p) i=(-4*(p:ℤ)-11)+(((i-(4*p+34))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 13)=(4*p+34) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 13)++⟨(-4*(p:ℤ)-11),1,2⟩::((gaps p).drop 14)=gaps p := by rfl
  have h := value_at ((gaps p).take 13) ⟨(-4*(p:ℤ)-11),1,2⟩ ((gaps p).drop 14) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps14 (p i : ℕ) (lo : (4*p+36) ≤ i) (hi : i < (12*p+57)) :
    value (gaps p) i=(-4*(p:ℤ)-10)+(((i-(4*p+36))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 14)=(4*p+36) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 14)++⟨(-4*(p:ℤ)-10),(8*p+21),1⟩::((gaps p).drop 15)=gaps p := by rfl
  have h := value_at ((gaps p).take 14) ⟨(-4*(p:ℤ)-10),(8*p+21),1⟩ ((gaps p).drop 15) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps15 (p i : ℕ) (lo : (12*p+57) ≤ i) (hi : i < (12*p+59)) :
    value (gaps p) i=(4*(p:ℤ)+11)+(((i-(12*p+57))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 15)=(12*p+57) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 15)++⟨(4*(p:ℤ)+11),1,2⟩::((gaps p).drop 16)=gaps p := by rfl
  have h := value_at ((gaps p).take 15) ⟨(4*(p:ℤ)+11),1,2⟩ ((gaps p).drop 16) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps16 (p i : ℕ) (lo : (12*p+59) ≤ i) (hi : i < (12*p+61)) :
    value (gaps p) i=(4*(p:ℤ)+12)+(((i-(12*p+59))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 16)=(12*p+59) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 16)++⟨(4*(p:ℤ)+12),2,1⟩::((gaps p).drop 17)=gaps p := by rfl
  have h := value_at ((gaps p).take 16) ⟨(4*(p:ℤ)+12),2,1⟩ ((gaps p).drop 17) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps17 (p i : ℕ) (lo : (12*p+61) ≤ i) (hi : i < (12*p+63)) :
    value (gaps p) i=(4*(p:ℤ)+14)+(((i-(12*p+61))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 17)=(12*p+61) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 17)++⟨(4*(p:ℤ)+14),1,2⟩::((gaps p).drop 18)=gaps p := by rfl
  have h := value_at ((gaps p).take 17) ⟨(4*(p:ℤ)+14),1,2⟩ ((gaps p).drop 18) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps18 (p i : ℕ) (lo : (12*p+63) ≤ i) (hi : i < (12*p+67)) :
    value (gaps p) i=(4*(p:ℤ)+15)+(((i-(12*p+63))/4:ℕ):ℤ) := by
  have off : total ((gaps p).take 18)=(12*p+63) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 18)++⟨(4*(p:ℤ)+15),1,4⟩::((gaps p).drop 19)=gaps p := by rfl
  have h := value_at ((gaps p).take 18) ⟨(4*(p:ℤ)+15),1,4⟩ ((gaps p).drop 19) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps19 (p i : ℕ) (lo : (12*p+67) ≤ i) (hi : i < (12*p+68)) :
    value (gaps p) i=(4*(p:ℤ)+16)+(((i-(12*p+67))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 19)=(12*p+67) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 19)++⟨(4*(p:ℤ)+16),1,1⟩::((gaps p).drop 20)=gaps p := by rfl
  have h := value_at ((gaps p).take 19) ⟨(4*(p:ℤ)+16),1,1⟩ ((gaps p).drop 20) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps20 (p i : ℕ) (lo : (12*p+68) ≤ i) (hi : i < (12*p+72)) :
    value (gaps p) i=(4*(p:ℤ)+17)+(((i-(12*p+68))/4:ℕ):ℤ) := by
  have off : total ((gaps p).take 20)=(12*p+68) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 20)++⟨(4*(p:ℤ)+17),1,4⟩::((gaps p).drop 21)=gaps p := by rfl
  have h := value_at ((gaps p).take 20) ⟨(4*(p:ℤ)+17),1,4⟩ ((gaps p).drop 21) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps21 (p i : ℕ) (lo : (12*p+72) ≤ i) (hi : i < (12*p+74)) :
    value (gaps p) i=(4*(p:ℤ)+18)+(((i-(12*p+72))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 21)=(12*p+72) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 21)++⟨(4*(p:ℤ)+18),1,2⟩::((gaps p).drop 22)=gaps p := by rfl
  have h := value_at ((gaps p).take 21) ⟨(4*(p:ℤ)+18),1,2⟩ ((gaps p).drop 22) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps22 (p i : ℕ) (lo : (12*p+74) ≤ i) (hi : i < (12*p+76)) :
    value (gaps p) i=(4*(p:ℤ)+19)+(((i-(12*p+74))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 22)=(12*p+74) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 22)++⟨(4*(p:ℤ)+19),2,1⟩::((gaps p).drop 23)=gaps p := by rfl
  have h := value_at ((gaps p).take 22) ⟨(4*(p:ℤ)+19),2,1⟩ ((gaps p).drop 23) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps23 (p i : ℕ) (lo : (12*p+76) ≤ i) (hi : i < (12*p+78)) :
    value (gaps p) i=(4*(p:ℤ)+21)+(((i-(12*p+76))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 23)=(12*p+76) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 23)++⟨(4*(p:ℤ)+21),1,2⟩::((gaps p).drop 24)=gaps p := by rfl
  have h := value_at ((gaps p).take 23) ⟨(4*(p:ℤ)+21),1,2⟩ ((gaps p).drop 24) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps24 (p i : ℕ) (lo : (12*p+78) ≤ i) (hi : i < (16*p+83)) :
    value (gaps p) i=(4*(p:ℤ)+22)+(((i-(12*p+78))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 24)=(12*p+78) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 24)++⟨(4*(p:ℤ)+22),(4*p+5),1⟩::((gaps p).drop 25)=gaps p := by rfl
  have h := value_at ((gaps p).take 24) ⟨(4*(p:ℤ)+22),(4*p+5),1⟩ ((gaps p).drop 25) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps25 (p i : ℕ) (lo : (16*p+83) ≤ i) (hi : i < (16*p+85)) :
    value (gaps p) i=(8*(p:ℤ)+27)+(((i-(16*p+83))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 25)=(16*p+83) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 25)++⟨(8*(p:ℤ)+27),1,2⟩::((gaps p).drop 26)=gaps p := by rfl
  have h := value_at ((gaps p).take 25) ⟨(8*(p:ℤ)+27),1,2⟩ ((gaps p).drop 26) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps26 (p i : ℕ) (lo : (16*p+85) ≤ i) (hi : i < (16*p+87)) :
    value (gaps p) i=(8*(p:ℤ)+28)+(((i-(16*p+85))/1:ℕ):ℤ) := by
  have off : total ((gaps p).take 26)=(16*p+85) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 26)++⟨(8*(p:ℤ)+28),2,1⟩::((gaps p).drop 27)=gaps p := by rfl
  have h := value_at ((gaps p).take 26) ⟨(8*(p:ℤ)+28),2,1⟩ ((gaps p).drop 27) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps27 (p i : ℕ) (lo : (16*p+87) ≤ i) (hi : i < (16*p+89)) :
    value (gaps p) i=(8*(p:ℤ)+30)+(((i-(16*p+87))/2:ℕ):ℤ) := by
  have off : total ((gaps p).take 27)=(16*p+87) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 27)++⟨(8*(p:ℤ)+30),1,2⟩::((gaps p).drop 28)=gaps p := by rfl
  have h := value_at ((gaps p).take 27) ⟨(8*(p:ℤ)+30),1,2⟩ ((gaps p).drop 28) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

private theorem gaps28 (p i : ℕ) (lo : (16*p+89) ≤ i) (hi : i < (16*p+93)) :
    value (gaps p) i=(8*(p:ℤ)+31)+(((i-(16*p+89))/4:ℕ):ℤ) := by
  have off : total ((gaps p).take 28)=(16*p+89) := by norm_num [gaps,total,span,List.take]; omega
  have parts : ((gaps p).take 28)++⟨(8*(p:ℤ)+31),1,4⟩::((gaps p).drop 29)=gaps p := by rfl
  have h := value_at ((gaps p).take 28) ⟨(8*(p:ℤ)+31),1,4⟩ ((gaps p).drop 29) i (off.symm ▸ lo)
    (by rw [off]; dsimp only [span]; omega)
  simpa only [parts,off] using h

theorem rank_identity (p i : ℕ) (hi : i<total (source p)) :
    value (source p) (total (source p)-1-i)-value (source p) i = -value (gaps p) i := by
  have size : total (source p)=16*p+93 := by simp [source,total,span]; omega
  rw [size] at hi ⊢
  by_cases cut0 : i < 4
  · rw [source11 p (16*p+93-1-i) (by omega) (by omega),source0 p i (by omega) (by omega),gaps0 p i (by omega) (by omega)]; omega
  by_cases cut1 : i < 6
  · rw [source11 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps1 p i (by omega) (by omega)]; omega
  by_cases cut2 : i < 7
  · rw [source11 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps2 p i (by omega) (by omega)]; omega
  by_cases cut3 : i < 8
  · rw [source10 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps2 p i (by omega) (by omega)]; omega
  by_cases cut4 : i < 10
  · rw [source10 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps3 p i (by omega) (by omega)]; omega
  by_cases cut5 : i < 11
  · rw [source10 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps4 p i (by omega) (by omega)]; omega
  by_cases cut6 : i < (4*p+14)
  · rw [source9 p (16*p+93-1-i) (by omega) (by omega),source1 p i (by omega) (by omega),gaps4 p i (by omega) (by omega)]; omega
  by_cases cut7 : i < (4*p+15)
  · rw [source9 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps4 p i (by omega) (by omega)]; omega
  by_cases cut8 : i < (4*p+17)
  · rw [source9 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps5 p i (by omega) (by omega)]; omega
  by_cases cut9 : i < (4*p+18)
  · rw [source9 p (16*p+93-1-i) (by omega) (by omega),source2 p i (by omega) (by omega),gaps6 p i (by omega) (by omega)]; omega
  by_cases cut10 : i < (4*p+19)
  · rw [source9 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps6 p i (by omega) (by omega)]; omega
  by_cases cut11 : i < (4*p+21)
  · rw [source9 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps7 p i (by omega) (by omega)]; omega
  by_cases cut12 : i < (4*p+25)
  · rw [source8 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps8 p i (by omega) (by omega)]; omega
  by_cases cut13 : i < (4*p+26)
  · rw [source7 p (16*p+93-1-i) (by omega) (by omega),source3 p i (by omega) (by omega),gaps9 p i (by omega) (by omega)]; omega
  by_cases cut14 : i < (4*p+30)
  · rw [source7 p (16*p+93-1-i) (by omega) (by omega),source4 p i (by omega) (by omega),gaps10 p i (by omega) (by omega)]; omega
  by_cases cut15 : i < (4*p+32)
  · rw [source7 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps11 p i (by omega) (by omega)]; omega
  by_cases cut16 : i < (4*p+33)
  · rw [source7 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps12 p i (by omega) (by omega)]; omega
  by_cases cut17 : i < (4*p+34)
  · rw [source6 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps12 p i (by omega) (by omega)]; omega
  by_cases cut18 : i < (4*p+36)
  · rw [source6 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps13 p i (by omega) (by omega)]; omega
  by_cases cut19 : i < (4*p+37)
  · rw [source6 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps14 p i (by omega) (by omega)]; omega
  by_cases cut20 : i < (12*p+56)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source5 p i (by omega) (by omega),gaps14 p i (by omega) (by omega)]; omega
  by_cases cut21 : i < (12*p+57)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source6 p i (by omega) (by omega),gaps14 p i (by omega) (by omega)]; omega
  by_cases cut22 : i < (12*p+59)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source6 p i (by omega) (by omega),gaps15 p i (by omega) (by omega)]; omega
  by_cases cut23 : i < (12*p+60)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source6 p i (by omega) (by omega),gaps16 p i (by omega) (by omega)]; omega
  by_cases cut24 : i < (12*p+61)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source7 p i (by omega) (by omega),gaps16 p i (by omega) (by omega)]; omega
  by_cases cut25 : i < (12*p+63)
  · rw [source5 p (16*p+93-1-i) (by omega) (by omega),source7 p i (by omega) (by omega),gaps17 p i (by omega) (by omega)]; omega
  by_cases cut26 : i < (12*p+67)
  · rw [source4 p (16*p+93-1-i) (by omega) (by omega),source7 p i (by omega) (by omega),gaps18 p i (by omega) (by omega)]; omega
  by_cases cut27 : i < (12*p+68)
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source7 p i (by omega) (by omega),gaps19 p i (by omega) (by omega)]; omega
  by_cases cut28 : i < (12*p+72)
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source8 p i (by omega) (by omega),gaps20 p i (by omega) (by omega)]; omega
  by_cases cut29 : i < (12*p+74)
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source9 p i (by omega) (by omega),gaps21 p i (by omega) (by omega)]; omega
  by_cases cut30 : i < (12*p+75)
  · rw [source3 p (16*p+93-1-i) (by omega) (by omega),source9 p i (by omega) (by omega),gaps22 p i (by omega) (by omega)]; omega
  by_cases cut31 : i < (12*p+76)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source9 p i (by omega) (by omega),gaps22 p i (by omega) (by omega)]; omega
  by_cases cut32 : i < (12*p+78)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source9 p i (by omega) (by omega),gaps23 p i (by omega) (by omega)]; omega
  by_cases cut33 : i < (12*p+79)
  · rw [source2 p (16*p+93-1-i) (by omega) (by omega),source9 p i (by omega) (by omega),gaps24 p i (by omega) (by omega)]; omega
  by_cases cut34 : i < (16*p+82)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source9 p i (by omega) (by omega),gaps24 p i (by omega) (by omega)]; omega
  by_cases cut35 : i < (16*p+83)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source10 p i (by omega) (by omega),gaps24 p i (by omega) (by omega)]; omega
  by_cases cut36 : i < (16*p+85)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source10 p i (by omega) (by omega),gaps25 p i (by omega) (by omega)]; omega
  by_cases cut37 : i < (16*p+86)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source10 p i (by omega) (by omega),gaps26 p i (by omega) (by omega)]; omega
  by_cases cut38 : i < (16*p+87)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source11 p i (by omega) (by omega),gaps26 p i (by omega) (by omega)]; omega
  by_cases cut39 : i < (16*p+89)
  · rw [source1 p (16*p+93-1-i) (by omega) (by omega),source11 p i (by omega) (by omega),gaps27 p i (by omega) (by omega)]; omega
  rw [source0 p (16*p+93-1-i) (by omega) (by omega),source11 p i (by omega) (by omega),gaps28 p i (by omega) (by omega)]; omega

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
  · rw [gapsAt14 p (-1) (by omega) (by omega)]
    decide
  intro j lo hi
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hi ⊢
  by_cases c0 : j < 2
  · rw [targetAt0 p (j) (by omega) (by omega), if_neg (by omega), gapsAt14 p (-j) (by omega) (by omega), gapsAt28 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c1 : j < 3
  · rw [targetAt1 p (j) (by omega) (by omega), if_neg (by omega), gapsAt14 p (-j) (by omega) (by omega), gapsAt27 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c2 : j < 5
  · rw [targetAt2 p (j) (by omega) (by omega), if_neg (by omega), gapsAt14 p (-j) (by omega) (by omega), gapsAt26 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c3 : j < 6
  · rw [targetAt3 p (j) (by omega) (by omega), if_neg (by omega), gapsAt14 p (-j) (by omega) (by omega), gapsAt25 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c4 : j < (4*(p:ℤ)+11)
  · rw [targetAt4 p (j) (by omega) (by omega), if_neg (by omega), gapsAt14 p (-j) (by omega) (by omega), gapsAt24 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c5 : j < (4*(p:ℤ)+12)
  · rw [targetAt5 p (j) (by omega) (by omega), if_neg (by omega), gapsAt13 p (-j) (by omega) (by omega), gapsAt23 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c6 : j < (4*(p:ℤ)+14)
  · rw [targetAt6 p (j) (by omega) (by omega), if_neg (by omega), gapsAt12 p (-j) (by omega) (by omega), gapsAt22 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c7 : j < (4*(p:ℤ)+15)
  · rw [targetAt7 p (j) (by omega) (by omega), if_neg (by omega), gapsAt11 p (-j) (by omega) (by omega), gapsAt21 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c8 : j < (4*(p:ℤ)+16)
  · rw [targetAt8 p (j) (by omega) (by omega), if_neg (by omega), gapsAt10 p (-j) (by omega) (by omega), gapsAt20 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c9 : j < (4*(p:ℤ)+17)
  · rw [targetAt9 p (j) (by omega) (by omega), if_neg (by omega), gapsAt9 p (-j) (by omega) (by omega), gapsAt19 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c10 : j < (4*(p:ℤ)+18)
  · rw [targetAt10 p (j) (by omega) (by omega), if_neg (by omega), gapsAt8 p (-j) (by omega) (by omega), gapsAt18 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c11 : j < (4*(p:ℤ)+19)
  · rw [targetAt11 p (j) (by omega) (by omega), if_neg (by omega), gapsAt7 p (-j) (by omega) (by omega), gapsAt17 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c12 : j < (4*(p:ℤ)+21)
  · rw [targetAt12 p (j) (by omega) (by omega), if_neg (by omega), gapsAt6 p (-j) (by omega) (by omega), gapsAt16 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c13 : j < (4*(p:ℤ)+22)
  · rw [targetAt13 p (j) (by omega) (by omega), if_neg (by omega), gapsAt5 p (-j) (by omega) (by omega), gapsAt15 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c14 : j < (8*(p:ℤ)+27)
  · rw [targetAt14 p (j) (by omega) (by omega), if_neg (by omega), gapsAt4 p (-j) (by omega) (by omega), gapsAt14 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c15 : j < (8*(p:ℤ)+28)
  · rw [targetAt15 p (j) (by omega) (by omega), if_neg (by omega), gapsAt3 p (-j) (by omega) (by omega), gapsAt14 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c16 : j < (8*(p:ℤ)+30)
  · rw [targetAt16 p (j) (by omega) (by omega), if_neg (by omega), gapsAt2 p (-j) (by omega) (by omega), gapsAt14 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c17 : j < (8*(p:ℤ)+31)
  · rw [targetAt17 p (j) (by omega) (by omega), if_neg (by omega), gapsAt1 p (-j) (by omega) (by omega), gapsAt14 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  by_cases c18 : j < (8*(p:ℤ)+32)
  · rw [targetAt18 p (j) (by omega) (by omega), if_neg (by omega), gapsAt0 p (-j) (by omega) (by omega), gapsAt14 p (8*(p:ℤ)+32-j) (by omega) (by omega)]
  rw [targetAt19 p (j) (by omega) (by omega), if_pos (by omega), gapsAt14 p (0) (by omega) (by omega)]

end DyadicGapCase6
