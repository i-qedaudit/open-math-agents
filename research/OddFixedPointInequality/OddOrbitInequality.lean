import OddPartInequality
import DyadicFixedClassification

/-! The violating prefix/suffix pairs of the fixed points parametrized by orbit weights. -/
namespace OddOrbitInequality
open KaprekarDigits LiftCore LiftBags FixedTransport FixedSubgroup OddFixedFrame
open OddFixedDecompose OddFixedOrbits OddFixedClassification OddFixedConsequences
open DyadicFixedNatural DyadicFixedClassification TripleFixedView
open TwentyOneFixedInequality OddFixedPrefix OddPartInequality

theorem criteria {B s c n : ℕ} (be : 2 ∣ B) (bp : 0 < B) (hs : 0 < s) (hc : 0 < c)
    (data : countsAtLeast B s c n) (fix : step (B+1) n=n) :
    (inequality B (count B n) ↔ ∀ j : ℕ, 0 < j → j < B → c < count B n j) ∧
    ∀ i u : ℕ, tie B (count B n) i u ↔ 0 < i ∧ 2*i < B ∧ u=B-(i-1) ∧ count B n i=c := by
  obtain ⟨m,rfl⟩ := be
  let k := count (2*m) n
  have hm : 0 < m := by omega
  have ind := indexed hs hc data
  have edge : k (2*m)=k 0+c := by
    change count (2*m) n (2*m)=count (2*m) n 0+c
    rw [ind.2.1,ind.2.2]
  have ex : excess (2*m) n=c := by unfold excess; rw [ind.2.1,ind.2.2]; omega
  have lower (j : ℕ) (lo : 0 < j) (hi : j < m) : c ≤ k j :=
    data.2.2 (j:ℤ) (by omega) (by omega)
  constructor
  · have h := tall_all hm ind.1 fix (by rw [ex]; exact lower)
    simpa only [ex] using h
  · intro i u
    have h := single_tie hm hc edge (fun _ lo hi => symmetric hm ind.1 fix lo hi)
      (show c < k m by have mid := (rules hm ind.1 fix).central; change k m=2*excess (2*m) n at mid; omega)
      lower i u
    simpa only [show (2*i < 2*m ↔ i < m) by omega] using h

theorem digit {v t s c : ℕ} (ht : 0 < t) (odd : Odd t) (hs : 0 < s) (hc : 0 < c)
    {q : Bag} (ok : allowed (2^(v+1)) t q) {j : ℕ} (lo : 0 < j) (hi : j < 2^(v+1)*t) :
    count (2^(v+1)*t) (integer (2^(v+1)) t s c q) j=
      if (j:ℤ)∈multiples (2^(v+1)) t then c+q.count (j:ℤ) else 2*c := by
  let a := 2^(v+1)
  let B := a*t
  have ha : 0 < a := pow_pos (by decide) _
  have pr := interior_count ha ht c q.count (d:=(j:ℤ)) (by omega) (by exact_mod_cast hi)
  rw [weights_recover ha ok.1] at pr
  have histEq := (realize_parameter ht odd hs hc ok).1
  change hist B (integer a t s c q)=outer B s (profile a t c q) at histEq
  change (hist B (integer a t s c q)).count (j:ℤ)=_
  rw [histEq]
  simpa [outer,lo.ne',show (j:ℤ)≠(B:ℤ) by change j < B at hi; omega] using pr

private theorem evenB (v t : ℕ) : 2 ∣ 2^(v+1)*t :=
  ⟨2^v*t,by rw [pow_succ']; ring⟩

theorem tie_parameter {v t s c : ℕ} (ht : 0 < t) (odd : Odd t) (hs : 0 < s) (hc : 0 < c)
    {q : Bag} (ok : allowed (2^(v+1)) t q) (i u : ℕ) :
    let a := 2^(v+1)
    let B := a*t
    tie B (count B (integer a t s c q)) i u ↔
      0 < i ∧ 2*i < B ∧ u=B-(i-1) ∧ (i:ℤ)∈multiples a t ∧ (i:ℤ)∉q := by
  let a := 2^(v+1)
  let B := a*t
  have bp : 0 < B := Nat.mul_pos (pow_pos (by decide) _) ht
  obtain ⟨data,fix⟩ := (realize_parameter ht odd hs hc ok).2
  have eq := (criteria (evenB v t) bp hs hc data fix).2 i u
  dsimp only
  rw [eq]
  constructor
  · rintro ⟨ip,ib,ut,h⟩
    have di := digit ht odd hs hc ok (j:=i) ip (by omega)
    by_cases hit : (i:ℤ)∈multiples a t
    · rw [if_pos hit] at di
      exact ⟨ip,ib,ut,hit,Multiset.count_eq_zero.mp (by omega)⟩
    · rw [if_neg hit] at di
      omega
  · rintro ⟨ip,ib,ut,hit,empty⟩
    have di := digit ht odd hs hc ok (j:=i) ip (by omega)
    exact ⟨ip,ib,ut,by simpa only [if_pos hit,Multiset.count_eq_zero_of_notMem empty,add_zero] using di⟩

theorem inequality_iff {v t s c : ℕ} (ht : 0 < t) (odd : Odd t) (hs : 0 < s) (hc : 0 < c)
    {q : Bag} (ok : allowed (2^(v+1)) t q) :
    let a := 2^(v+1)
    inequality (a*t) (count (a*t) (integer a t s c q)) ↔ multiples a t ≤ q := by
  let a := 2^(v+1)
  let B := a*t
  have ha : 0 < a := pow_pos (by decide) _
  have bp : 0 < B := Nat.mul_pos ha ht
  obtain ⟨data,fix⟩ := (realize_parameter ht odd hs hc ok).2
  have crit := (criteria (evenB v t) bp hs hc data fix).1
  dsimp only
  rw [crit,Multiset.le_iff_subset (multiples_nodup ha)]
  constructor
  · intro strict d hd
    have bounds := (LiftFamily.lower_mem bp d).mp (Multiset.mem_of_le (multiples_le ha ht) hd)
    have ip : 0 < d.toNat := by omega
    have ib : d.toNat < B := by omega
    have h : c < count B (integer a t s c q) d.toNat := strict d.toNat ip ib
    have di := digit ht odd hs hc ok ip ib
    change count B (integer a t s c q) d.toNat=_ at di
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ d),if_pos hd] at di
    exact Multiset.count_pos.mp (by omega)
  · intro all j jp jb
    have di := digit ht odd hs hc ok (j:=j) jp jb
    by_cases hit : (j:ℤ)∈multiples a t
    · have pos := Multiset.count_pos.mpr (all hit)
      rw [if_pos hit] at di
      omega
    · rw [if_neg hit] at di
      omega

end OddOrbitInequality
