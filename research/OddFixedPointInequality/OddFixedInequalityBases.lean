import OddOrbitInequality

/-! In odd bases the cumulative inequality holds at every regular fixed point exactly for dyadic B. -/
namespace OddFixedInequalityBases
open KaprekarDigits LiftCore LiftBags LiftRegular OddFixedFrame OddFixedConsequences DyadicFixedNatural
open TripleFixedView DyadicFixedClassification OddFixedClassification OddFixedOrbits FixedSubgroup
open TwentyOneFixedInequality OddFixedPrefix

theorem dyadic (v : ℕ) {n : ℕ} (reg : regular (2^(v+1)) n) (fix : step (2^(v+1)+1) n=n) :
    inequality (2^(v+1)) (count (2^(v+1)) n) := by
  let B := 2^(v+1)
  let k := count B n
  let c := excess B n
  have pos : 0 < c := by
    have h : k 0 < k B := reg.2
    change 0 < k B-k 0
    omega
  have edge : k B=k 0+c := by
    have h : k 0 < k B := reg.2
    change k B=k 0+(k B-k 0)
    omega
  have form : B=2*2^v := pow_succ' _ _
  have refl (j : ℕ) (lo : 0 < j) (hi : j < B) : k (B-j)=k j := by
    change count B n (B-j)=count B n j
    change regular B n at reg
    change step (B+1) n=n at fix
    rw [form] at reg fix hi ⊢
    exact symmetric (pow_pos (by decide) _) reg fix lo hi
  apply strict_counts pos edge refl
  intro j lo hi
  have h : k j=2*c := dyadic_digit reg fix lo hi
  change c < k j
  omega

theorem odd_factor (v : ℕ) {t s c : ℕ} (odd : Odd t) (gt : 1 < t) (hs : 0 < s) (hc : 0 < c) :
    let a := 2^(v+1)
    let B := a*t
    let n := integer a t s c 0
    index B s c n ∧ step (B+1) n=n ∧ count B n a=c ∧ ¬ inequality B (count B n) := by
  let a := 2^(v+1)
  let m := 2^v*t
  let B := a*t
  let n := integer a t s c 0
  have hp : 0 < 2^v := pow_pos (by decide) _
  have ha : 0 < a := pow_pos (by decide) _
  have ht : 0 < t := by omega
  have mp : 0 < m := Nat.mul_pos hp ht
  have big : 2 < t := by obtain ⟨z,h⟩ := odd; omega
  have am : a < m := by dsimp [a,m]; rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left big hp
  have bm : B=2*m := by dsimp [B,a,m]; rw [pow_succ']; ring
  have ab : a < B := by omega
  have idx := realize_parameter (v:=v) ht odd hs hc (zero_allowed a t)
  change hist B n=outer B s (profile a t c 0) ∧ countsAtLeast B s c n ∧ step (B+1) n=n at idx
  have ind := indexed hs hc idx.2.1
  have hit : (a:ℤ)∈multiples a t := (multiples_mem ht _).mpr ⟨1,⟨le_rfl,by omega⟩,by simp⟩
  have ka : count B n a=c := by
    have h := OddOrbitInequality.digit ht odd hs hc (zero_allowed a t) (j:=a) ha ab
    change count B n a=(if (a:ℤ)∈multiples a t then c+(0:Bag).count (a:ℤ) else 2*c) at h
    simpa only [if_pos hit,Multiset.count_zero,add_zero] using h
  refine ⟨ind,idx.2.2,ka,?_⟩
  intro h
  have whole := (OddOrbitInequality.inequality_iff ht odd hs hc (zero_allowed a t)).mp h
  exact (Multiset.notMem_zero _) (Multiset.mem_of_le whole hit)

theorem primitive_counter (v : ℕ) {t : ℕ} (odd : Odd t) (gt : 1 < t) :
    let a := 2^(v+1)
    let B := a*t
    let n := integer a t 1 1 0
    primitiveProper (B+1) n ∧ regular B n ∧ step (B+1) n=n ∧ ¬inequality B (count B n) := by
  let a := 2^(v+1)
  let B := a*t
  let n := integer a t 1 1 0
  obtain ⟨idx,fix,_,fail⟩ := odd_factor v (s:=1) (c:=1) odd gt (by decide) (by decide)
  have unit : unitIndex B 1 n := ⟨idx.1,idx.2.1,idx.2.2⟩
  exact ⟨unit_primitive (Nat.mul_pos (pow_pos (by decide) _) (by omega)) unit,idx.1,fix,fail⟩

theorem criterion (v : ℕ) {t : ℕ} (odd : Odd t) :
    let B := 2^(v+1)*t
    (∀ n : ℕ, regular B n → step (B+1) n=n → inequality B (count B n)) ↔ t=1 := by
  dsimp only
  constructor
  · intro all
    by_contra! ne
    have gt : 1 < t := by obtain ⟨z,h⟩ := odd; omega
    have counter := odd_factor v (s:=1) (c:=1) odd gt (by decide) (by decide)
    exact counter.2.2.2 (all _ counter.1.1 counter.2.1)
  · rintro rfl
    simp only [Nat.mul_one]
    exact fun _ reg fix => dyadic v reg fix

theorem all_odd_bases {b : ℕ} (large : 3 ≤ b) (oddBase : Odd b) :
    (∀ n : ℕ, regular (b-1) n → step b n=n → inequality (b-1) (count (b-1) n)) ↔
    ∃ v : ℕ, b=2^(v+1)+1 := by
  constructor
  · intro all
    obtain ⟨v,t,_,odd,eq,_⟩ := every_odd large oddBase
    rw [eq,Nat.add_sub_cancel] at all
    have one := (criterion v odd).mp all
    exact ⟨v,by simpa [one] using eq⟩
  · rintro ⟨v,rfl⟩
    simp only [Nat.add_sub_cancel]
    exact fun _ reg fix => dyadic v reg fix

end OddFixedInequalityBases
