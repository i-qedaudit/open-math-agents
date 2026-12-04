import TwentySevenFixedRegion

/-! Unique integers and width enumeration in the base-27 region. -/
namespace TwentySevenFixedInteger
open KaprekarDigits LiftCore LiftBags OddFixedFrame OddFixedConsequences
open DyadicFixedNatural DyadicFixedClassification TripleFixedView TwentyOneFixedInequality
open TwentySevenInequality TwentySevenFixedRegion

theorem fixed_determined {B n p : ℕ} (hb : 0 < B) (fn : step (B+1) n=n) (fp : step (B+1) p=p)
    (agree : ∀ j : ℕ, j ≤ B → count B n j=count B p j) : n=p := by
  have same : hist B n=hist B p := by
    apply Multiset.ext.mpr
    intro d
    by_cases ok : 0 ≤ d ∧ d ≤ B
    · simpa only [count,Int.toNat_of_nonneg ok.1] using agree d.toNat (by omega)
    · have absent (x : ℕ) : d∉hist B x := fun h => by
        have lim := KaprekarNatural.valid_digits (b:=B+1) (by omega) x d h
        omega
      rw [Multiset.count_eq_zero_of_notMem (absent n),Multiset.count_eq_zero_of_notMem (absent p)]
  have sortperm (x : ℕ) : ((sortedDigits (B+1) x).map (fun d : ℕ => (d:ℤ))).Perm
      (KaprekarNatural.digits (B+1) x) := (List.mergeSort_perm _ _).map _
  have perm := (sortperm n).trans ((Multiset.coe_eq_coe.mp same).trans (sortperm p).symm)
  have ints := perm.eq_of_pairwise' (sortedDigits_ordered (B+1) n) (sortedDigits_ordered (B+1) p)
  have sorted : sortedDigits (B+1) n=sortedDigits (B+1) p := by
    simpa [List.map_map,Function.comp_def] using congrArg (List.map Int.toNat) ints
  rw [←fn,←fp]
  unfold step
  rw [sorted]

theorem parameters {s c p q : ℕ} (hs : 0 < s) (hp : 0 < p) (pq : p ≤ q) (bound : p+q ≤ c) :
    let n := number27 s c p q
    count 26 n 0=s ∧ excess 26 n=c ∧ c-count 26 n 4=p ∧ c-count 26 n 8=q := by
  let n := number27 s c p q
  have idx := (member hs hp pq bound).1
  have four : count 26 n 4=c-p := by simpa [copies] using digit hs hp pq bound 4 (by decide)
  have eight : count 26 n 8=c-q := by simpa [copies] using digit hs hp pq bound 8 (by decide)
  have ex : excess 26 n=c := by unfold excess; rw [idx.2.1,idx.2.2]; omega
  exact ⟨idx.2.1,ex,by change c-count 26 n 4=p; omega,by change c-count 26 n 8=q; omega⟩

theorem representation {n : ℕ} (reg : regular 26 n) (fix : step 27 n=n)
    (inside : region (excess 26 n) (count 26 n)) :
    let k := count 26 n
    let s := k 0
    let c := excess 26 n
    n=number27 s c (c-k 4) (c-k 8) := by
  let k := count 26 n
  let s := k 0
  let c := excess 26 n
  let p := c-k 4
  let q := c-k 8
  have hs : 0 < s := reg.1 0 (by decide) (by decide)
  have hp : 0 < p := Nat.sub_pos_of_lt inside.1
  obtain ⟨pq,bound,low⟩ := lower_shape reg fix inside
  change p ≤ q at pq
  change p+q ≤ c at bound
  change ∀ j : ℕ, 0 < j → j < 13 → k j=copies c p q j at low
  have fresh := member hs hp pq bound
  apply fixed_determined (B:=26) (by decide) fix fresh.2
  intro j jb
  by_cases zero : j=0
  · subst j; exact fresh.1.2.1.symm
  by_cases top : j=26
  · subst j
    have ends : k 0 < k 26 := reg.2
    rw [fresh.1.2.2]
    change k 26=k 0+(k 26-k 0)
    omega
  rw [digit hs hp pq bound j jb]
  simp only [if_neg zero,if_neg top,zero_add,add_zero]
  obtain left|rfl|right := lt_trichotomy j 13
  · exact low j (by omega) left
  · exact (rules (m:=13) (by decide) reg fix).central
  · have orig := symmetric (m:=13) (by decide) reg fix (j:=j) (by omega) (by omega)
    change k (26-j)=k j at orig
    change k j=copies c p q j
    rw [←orig,low (26-j) (by omega) (by omega)]
    have interior : j < 26 := by omega
    interval_cases j <;> rfl

theorem classification (n : ℕ) :
    (regular 26 n ∧ step 27 n=n ∧ region (excess 26 n) (count 26 n)) ↔
    ∃ s c p q : ℕ, 0 < s ∧ 0 < p ∧ p ≤ q ∧ p+q ≤ c ∧ n=number27 s c p q := by
  constructor
  · rintro ⟨reg,fix,inside⟩
    obtain ⟨pq,bound,_⟩ := lower_shape reg fix inside
    exact ⟨_,_,_,_,reg.1 0 (by decide) (by decide),Nat.sub_pos_of_lt inside.1,pq,bound,representation reg fix inside⟩
  · rintro ⟨s,c,p,q,hs,hp,pq,bound,rfl⟩
    have mem := member hs hp pq bound
    have val := parameters hs hp pq bound
    dsimp only at val
    exact ⟨mem.1.1,mem.2,val.2.1.symm ▸ member_region hs hp pq bound⟩

theorem linear_width {s p : ℕ} (hs : 0 < s) (hp : 0 < p) (d z : ℕ) :
    let n := number27 s (2*p+d+z) p (p+d)
    (Nat.digits 27 n).length=2*s+70*p+41*d+39*z ∧
      (inequality 26 (count 26 n) ↔ 0 < d ∧ 0 < z) := by
  have pq : p ≤ p+d := by omega
  have bound : p+(p+d) ≤ 2*p+d+z := by omega
  have width := TwentySevenInequality.width hs hp pq bound
  have cond := TwentySevenInequality.passing hs hp pq bound
  dsimp only
  rw [width,cond]
  omega

theorem least_passing :
    (∀ n : ℕ, regular 26 n → step 27 n=n → region (excess 26 n) (count 26 n) →
        inequality 26 (count 26 n) → 152 ≤ (Nat.digits 27 n).length) ∧
    ∃! n : ℕ, regular 26 n ∧ step 27 n=n ∧ region (excess 26 n) (count 26 n) ∧
      inequality 26 (count 26 n) ∧ (Nat.digits 27 n).length=152 := by
  have bound (n : ℕ) (reg : regular 26 n) (fix : step 27 n=n)
      (inside : region (excess 26 n) (count 26 n)) (pass : inequality 26 (count 26 n)) :
      152 ≤ (Nat.digits 27 n).length ∧ ((Nat.digits 27 n).length=152 → n=number27 1 4 1 2) := by
    obtain ⟨s,c,p,q,hs,hp,pq,ct,rfl⟩ := (classification n).mp ⟨reg,fix,inside⟩
    obtain ⟨lt,slack⟩ := (passing hs hp pq ct).mp pass
    rw [TwentySevenInequality.width hs hp pq ct]
    refine ⟨by omega,?_⟩
    intro equal
    have s1 : s=1 := by omega
    have p1 : p=1 := by omega
    have q2 : q=2 := by omega
    have c4 : c=4 := by omega
    rw [s1,p1,q2,c4]
  have member := (classification (number27 1 4 1 2)).mpr
    ⟨1,4,1,2,by decide,by decide,by decide,by decide,rfl⟩
  have pass := (passing (s:=1) (c:=4) (p:=1) (q:=2) (by decide) (by decide) (by decide) (by decide)).mpr
    ⟨by decide,by decide⟩
  have exactSize := TwentySevenInequality.width (s:=1) (c:=4) (p:=1) (q:=2) (by decide) (by decide) (by decide) (by decide)
  exact ⟨fun n r f i p => (bound n r f i p).1,number27 1 4 1 2,
    ⟨member.1,member.2.1,member.2.2,pass,exactSize⟩,fun n h => (bound n h.1 h.2.1 h.2.2.1 h.2.2.2.1).2 h.2.2.2.2⟩

end TwentySevenFixedInteger
