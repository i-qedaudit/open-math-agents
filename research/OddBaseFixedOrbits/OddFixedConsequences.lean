import OddFixedClassification

/-! The one-extra-maximum case, its minimum width, and dyadic-maximum uniqueness. -/
namespace OddFixedConsequences
open KaprekarDigits LiftCore LiftBags LiftFamily LiftRegular FixedTransport FixedSubgroup
open OddFixedFrame OddFixedDecompose OddFixedClassification

def regular (B n : ℕ) := (∀ j : ℤ, 0 ≤ j → j ≤ B → 0 < (hist B n).count j) ∧
  (hist B n).count 0 < (hist B n).count (B:ℤ)

def unitIndex (B s n : ℕ) := regular B n ∧ (hist B n).count 0=s ∧ (hist B n).count (B:ℤ)=s+1

theorem unit_iff {B s n : ℕ} (hs : 0<s) : unitIndex B s n ↔ countsAtLeast B s 1 n := by
  constructor
  · rintro ⟨reg,zero,top⟩
    exact ⟨zero,top,fun j jl jh => reg.1 j (by omega) jh.le⟩
  · rintro ⟨zero,top,inner⟩
    refine ⟨⟨?_,by omega⟩,zero,top⟩
    intro j jl jh
    by_cases z : j=0
    · subst j; omega
    · by_cases hi : j=(B:ℤ)
      · subst j; omega
      · exact inner j (by omega) (by omega)

theorem unit_primitive {B n : ℕ} (hb : 0<B) (h : unitIndex B 1 n) : primitiveProper (B+1) n := by
  obtain ⟨e,loc,hh⟩ := extract hb ((unit_iff (by decide)).mp h)
  let x : Bag := (1:ℕ) • full B+e
  have bd := bounded_core (c:=1) loc
  refine ⟨x,by simpa [x] using bd,?_,?_⟩
  · change properCore B x
    refine ⟨?_,?_⟩
    · intro j jl jh
      change 0 < ((1:ℕ) • full B+e).count (j:ℤ)
      rw [one_smul,Multiset.count_add,full_count,if_pos ⟨by omega,by omega⟩]
      omega
    · intro d divides
      have hit := divides B hb (le_refl _)
      have miss : (B:ℤ)∉e := fun z => lt_irrefl _ (loc _ z).2
      change d ∣ ((1:ℕ) • full B+e).count (B:ℤ) at hit
      rw [one_smul,Multiset.count_add,full_count,if_pos ⟨by omega,le_refl _⟩,
        Multiset.count_eq_zero_of_notMem miss,Nat.add_zero] at hit
      exact Nat.eq_one_of_dvd_one hit
  · simpa [outer,x] using hh

theorem zero_allowed (a t : ℕ) : allowed a t 0 := by simp [allowed,symmetric]

theorem minimum_width {v t s c : ℕ} (ht : 0<t) (odd : Odd t) (hs : 0<s) (hc : 0<c) :
    let a := 2^(v+1)
    let B := a*t
    let w := 2*s+c*(2*B-t)
    (∀ n, countsAtLeast B s c n → step (B+1) n=n → w ≤ (Nat.digits (B+1) n).length) ∧
        ∃! n : ℕ, countsAtLeast B s c n ∧ step (B+1) n=n ∧ (Nat.digits (B+1) n).length=w := by
  let a := 2^(v+1)
  let B := a*t
  let w := 2*s+c*(2*B-t)
  have valid := zero_allowed a t
  have base := realize_parameter ht odd hs hc valid
  have low : (Nat.digits (B+1) (integer a t s c 0)).length=w := by
    simpa only [Multiset.card_zero,Nat.add_zero] using width ht odd hs hc valid
  constructor
  · intro n reg fix
    obtain ⟨q,⟨ok,rfl⟩,_⟩ := (classification ht odd hs hc n).mp ⟨reg,fix⟩
    exact (width ht odd hs hc ok) ▸ Nat.le_add_right _ _
  · refine ⟨integer a t s c 0,⟨base.2.1,base.2.2,low⟩,?_⟩
    rintro n ⟨reg,fix,size⟩
    obtain ⟨q,⟨ok,rfl⟩,_⟩ := (classification ht odd hs hc n).mp ⟨reg,fix⟩
    have total := width ht odd hs hc ok
    change (Nat.digits (B+1) (integer a t s c q)).length=w+q.card at total
    change (Nat.digits (B+1) (integer a t s c q)).length=w at size
    have empty : q=0 := Multiset.card_eq_zero.mp (by omega)
    rw [empty]

theorem dyadic_unique (v : ℕ) {s c : ℕ} (hs : 0<s) (hc : 0<c) :
    ∃! n : ℕ, countsAtLeast (2^(v+1)) s c n ∧ step (2^(v+1)+1) n=n := by
  let a := 2^(v+1)
  have ht : 0<1 := by decide
  have odd : Odd 1 := ⟨0,rfl⟩
  have base := (realize_parameter ht odd hs hc (zero_allowed a 1)).2
  refine ⟨integer a 1 s c 0,by simpa only [Nat.mul_one] using base,?_⟩
  rintro n ⟨data,fix⟩
  have pred := classification (v:=v) ht odd hs hc n
  simp only [Nat.mul_one] at pred
  obtain ⟨q,⟨ok,rfl⟩,_⟩ := pred.mp ⟨data,fix⟩
  have empty : q=0 := Multiset.eq_zero_of_forall_notMem (fun d hd => by
    have := ok.1 d hd
    simp [multiples,lower,labels] at this)
  rw [empty]

/-- The hypothesis on interior counts is automatic with one extra maximum in every odd base. -/
theorem every_odd {b : ℕ} (large : 3 ≤ b) (oddBase : Odd b) :
    ∃ v t : ℕ, 0<t ∧ Odd t ∧ b=2^(v+1)*t+1 ∧
      ∀ s n : ℕ, 0<s → ((unitIndex (b-1) s n ∧ step b n=n) ↔
        ∃! q : Bag, allowed (2^(v+1)) t q ∧ n=integer (2^(v+1)) t s 1 q) := by
  obtain ⟨m,hm⟩ := oddBase
  obtain ⟨v,t,odd,split⟩ := Nat.exists_eq_two_pow_mul_odd (n:=m) (by omega)
  have ht : 0<t := by obtain ⟨i,hi⟩ := odd; omega
  have root : b=2^(v+1)*t+1 := by rw [hm,split,pow_succ']; ring
  refine ⟨v,t,ht,odd,root,?_⟩
  intro s n hs
  rw [root,Nat.add_sub_cancel,unit_iff hs]
  exact classification ht odd hs (c:=1) (by decide) n

end OddFixedConsequences
