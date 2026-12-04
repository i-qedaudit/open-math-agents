import KaprekarCoreCuts

/-! Tests for a single positive block to contain complementary cuts. -/
namespace PositiveCoreCuts
open LiftCore LiftBags LiftFamily KaprekarCutPairs KaprekarCoreCuts

theorem next (x : Bag) (i : ℕ) : corePrefix x (i+1)=corePrefix x i+x.count ((i+1:ℕ):ℤ) := by
  induction x using Multiset.induction_on with
  | empty => simp [corePrefix]
  | cons d x ih =>
    simp only [corePrefix,Multiset.countP_cons,Multiset.count_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [ih]
    split_ifs <;> omega

theorem monotone (x : Bag) : Monotone (corePrefix x) :=
  monotone_nat_of_le_succ (fun i => by rw [next]; omega)

theorem strict {B : ℕ} {x : Bag} (full : ∀ j : ℕ, 0<j → j≤B → 0<x.count (j:ℤ))
    {i j : ℕ} (less : i<j) (upper : j≤B) : corePrefix x i<corePrefix x j := by
  have pos := full (i+1) (by omega) (by omega)
  have h := monotone x (show i+1 ≤ j by omega)
  rw [next] at h
  omega

theorem diagonal_le_one {B : ℕ} {x : Bag} (full : ∀ j : ℕ, 0<j → j≤B → 0<x.count (j:ℤ)) :
    (diagonals B x.card (corePrefix x)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd
  obtain ⟨p,ab⟩ := Finset.mem_filter.mp hab
  obtain ⟨q,cd⟩ := Finset.mem_filter.mp hcd
  change a=b at ab
  change c=d at cd
  subst b
  subst d
  obtain ⟨_,aB,first⟩ := mem_pairs.mp p
  obtain ⟨_,cB,second⟩ := mem_pairs.mp q
  obtain lt|same|gt := lt_trichotomy a c
  · have h := strict full lt cB.le
    omega
  · rw [same]
  · have h := strict full gt aB.le
    omega

theorem even_clean {B : ℕ} {x : Bag} (bd : bounded B (asc x))
    (even : ∀ j : ℕ, 0<j → j<B → x.count (j:ℤ)%2=0) (odd_mass : x.card%2=1) :
    pairs B x.card (corePrefix x)=∅ := by
  have parity (i : ℕ) (ib : i<B) : corePrefix x i%2=0 := by
    induction i with
    | zero =>
      have zero : corePrefix x 0=0 := Multiset.countP_eq_zero.mpr (fun d hd => by
        have := (bd d ((Multiset.mem_sort _).mpr hd)).1
        omega)
      rw [zero]
    | succ i ih =>
      rw [next,Nat.add_mod,ih (by omega),even (i+1) (by omega) ib]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨i,j⟩ hit
  obtain ⟨le,jb,sum⟩ := mem_pairs.mp hit
  have mod := congrArg (·%2) sum
  rw [Nat.add_mod,parity i (by omega),parity j jb,odd_mass] at mod
  contradiction

private theorem reflected_high {B b : ℕ} (hb : 0<B) (bb : b<B) (x : Bag)
    (bound : ∀ d∈x, 1≤d ∧ d≤(B:ℤ)) :
    (x.map (negDigit B)).countP (fun d => (b:ℤ)<d)=corePrefix x (B-1-b)+x.count (B:ℤ) := by
  induction x using Multiset.induction_on with
  | empty => simp [corePrefix]
  | cons d x ih =>
    have db := bound d (Multiset.mem_cons_self d x)
    have tail := ih (fun z hz => bound z (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.map_cons,Multiset.countP_cons,corePrefix,Multiset.count_cons] at tail ⊢
    rw [tail]
    by_cases top : d=B
    · subst d
      rw [neg_top hb]
      split_ifs <;> omega
    · have rule : negDigit B d=(B:ℤ)-d := rep_neg ⟨db.1,by omega⟩
      rw [rule]
      split_ifs <;> omega

theorem symmetric_clean {B : ℕ} {x : Bag} (hb : 0<B) (bd : bounded B (asc x)) (sym : symmetric B x)
    (unit : x.count (B:ℤ)=1) (twice : ∀ j : ℕ, 0<j → j<B → 2≤x.count (j:ℤ)) :
    pairs B x.card (corePrefix x)=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨i,j⟩ hit
  obtain ⟨le,jb,sum⟩ := mem_pairs.mp hit
  have high := reflected_high hb jb x (fun d hd => bd d ((Multiset.mem_sort _).mpr hd))
  change x.map (negDigit B)=x at sym
  rw [sym,unit] at high
  have total := complement x j
  have eq : corePrefix x i=corePrefix x (B-1-j)+1 := by omega
  by_cases weak : i ≤ B-1-j
  · have lower := monotone x weak
    omega
  · have inc := monotone x (show B-1-j+1 ≤ i by omega)
    rw [next] at inc
    have large := twice (B-1-j+1) (by omega) (by omega)
    omega

end PositiveCoreCuts
