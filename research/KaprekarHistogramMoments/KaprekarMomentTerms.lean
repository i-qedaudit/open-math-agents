import Mathlib

/-! Positive expansion of a power with two indicator summands. -/
namespace KaprekarMomentTerms

structure Term where
  power : ℕ
  low : Bool
  high : Bool
  deriving DecidableEq

def plain (k : ℕ) : Term := ⟨k,false,false⟩
def stepP (c : Term) : Term := {c with power:=c.power+1}
def stepL (c : Term) : Term := {c with low:=true}
def stepH (c : Term) : Term := {c with high:=true}

def mixed : ℕ → List Term
  | 0 => []
  | k+1 => (mixed k).map stepP ++ (plain k :: mixed k).map stepL ++ (plain k :: mixed k).map stepH

def terms (k : ℕ) := plain k :: mixed k

private theorem next_terms (k : ℕ) :
    terms (k+1)=(terms k).map stepP ++ (terms k).map stepL ++ (terms k).map stepH := rfl

theorem mixed_bounds {k : ℕ} {c : Term} (hc : c∈mixed k) :
    c.power<k ∧ (c.low=true ∨ c.high=true) := by
  induction k generalizing c with
  | zero => simp [mixed] at hc
  | succ k ih =>
    simp only [mixed,List.mem_append,List.mem_map] at hc
    rcases hc with (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩
    · exact ⟨Nat.succ_lt_succ (ih ht).1,(ih ht).2⟩
    · rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨Nat.lt_succ_self _,Or.inl rfl⟩
      · exact ⟨Nat.lt_succ_of_lt (ih ht).1,Or.inl rfl⟩
    · rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨Nat.lt_succ_self _,Or.inr rfl⟩
      · exact ⟨Nat.lt_succ_of_lt (ih ht).1,Or.inr rfl⟩

def monomial (p l h : ℕ) (c : Term) :=
  p^c.power*(if c.low then l else 1)*(if c.high then h else 1)

private theorem scaled (s : List Term) (f g : Term → ℕ) (n : ℕ)
    (same : ∀ c, f c=n*g c) : (s.map f).sum=n*(s.map g).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp [same a,ih,Nat.mul_add]

theorem expanded (p l h k : ℕ) (hl : l≤1) (hh : h≤1) :
    ((terms k).map (monomial p l h)).sum=(p+l+h)^k := by
  induction k with
  | zero => simp [terms,mixed,plain,monomial]
  | succ k ih =>
    let f := monomial p l h
    have pw : ∀ c, f (stepP c)=p*f c := by
      intro c
      change p^(c.power+1)*_ * _=p*(p^c.power*_ * _)
      rw [pow_succ]; ac_rfl
    have lo : ∀ c, f (stepL c)=l*f c := by
      rintro ⟨i,b,d⟩
      rcases (show l=0 ∨ l=1 by omega) with rfl|rfl <;> cases b <;> simp [f,monomial,stepL]
    have hi : ∀ c, f (stepH c)=h*f c := by
      rintro ⟨i,b,d⟩
      rcases (show h=0 ∨ h=1 by omega) with rfl|rfl <;> cases d <;> simp [f,monomial,stepH]
    change ((terms (k+1)).map f).sum=_
    rw [next_terms]
    simp only [List.map_append,List.sum_append,List.map_map]
    rw [scaled _ (f ∘ stepP) f p pw,scaled _ (f ∘ stepL) f l lo,scaled _ (f ∘ stepH) f h hi]
    dsimp only [f]
    rw [ih,pow_succ]
    ring

theorem commute {α β : Type*} (s : Finset α) (l : List β) (f : α → β → ℕ) :
    (∑ a∈s, (l.map (f a)).sum)=(l.map fun c => ∑ a∈s, f a c).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

end KaprekarMomentTerms
