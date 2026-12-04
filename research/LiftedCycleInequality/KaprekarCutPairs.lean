import Mathlib

/-! Positions and masses of complementary cuts in a repeated positive digit histogram. -/
namespace KaprekarCutPairs

/-- f i is the number of core digits through label i, for i strictly below B. -/
structure PrefixBounds (B M : ℕ) (f : ℕ → ℕ) : Prop where
  mass_pos : 0 < M
  zero : f 0=0
  below : ∀ a : ℕ, a < B → f a < M
  positive : ∀ a : ℕ, 0 < a → a < B → 0 < f a

def orderedPairs (B M : ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range B) ×ˢ (Finset.range B)).filter (fun p => f p.1+f p.2=M)

/-- (i,j) is the prefix through digit i and the suffix beginning at digit j+1. -/
def pairs (B M : ℕ) (f : ℕ → ℕ) := (orderedPairs B M f).filter (fun p => p.1 ≤ p.2)

def diagonals (B M : ℕ) (f : ℕ → ℕ) := (pairs B M f).filter (fun p => p.1=p.2)

theorem mem_ordered {B M a b : ℕ} {f : ℕ → ℕ} :
    (a,b)∈orderedPairs B M f ↔ a<B ∧ b<B ∧ f a+f b=M := by
  simp [orderedPairs,and_assoc]

theorem mem_pairs {B M a b : ℕ} {f : ℕ → ℕ} :
    (a,b)∈pairs B M f ↔ a≤b ∧ b<B ∧ f a+f b=M := by
  simp only [pairs,Finset.mem_filter,mem_ordered]
  omega

theorem both_pos {B M a b : ℕ} {f : ℕ → ℕ} (bd : PrefixBounds B M f) (p : (a,b)∈orderedPairs B M f) :
    0<a ∧ 0<b := by
  obtain ⟨ha,hb,eq⟩ := mem_ordered.mp p
  have la := bd.below a ha
  have lb := bd.below b hb
  constructor <;> by_contra! h
  · have e : a=0 := by omega
    rw [e,bd.zero] at eq
    omega
  · have e : b=0 := by omega
    rw [e,bd.zero] at eq
    omega

theorem ordered_card (B M : ℕ) (f : ℕ → ℕ) :
    (orderedPairs B M f).card+(diagonals B M f).card=2*(pairs B M f).card := by
  let all := orderedPairs B M f
  let inc := pairs B M f
  let back := all.filter (fun p => ¬ p.1 ≤ p.2)
  let strict := inc.filter (fun p => ¬ p.1=p.2)
  have swap : back.card=strict.card := by
    refine Finset.card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨a,b⟩ h
      simp only [back,Finset.mem_filter,all,mem_ordered] at h
      simp only [strict,inc,Prod.swap_prod_mk,Finset.mem_filter,mem_pairs]
      omega
    · rintro ⟨a,b⟩ h
      simp only [strict,inc,Finset.mem_filter,mem_pairs] at h
      simp only [back,all,Prod.swap_prod_mk,Finset.mem_filter,mem_ordered]
      omega
  have allsplit : inc.card+back.card=all.card :=
    Finset.card_filter_add_card_filter_not (s:=all) (fun p => p.1 ≤ p.2)
  have incsplit : (diagonals B M f).card+strict.card=inc.card :=
    Finset.card_filter_add_card_filter_not (s:=inc) (fun p => p.1=p.2)
  change all.card+_ = 2*inc.card
  omega

def repeated (B M : ℕ) (f : ℕ → ℕ) (i : ℕ) := i/B*M+f (i%B)

theorem coordinates {a B : ℕ} (q : ℕ) (ha : a < B) :
    (q*B+a)/B=q ∧ (q*B+a)%B=a := by
  have hb : 0 < B := by omega
  rw [Nat.mul_comm q B,Nat.mul_add_div hb,Nat.mul_add_mod,Nat.div_eq_of_lt ha,Nat.mod_eq_of_lt ha,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem expand (i B : ℕ) : i/B*B+i%B=i := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod i B

theorem fit {B a q t : ℕ} (ha : a<B) (hq : q<t) : q*B+a<t*B := by
  have le := Nat.mul_le_mul_right B (show q+1 ≤ t by omega)
  rw [Nat.succ_mul] at le
  omega

theorem packed_le {B a b p q : ℕ} (ha : a < B) (hb : b < B) :
    p*B+a ≤ q*B+b ↔ p<q ∨ p=q ∧ a≤b := by
  constructor
  · intro le
    by_cases lt : p < q
    · exact Or.inl lt
    by_cases eq : p=q
    · exact Or.inr ⟨eq,by simpa [eq] using le⟩
    have impossible := fit (q:=q) (t:=p) hb (by omega)
    omega
  · rintro (lt|⟨rfl,ab⟩)
    · have := fit ha lt
      omega
    · omega

private theorem carry {M x y k t : ℕ} (hm : 0 < M) (hx : x < M) (hy : y < M)
    (eq : k*M+(x+y)=t*M) : (k=t ∧ x+y=0) ∨ (k+1=t ∧ x+y=M) := by
  have le : k ≤ t := Nat.le_of_mul_le_mul_right (by omega : k*M ≤ t*M) hm
  have lt : t < k+2 := (Nat.mul_lt_mul_right hm).mp (by
    rw [Nat.add_mul]
    omega)
  by_cases same : k=t
  · exact Or.inl ⟨same,by rw [←same] at eq; omega⟩
  · have one : k+1=t := by omega
    rw [←one,Nat.succ_mul] at eq
    exact Or.inr ⟨one,by omega⟩

/-- Full blocks and complementary partial blocks are the only ways to attain total mass tM. -/
theorem equality_iff {B M t p q a b : ℕ} {f : ℕ → ℕ} (bd : PrefixBounds B M f) (ha : a<B) (hb : b<B) :
    repeated B M f (p*B+a)+repeated B M f (q*B+b)=t*M ↔
      (a=0 ∧ b=0 ∧ p+q=t) ∨ ((a,b)∈orderedPairs B M f ∧ p+q+1=t) := by
  obtain ⟨pd,pm⟩ := coordinates p ha
  obtain ⟨qd,qm⟩ := coordinates q hb
  simp only [repeated,pd,pm,qd,qm,mem_ordered]
  constructor
  · intro eq
    have regroup : (p+q)*M+(f a+f b)=t*M := by rw [add_mul]; omega
    obtain ⟨full,zero⟩|⟨short,comp⟩ := carry bd.mass_pos (bd.below a ha) (bd.below b hb) regroup
    · left
      refine ⟨?_,?_,full⟩
      · by_contra! pos
        have := bd.positive a (by omega) ha
        omega
      · by_contra! pos
        have := bd.positive b (by omega) hb
        omega
    · exact Or.inr ⟨⟨ha,hb,comp⟩,short⟩
  · rintro (⟨rfl,rfl,rfl⟩|⟨⟨_,_,comp⟩,rfl⟩)
    · rw [bd.zero,add_mul]
      omega
    · rw [Nat.succ_mul,add_mul]
      omega

end KaprekarCutPairs
