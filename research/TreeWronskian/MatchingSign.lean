import DominoPairs

namespace TreeWronskian.ParentTree

open Equiv Finset
open scoped BigOperators Classical

def heads {n : ℕ} (M : Fin n → Fin n) := univ.filter fun v => v<M v

def crossing {n : ℕ} (M : Fin n → Fin n) (p : Fin n × Fin n) : Prop :=
  p.1<p.2 ∧ p.2<M p.1 ∧ M p.1<M p.2

noncomputable def crossingCount {n : ℕ} (M : Fin n → Fin n) :=
  (((heads M) ×ˢ (heads M)).filter (crossing M)).card

private def edgeFactor {n : ℕ} (a b c d : Fin n) : ℤˣ :=
  if a<c ∧ c<b ∧ b<d then -1 else 1

private def cmpSign {n : ℕ} (a b : Fin n) : ℤˣ := if a<b then 1 else -1

private theorem four_sign {n : ℕ} {a b c d : Fin n} (h₁ : a<b) (h₂ : c<d)
    (h₃ : a≠c) (h₄ : a≠d) (h₅ : b≠c) (h₆ : b≠d) :
    (cmpSign a c*cmpSign a d)*(cmpSign b c*cmpSign b d)=edgeFactor a b c d*edgeFactor c d a b := by
  unfold cmpSign edgeFactor
  split_ifs <;> first | omega | decide

private theorem product_slots {n : ℕ} {A : Type*} [CommMonoid A] (hn : n%2=0) (f : Fin n → A) :
    ∏ k, f k = ∏ i : Fin (n/2), f (leftSlot i)*f (rightSlot i) := by
  classical
  let L := univ.image (@leftSlot n)
  let R := univ.image (@rightSlot n)
  have he : L ∪ R=univ := by
    apply eq_univ_of_forall
    intro k
    obtain ⟨i,h|h⟩ := exists_slot hn k
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
  have hd : Disjoint L R := by
    apply disjoint_left.mpr
    rintro k hk hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    obtain ⟨j,_,hj⟩ := mem_image.mp hr
    have h := congrArg Fin.val hj
    change 2*j.val+1=2*i.val at h
    omega
  have hl : Function.Injective (@leftSlot n) := fun i j h => by simpa using congrArg (pairIndex hn) h
  have hr : Function.Injective (@rightSlot n) := fun i j h => by simpa using congrArg (pairIndex hn) h
  rw [←he,prod_union hd,prod_mul_distrib]
  exact congrArg₂ (·*·) (prod_image hl.injOn) (prod_image hr.injOn)

private def weight {n : ℕ} (σ : Perm (Fin n)) (a b : Fin n) : ℤˣ :=
  if a<b then cmpSign (σ a) (σ b) else 1

private theorem sign_weights {n : ℕ} (σ : Perm (Fin n)) : Perm.sign σ=∏ a, ∏ b, weight σ a b := by
  rw [Perm.sign_eq_prod_prod_Ioi]
  refine prod_congr rfl fun a _ => ?_
  have he : Ioi a=univ.filter (a<·) := by ext b; simp
  rw [he,prod_filter]
  rfl

private theorem four_weights {n : ℕ} (σ : Perm (Fin n)) (hinc : ∀ i, σ (leftSlot i)<σ (rightSlot i))
    (i j : Fin (n/2)) :
    (weight σ (leftSlot i) (leftSlot j)*weight σ (leftSlot i) (rightSlot j))*
      (weight σ (rightSlot i) (leftSlot j)*weight σ (rightSlot i) (rightSlot j)) =
      if i<j then edgeFactor (σ (leftSlot i)) (σ (rightSlot i)) (σ (leftSlot j)) (σ (rightSlot j)) *
        edgeFactor (σ (leftSlot j)) (σ (rightSlot j)) (σ (leftSlot i)) (σ (rightSlot i)) else 1 := by
  have hlt {u v : Fin (n/2)} (h : u<v) : rightSlot u < leftSlot v := by
    change 2*u.val+1<2*v.val
    omega
  rcases lt_trichotomy i j with h|h|h
  · have hrl := hlt h
    have hll := (left_lt_right i).trans hrl
    have hrr := hrl.trans (left_lt_right j)
    have hlr := hll.trans (left_lt_right j)
    simp only [weight,h,hll,hlr,hrl,hrr,if_true]
    exact four_sign (hinc i) (hinc j) (σ.injective.ne hll.ne) (σ.injective.ne hlr.ne)
      (σ.injective.ne hrl.ne) (σ.injective.ne hrr.ne)
  · subst j
    simp [weight,cmpSign,left_lt_right i,(left_lt_right i).not_gt,hinc]
  · have hrl := hlt h
    have hll := (left_lt_right j).trans hrl
    have hrr := hrl.trans (left_lt_right i)
    have hlr := hll.trans (left_lt_right i)
    simp [weight,h.not_gt,hrl.not_gt,hll.not_gt,hrr.not_gt,hlr.not_gt]

private theorem ordered_pair_product {N : ℕ} {A : Type*} [CommMonoid A] (C : Fin N → Fin N → A)
    (hC : ∀ i, C i i=1) : (∏ i, ∏ j, if i<j then C i j*C j i else 1) = ∏ i, ∏ j, C i j := by
  let L (i j : Fin N) := if i<j then C i j else 1
  let R (i j : Fin N) := if j < i then C i j else 1
  have he (i j) : (if i<j then C i j*C j i else 1)=L i j*R j i := by by_cases h : i<j <;> simp [L,R,h]
  have hf (i j) : L i j*R i j=C i j := by
    rcases lt_trichotomy i j with h|h|h
    · simp [L,R,h,h.not_gt]
    · subst j; simp [L,R,hC]
    · simp [L,R,h,h.not_gt]
  simp only [he,prod_mul_distrib]
  rw [prod_comm (f := fun i j => R j i),←prod_mul_distrib]
  simp only [←prod_mul_distrib,hf]

private theorem sign_by_heads {n : ℕ} (hn : n%2=0) (σ : Perm (Fin n))
    (hinc : ∀ i, σ (leftSlot i)<σ (rightSlot i)) : Perm.sign σ =
    ∏ i, ∏ j, edgeFactor (σ (leftSlot i)) (σ (rightSlot i)) (σ (leftSlot j)) (σ (rightSlot j)) := by
  let C i j := edgeFactor (σ (leftSlot i)) (σ (rightSlot i)) (σ (leftSlot j)) (σ (rightSlot j))
  have hh : ∀ i, C i i=1 := by simp [C,edgeFactor]
  rw [sign_weights,product_slots hn (fun a => ∏ b, weight σ a b),←ordered_pair_product C hh]
  refine prod_congr rfl fun i _ => ?_
  rw [product_slots hn (fun b => weight σ (leftSlot i) b),product_slots hn (fun b => weight σ (rightSlot i) b),
    ←prod_mul_distrib]
  exact prod_congr rfl fun j _ => four_weights σ hinc i j

theorem matched_sign {n : ℕ} (hn : n%2=0) (M : Fin n → Fin n) (hi : Function.Involutive M)
    (σ : Perm (Fin n)) (hinc : ∀ j, σ (leftSlot j)<σ (rightSlot j))
    (hm : ∀ j, M (σ (leftSlot j))=σ (rightSlot j)) : (Perm.sign σ : ℤ)=(-1 : ℤ)^(crossingCount M) := by
  let a (j : Fin (n/2)) := σ (leftSlot j)
  have hinj : Function.Injective a := by
    intro i j h
    have h' := congrArg (pairIndex hn) (σ.injective h)
    simpa using h'
  have he : univ.image a=heads M := by
    ext v
    constructor
    · rintro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,(hm i).symm ▸ hinc i⟩
    · intro hv
      obtain ⟨k,rfl⟩ := σ.surjective v
      obtain ⟨j,h|h⟩ := exists_slot hn k <;> subst k
      · exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
      · have h' := (mem_filter.mp hv).2
        rw [←hm j,hi,hm] at h'
        exact ((hinc j).asymm h').elim
  let W (u v : Fin n) := edgeFactor u (M u) v (M v)
  have hW (i j) : edgeFactor (σ (leftSlot i)) (σ (rightSlot i)) (σ (leftSlot j)) (σ (rightSlot j))=W (a i) (a j) := by
    simp only [W,a,hm]
  have hh : Perm.sign σ=(-1 : ℤˣ)^(crossingCount M) := by
    rw [sign_by_heads hn σ hinc]
    simp only [hW]
    calc
      (∏ i, ∏ j, W (a i) (a j)) = ∏ u ∈ heads M, ∏ v ∈ heads M, W u v := by
        rw [←he,prod_image hinj.injOn]
        refine prod_congr rfl fun i _ => ?_
        rw [prod_image hinj.injOn]
      _ = ∏ p ∈ (heads M) ×ˢ (heads M), (if crossing M p then (-1 : ℤˣ) else 1) := by
        rw [prod_product]
        refine prod_congr rfl fun x _ => prod_congr rfl fun y _ => ?_
        by_cases h : x<y ∧ y<M x ∧ M x<M y <;> simp [W,edgeFactor,crossing,h]
      _ = _ := by rw [←prod_filter]; simp [crossingCount]
  rw [hh]
  simp

end TreeWronskian.ParentTree
