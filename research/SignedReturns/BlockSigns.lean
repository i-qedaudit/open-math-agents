import BlockPermutations
import SymmetricWalks

namespace SignedReturns

open Equiv SignedBallot
open scoped BigOperators Classical

private def pairWeight {N : ℕ} (σ : Perm (Fin N)) (a b : Fin N) : ℤˣ :=
  if a < b then (if σ a < σ b then 1 else -1) else 1

private theorem sign_pairs {N : ℕ} (σ : Perm (Fin N)) : Perm.sign σ = ∏ a, ∏ b, pairWeight σ a b := by
  rw [Perm.sign_eq_prod_prod_Ioi]
  refine Finset.prod_congr rfl fun a _ => ?_
  have he : Finset.Ioi a = Finset.univ.filter (a < ·) := by ext b; simp
  rw [he, Finset.prod_filter]
  rfl

private theorem left_lt_right {m n : ℕ} (i : Fin m) (j : Fin n) : i.castAdd n < j.natAdd m := by
  change i.val < m + j.val
  omega

theorem shuffle_cross_product {m n : ℕ} (S : Selection m n) : Perm.sign (shuffle S) =
    ∏ i : Fin m, ∏ j : Fin n, (if leftOrder S i < rightOrder S j then (1 : ℤˣ) else -1) := by
  have hl (i : Fin m) : (∏ b, pairWeight (shuffle S) (i.castAdd n) b) =
      ∏ j : Fin n, (if leftOrder S i < rightOrder S j then (1 : ℤˣ) else -1) := by
    rw [Fin.prod_univ_add]
    have h (j : Fin m) : pairWeight (shuffle S) (i.castAdd n) (j.castAdd n) = 1 := by
      unfold pairWeight
      by_cases hij : i < j
      · rw [if_pos (show i.castAdd n < j.castAdd n from hij), shuffle_left, shuffle_left,
          if_pos ((leftOrder S).strictMono hij)]
      · rw [if_neg (show ¬i.castAdd n < j.castAdd n from hij)]
    simp only [h, Finset.prod_const_one, one_mul]
    apply Finset.prod_congr rfl
    intro j _
    simp only [pairWeight, if_pos (left_lt_right i j), shuffle_left, shuffle_right]
  have hr (j : Fin n) : (∏ b, pairWeight (shuffle S) (j.natAdd m) b) = 1 := by
    rw [Fin.prod_univ_add]
    have h₁ (i : Fin m) : pairWeight (shuffle S) (j.natAdd m) (i.castAdd n) = 1 :=
      if_neg (left_lt_right i j).not_gt
    have h₂ (i : Fin n) : pairWeight (shuffle S) (j.natAdd m) (i.natAdd m) = 1 := by
      unfold pairWeight
      by_cases hji : j < i
      · rw [if_pos (show j.natAdd m < i.natAdd m from Nat.add_lt_add_left hji m), shuffle_right, shuffle_right,
          if_pos ((rightOrder S).strictMono hji)]
      · rw [if_neg (show ¬j.natAdd m < i.natAdd m from fun hh => hji (Nat.lt_of_add_lt_add_left hh))]
    simp [h₁, h₂]
  rw [sign_pairs, Fin.prod_univ_add]
  simp only [hl, hr, Finset.prod_const_one, mul_one]

def crosses {m n : ℕ} (S : Selection m n) (p : Fin m × Fin n) : Prop :=
  rightOrder S p.2 < leftOrder S p.1

noncomputable def crossCount {m n : ℕ} (S : Selection m n) : ℕ :=
  (Finset.univ.filter (crosses S)).card

theorem shuffle_cross_count {m n : ℕ} (S : Selection m n) :
    (Perm.sign (shuffle S) : ℤ) = (-1 : ℤ)^(crossCount S) := by
  have hd (i : Fin m) (j : Fin n) : leftOrder S i ≠ rightOrder S j :=
    fun he => (right_not_mem S j) (he ▸ left_mem S i)
  have hu : Perm.sign (shuffle S) = (-1 : ℤˣ)^(crossCount S) := by
    rw [shuffle_cross_product]
    calc
      _ = ∏ p : Fin m × Fin n, (if crosses S p then (-1 : ℤˣ) else 1) := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        by_cases h : leftOrder S i < rightOrder S j
        · rw [if_pos h, if_neg (show ¬crosses S (i,j) from h.not_gt)]
        · have hr := lt_of_le_of_ne (le_of_not_gt h) (hd i j).symm
          rw [if_neg h, if_pos (show crosses S (i,j) from hr)]
      _ = _ := by rw [← Finset.prod_filter]; simp [crossCount]
  rw [hu]
  simp

theorem symmetric_cross_count {m n : ℕ} (x : Fin (m+n) → ℝ) (hx : StrictMono x) (S : Selection m n)
    (hl : symmetric (x ∘ leftOrder S)) (hr : symmetric (x ∘ rightOrder S)) :
    2*crossCount S = m*n := by
  let e : Fin m × Fin n ≃ Fin m × Fin n := Fin.revPerm.prodCongr Fin.revPerm
  have he (p : Fin m × Fin n) : crosses S (e p) ↔ ¬crosses S p := by
    rcases p with ⟨i,j⟩
    change rightOrder S j.rev < leftOrder S i.rev ↔ ¬rightOrder S j < leftOrder S i
    rw [← hx.lt_iff_lt, ← hx.lt_iff_lt]
    change (x ∘ rightOrder S) j.rev < (x ∘ leftOrder S) i.rev ↔ ¬x (rightOrder S j) < x (leftOrder S i)
    rw [hr, hl, neg_lt_neg_iff]
    have hne : x (leftOrder S i) ≠ x (rightOrder S j) :=
      fun hi => (right_not_mem S j) (hx.injective hi ▸ left_mem S i)
    exact ⟨LT.lt.not_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) hne⟩
  have hh : (Finset.univ.filter (fun p => ¬crosses S p)).card = crossCount S := by
    unfold crossCount
    apply Finset.card_bijective e e.bijective
    intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, he]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (crosses S)
  rw [hh, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
  change crossCount S + crossCount S = m*n at hc
  omega

theorem symmetric_shuffle_sign {m n : ℕ} (x : Fin (m+n) → ℝ) (hx : StrictMono x) (S : Selection m n)
    (hl : symmetric (x ∘ leftOrder S)) (hr : symmetric (x ∘ rightOrder S)) :
    (Perm.sign (shuffle S) : ℤ) = (-1 : ℤ)^(m*n/2) := by
  rw [shuffle_cross_count, ← symmetric_cross_count x hx S hl hr]
  simp

end SignedReturns
