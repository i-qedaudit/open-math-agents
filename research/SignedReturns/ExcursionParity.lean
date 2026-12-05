import StrictWalks
import LateParity

namespace SignedReturns

open Equiv SignedBallot
open scoped BigOperators Classical

def properNeg {n : ℕ} (y : Fin n → ℝ) : Prop :=
  ∀ k : Fin n, 0 < k.val → prefixSum y k.castSucc < 0

noncomputable def returnTimes {n : ℕ} (y : Fin n → ℝ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun k => 0 < k.val ∧ prefixSum y k = 0

theorem prefix_neg {n : ℕ} (y : Fin n → ℝ) (k : Fin (n+1)) :
    prefixSum (fun i => -y i) k = -prefixSum y k := by
  unfold prefixSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val < k.val <;> simp [h]

theorem one_return_iff {n : ℕ} (y : Fin (n+1) → ℝ) (hz : ∑ i, y i = 0) :
    (legal y ∧ (returnTimes y).card = 1) ↔ properNeg y := by
  have hl : Fin.last (n+1) ∈ returnTimes y := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.val_last]; omega, (prefix_full y).trans hz⟩
  constructor
  · rintro ⟨hw, hc⟩ k hk
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    rw [ha, Finset.mem_singleton] at hl
    subst a
    apply lt_of_le_of_ne (hw k.castSucc)
    intro he
    have hm : k.castSucc ∈ returnTimes y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, he⟩
    rw [ha, Finset.mem_singleton] at hm
    exact (Fin.castSucc_lt_last k).ne hm
  · intro hp
    constructor
    · intro k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp [prefix_full, hz]
      · by_cases hj : 0 < j.val
        · exact (hp j hj).le
        · have he : j = 0 := Fin.ext (by change j.val = 0; omega)
          subst j
          simp [prefixSum]
    · apply Finset.card_eq_one.mpr
      refine ⟨Fin.last (n+1), ?_⟩
      ext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp [hl]
      · constructor
        · intro hm
          obtain ⟨_, hj, he⟩ := Finset.mem_filter.mp hm
          exact ((hp j hj).ne he).elim
        · intro he
          exact ((Fin.castSucc_lt_last j).ne (Finset.mem_singleton.mp he)).elim

theorem negative_proper_reciprocity {n : ℕ} (x : Fin (n+1) → ℝ) (hz : ∑ i, x i = 0) :
    signedFor properNeg x = (-1 : ℤ)^n * walkSum (fun i => -x i) := by
  have he : signedFor properNeg x = signedFor properPos (fun i => -x i) := by
    unfold signedFor
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hp : properNeg (x ∘ σ) ↔ properPos ((fun i => -x i) ∘ σ) := by
      unfold properNeg properPos
      change (∀ k : Fin (n+1), 0 < k.val → prefixSum (x ∘ σ) k.castSucc < 0) ↔
        ∀ k : Fin (n+1), 0 < k.val → 0 < prefixSum (fun i => -(x ∘ σ) i) k.castSucc
      simp only [prefix_neg, neg_pos]
    by_cases h : properNeg (x ∘ σ)
    · rw [if_pos h, if_pos (hp.mp h)]
    · rw [if_neg h, if_neg (mt hp.mpr h)]
  rw [he, proper_reciprocity _ (by rw [Finset.sum_neg_distrib, hz, neg_zero])]

theorem rev_step (n : ℕ) :
    (Perm.sign (@Fin.revPerm (n+1)) : ℤ) = (-1 : ℤ)^n * (Perm.sign (@Fin.revPerm n) : ℤ) := by
  have hr : insertLast (0 : Fin (n+1)) (@Fin.revPerm n) = Fin.revPerm := by
    apply Equiv.ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [insertLast_last]
    · simp [insertLast_castSucc, Fin.rev_castSucc]
  rw [← hr, sign_insertLast]
  simp

theorem rev_even_odd (q : ℕ) :
    (Perm.sign (@Fin.revPerm (2*q)) : ℤ) = (-1 : ℤ)^q ∧
    (Perm.sign (@Fin.revPerm (2*q+1)) : ℤ) = (-1 : ℤ)^q := by
  induction q with
  | zero =>
    simp [Subsingleton.elim (α := Perm (Fin 0)) _ 1, Subsingleton.elim (α := Perm (Fin 1)) _ 1]
  | succ q ih =>
    rw [Nat.mul_succ]
    have hstep : (Perm.sign (@Fin.revPerm (2*q+2)) : ℤ) = (-1 : ℤ)^(q+1) := by
      rw [rev_step (2*q+1), ih.2, pow_succ (-1 : ℤ) (2*q), pow_mul, pow_succ (-1 : ℤ) q]
      simp [mul_comm]
    refine ⟨hstep, ?_⟩
    rw [rev_step (2*q+2), hstep, pow_add, pow_mul]
    simp

theorem symmetric_primitive {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) (hs : symmetric x)
    (hz : ∑ i, x i = 0) : signedFor properNeg x =
      (-1 : ℤ)^n * (Perm.sign (@Fin.revPerm (n+1)) : ℤ) * (Perm.sign (extremes (n+1)) : ℤ) := by
  rw [negative_proper_reciprocity x hz]
  have he : (fun i => -x i) = x ∘ Fin.revPerm := funext fun i => (hs i).symm
  rw [he, walkSum_relabel, symmetric_signed_count x hx hs, mul_assoc]

theorem one_return_sum {n : ℕ} (x : Fin (n+1) → ℝ) (hz : ∑ i, x i = 0) :
    signedFor (fun y => legal y ∧ (returnTimes y).card = 1) x = signedFor properNeg x := by
  unfold signedFor
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he := one_return_iff (x ∘ σ) ((Equiv.sum_comp σ x).trans hz)
  by_cases h : properNeg (x ∘ σ)
  · rw [if_pos h, if_pos (he.mpr h)]
  · rw [if_neg h, if_neg (mt he.mp h)]

end SignedReturns
