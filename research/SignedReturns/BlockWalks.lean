import BlockPermutations
import ExcursionParity

namespace SignedReturns

open Equiv SignedBallot
open scoped BigOperators Classical

def firstBlock {m n : ℕ} (y : Fin (m+n) → ℝ) (i : Fin m) : ℝ := y (i.castAdd n)
def lastBlock {m n : ℕ} (y : Fin (m+n) → ℝ) (i : Fin n) : ℝ := y (i.natAdd m)

def firstTime {m : ℕ} (n : ℕ) (k : Fin (m+1)) : Fin (m+n+1) := ⟨k.val, by omega⟩
def lastTime (m : ℕ) {n : ℕ} (k : Fin (n+1)) : Fin (m+n+1) := ⟨m+k.val, by omega⟩

theorem firstTime_prefix {m n : ℕ} (y : Fin (m+n) → ℝ) (k : Fin (m+1)) :
    prefixSum y (firstTime n k) = prefixSum (firstBlock y) k := by
  unfold prefixSum
  rw [Fin.sum_univ_add]
  have z (i : Fin n) : ¬m+i.val < k.val := by omega
  simp only [firstTime, firstBlock, Fin.val_castAdd, Fin.val_natAdd, z, if_false,
    Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < k.val <;> simp only [h, if_true, if_false]

theorem lastTime_prefix {m n : ℕ} (y : Fin (m+n) → ℝ) (k : Fin (n+1)) :
    prefixSum y (lastTime m k) = (∑ i, firstBlock y i) + prefixSum (lastBlock y) k := by
  unfold prefixSum
  rw [Fin.sum_univ_add]
  have h (i : Fin m) : i.val < m+k.val := by omega
  simp only [lastTime, firstBlock, lastBlock, Fin.val_castAdd, Fin.val_natAdd, h, if_true,
    Nat.add_lt_add_iff_left]

theorem block_legal {m n : ℕ} (y : Fin (m+n) → ℝ) (hz : (∑ i : Fin m, firstBlock y i) = 0) :
    legal y ↔ legal (firstBlock y : Fin m → ℝ) ∧ legal (lastBlock y : Fin n → ℝ) := by
  constructor
  · intro hy
    constructor
    · intro k
      rw [← firstTime_prefix]
      exact hy (firstTime n k)
    · intro k
      have hh := hy (lastTime m k)
      rwa [lastTime_prefix, hz, zero_add] at hh
  · rintro ⟨ha, hb⟩ k
    by_cases hk : k.val ≤ m
    · let j : Fin (m+1) := ⟨k.val, by omega⟩
      have he : k = firstTime n j := Fin.ext rfl
      rw [he, firstTime_prefix]
      exact ha j
    · let j : Fin (n+1) := ⟨k.val-m, by omega⟩
      have he : k = lastTime m j := by apply Fin.ext; change k.val=m+(k.val-m); omega
      rw [he, lastTime_prefix, hz, zero_add]
      exact hb j

theorem block_factor {m n : ℕ} (P : (Fin m → ℝ) → Prop) (Q : (Fin n → ℝ) → Prop)
    (x : Fin (m+n) → ℝ) :
    signedFor (fun y => P (firstBlock y) ∧ Q (lastBlock y)) x =
      ∑ S : Selection m n, (Perm.sign (shuffle S) : ℤ) *
        signedFor P (x ∘ leftOrder S) * signedFor Q (x ∘ rightOrder S) := by
  rw [signedFor, sum_by_block]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold signedFor
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hl : firstBlock (x ∘ blockPerm S π τ) = (x ∘ leftOrder S) ∘ π := by
    funext i
    simp only [firstBlock, Function.comp_apply, block_left]
  have hr : lastBlock (x ∘ blockPerm S π τ) = (x ∘ rightOrder S) ∘ τ := by
    funext i
    simp only [lastBlock, Function.comp_apply, block_right]
  rw [hl, hr]
  by_cases ha : P ((x ∘ leftOrder S) ∘ π) <;> by_cases hb : Q ((x ∘ rightOrder S) ∘ τ) <;>
    simp only [ha, hb, and_self, false_and, and_false, if_true, if_false, block_sign, mul_zero, zero_mul]

def bridge {n : ℕ} (y : Fin n → ℝ) : Prop := legal y ∧ (∑ i, y i) = 0

def primitive {n : ℕ} (y : Fin n → ℝ) : Prop := properNeg y ∧ (∑ i, y i) = 0

theorem signed_bridge {n : ℕ} (x : Fin n → ℝ) :
    signedFor bridge x = if (∑ i, x i) = 0 then walkSum x else 0 := by
  unfold signedFor bridge walkSum
  simp only [Function.comp_apply, Equiv.sum_comp]
  by_cases h : (∑ i, x i) = 0 <;> simp [h]

theorem signed_primitive {n : ℕ} (x : Fin n → ℝ) :
    signedFor primitive x = if (∑ i, x i) = 0 then signedFor properNeg x else 0 := by
  unfold signedFor primitive
  simp only [Function.comp_apply, Equiv.sum_comp]
  by_cases h : (∑ i, x i) = 0 <;> simp [h]

/-- The actual prefix event with one specified zero and a final total of zero. -/
theorem bridge_pin_iff {m n : ℕ} (y : Fin (m+n) → ℝ) :
    (bridge y ∧ prefixSum y (firstTime n (Fin.last m)) = 0) ↔
    bridge (firstBlock y : Fin m → ℝ) ∧ bridge (lastBlock y : Fin n → ℝ) := by
  rw [firstTime_prefix, prefix_full]
  simp only [bridge]
  rw [Fin.sum_univ_add]
  change (legal y ∧ (∑ i : Fin m, firstBlock y i) + (∑ j : Fin n, lastBlock y j) = 0) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨hy, ht⟩, ha⟩
    obtain ⟨hl, hr⟩ := (block_legal y ha).mp hy
    exact ⟨⟨hl, ha⟩, hr, by rwa [ha, zero_add] at ht⟩
  · rintro ⟨⟨hl, ha⟩, hr, hb⟩
    exact ⟨⟨(block_legal y ha).mpr ⟨hl,hr⟩, by rw [ha, hb, zero_add]⟩, ha⟩

end SignedReturns
