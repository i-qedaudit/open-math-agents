import BlockEvaluation
import ReturnStirling

namespace SignedReturns

open scoped BigOperators Classical

theorem splitWays_comm (m n : ℕ) : splitWays m n = splitWays n m := by
  unfold splitWays
  rw [Nat.add_comm n m]
  split_ifs with hm hn hn
  · exact Nat.choose_symm_of_eq_add (by omega)
  · omega
  · omega
  · rfl

theorem sum_even_odd (F : ℕ → ℤ) (q : ℕ) :
    ∑ k ∈ Finset.range (2*q), F k =
      (∑ a ∈ Finset.range q, F (2*a)) + ∑ a ∈ Finset.range q, F (2*a+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Complementary pairs may be selected together, and the middle letter is a further unit. -/
theorem split_transform (N : ℕ) (f : ℕ → ℤ) :
    ∑ k : Fin (N+1), (splitWays k.val (N-k.val) : ℤ)*f (unitCount k.val) = binomSum f (unitCount N) := by
  let F (k : ℕ) : ℤ := if k%2 ≤ N%2 then ((N/2).choose (k/2) : ℤ)*f (unitCount k) else 0
  have he : ∀ k : Fin (N+1), (splitWays k.val (N-k.val) : ℤ)*f (unitCount k.val) = F k.val := by
    intro k
    unfold splitWays F
    rw [show k.val+(N-k.val)=N by omega]
    split_ifs <;> simp
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range]
  obtain ⟨q, hN | hN⟩ := Nat.even_or_odd' N
  · have addOdd : F (2*q+1) = 0 := by simp [F,hN]
    have heven (a : ℕ) : F (2*a) = (q.choose a : ℤ)*f a := by
      simp [F,hN,show unitCount (2*a)=a by unfold unitCount; omega]
    have hodd (a : ℕ) : F (2*a+1) = 0 := by simp [F,hN]
    have hup : (∑ k ∈ Finset.range (2*q+1), F k) = ∑ k ∈ Finset.range (2*(q+1)), F k := by
      rw [Nat.mul_succ, Finset.sum_range_succ F (2*q+1), addOdd, add_zero]
    rw [hN, hup, sum_even_odd, show unitCount (2*q)=q by unfold unitCount; omega]
    simp [heven,hodd,binomSum]
  · have hhalf (j : ℕ) : (2*j+1)/2=j := by omega
    have heven (a : ℕ) : F (2*a) = (q.choose a : ℤ)*f a := by
      simp [F,hN,hhalf,show unitCount (2*a)=a by unfold unitCount; omega]
    have hodd (a : ℕ) : F (2*a+1) = (q.choose a : ℤ)*f (a+1) := by
      simp [F,hN,hhalf,show unitCount (2*a+1)=a+1 by unfold unitCount; omega]
    rw [hN, show 2*q+1+1=2*(q+1) by omega, sum_even_odd,
      show unitCount (2*q+1)=q+1 by unfold unitCount; omega, binom_step]
    simp [heven,hodd,binomSum]

theorem tail_transform (N : ℕ) (f : ℕ → ℤ) :
    ∑ k : Fin (N+1), (splitWays k.val (N-k.val) : ℤ)*f (unitCount (N-k.val)) = binomSum f (unitCount N) := by
  rw [← split_transform]
  conv_rhs => rw [← Equiv.sum_comp (@Fin.revPerm (N+1)) _]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (Fin.revPerm k).val=N-k.val := by change N+1-(k.val+1)=N-k.val; omega
  rw [he, show N-(N-k.val)=k.val by omega, splitWays_comm]

theorem sum_positive (N : ℕ) (f : Fin (N+1) → ℤ) :
    (∑ k : Fin (N+1), if 0 < k.val then f k else 0) + f 0 = ∑ k, f k := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ f]
  simp [add_comm]

theorem nonempty_split (N r : ℕ) :
    (∑ k : Fin (N+1), if 0 < k.val then
      (splitWays k.val (N-k.val) : ℤ)*ordered (unitCount (N-k.val)) r else 0) = ordered (unitCount N) (r+1) := by
  let f (k : Fin (N+1)) : ℤ := (splitWays k.val (N-k.val) : ℤ)*ordered (unitCount (N-k.val)) r
  have he := sum_positive N f
  have h0 : f 0 = ordered (unitCount N) r := by simp [f,splitWays]
  have ht : ∑ k, f k = _ := tail_transform N (fun j => ordered j r)
  rw [h0, ht, binom_ordered] at he
  exact add_right_cancel he

/-- First-return renewal after including the ordinary signs of both subalphabets. -/
theorem scalar_renewal (N r : ℕ) :
    (∑ k : Fin (N+1), if 0 < k.val then
      (splitWays k.val (N-k.val) : ℤ) * (-1 : ℤ)^(unitCount k.val-1) *
        signedUnits (unitCount (N-k.val)) r else 0) = signedUnits (unitCount N) (r+1) := by
  unfold signedUnits
  rw [← nonempty_split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : 0 < k.val
  · rw [if_pos hk, if_pos hk]
    by_cases hp : k.val%2 ≤ (k.val+(N-k.val))%2
    · have hex : unitCount N + (r+1) = ((unitCount k.val-1)+(unitCount (N-k.val)+r))+2 := by
        unfold unitCount
        omega
      have hsign : (-1 : ℤ)^(unitCount N+(r+1)) =
          (-1 : ℤ)^(unitCount k.val-1) * (-1 : ℤ)^(unitCount (N-k.val)+r) := by
        rw [hex, pow_add, pow_add]
        ring
      rw [hsign]
      ring
    · simp [splitWays,hp]
  · simp [hk]

end SignedReturns
