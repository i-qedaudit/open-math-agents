import FirstReturn
import UnitTransform

namespace SignedReturns

open Equiv SignedBallot
open scoped BigOperators Classical

theorem zero_returns (N : ℕ) (x : Fin N → ℝ) (hx : StrictMono x) :
    signedFor (exactEvent 0) x = if symmetric x then orientation N * signedUnits (unitCount N) 0 else 0 := by
  cases N with
  | zero =>
    have he : @exactEvent 0 0 = bridge := by
      funext y
      apply propext
      have ht : returnTimes y = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        have := (Finset.mem_filter.mp hk).2.1
        omega
      simp [exactEvent,ht]
    rw [he, evaluates_bridge x hx, show signedUnits (unitCount 0) 0 = 1 by decide]
  | succ n =>
    have he (y : Fin (n+1) → ℝ) : ¬exactEvent 0 y := by
      rintro ⟨⟨_, hz⟩,hc⟩
      have hmem : Fin.last (n+1) ∈ returnTimes y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _, (prefix_full y).trans hz⟩
      exact (Finset.card_pos.mpr ⟨_,hmem⟩).ne' hc
    have ht : signedUnits (unitCount (n+1)) 0 = 0 := by
      have hpos : 0 < unitCount (n+1) := by unfold unitCount; omega
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp [signedUnits,ordered,hj]
    simp [signedFor,he,ht]

theorem positive_first_evaluation {m n : ℕ} (r : ℕ) (hm : 0 < m)
    (ih : ∀ y : Fin n → ℝ, StrictMono y →
      signedFor (exactEvent r) y = if symmetric y then orientation n * signedUnits (unitCount n) r else 0)
    (x : Fin (m+n) → ℝ) (hx : StrictMono x) :
    signedFor (firstEvent r (firstTime n (Fin.last m))) x =
      if symmetric x then orientation (m+n) *
        ((splitWays m n : ℤ) * (-1 : ℤ)^(unitCount m-1) * signedUnits (unitCount n) r) else 0 := by
  have he : firstEvent r (firstTime n (Fin.last m)) =
      (fun y => primitive (firstBlock y : Fin m → ℝ) ∧ exactEvent r (lastBlock y : Fin n → ℝ)) := by
    funext y
    exact propext (first_event_blocks hm y r)
  rw [he]
  apply combine _ _ _ _ (evaluates_primitive hm) ih x hx

theorem first_cut_evaluation {N : ℕ} (r : ℕ)
    (ih : ∀ (n : ℕ) (y : Fin n → ℝ), StrictMono y →
      signedFor (exactEvent r) y = if symmetric y then orientation n * signedUnits (unitCount n) r else 0)
    (k : Fin (N+1)) (x : Fin N → ℝ) (hx : StrictMono x) :
    signedFor (firstEvent r k) x = if symmetric x then orientation N *
      (if 0 < k.val then (splitWays k.val (N-k.val) : ℤ) * (-1 : ℤ)^(unitCount k.val-1) *
        signedUnits (unitCount (N-k.val)) r else 0) else 0 := by
  by_cases hk : 0 < k.val
  · rw [if_pos hk]
    have aux (m n : ℕ) (hN : N=m+n) (hm : 0<m) (ha : k.val=m) (hb : N-k.val=n) :
        signedFor (firstEvent r k) x = if symmetric x then orientation N *
          ((splitWays m n : ℤ)*(-1 : ℤ)^(unitCount m-1)*signedUnits (unitCount n) r) else 0 := by
      subst N
      have he : k=firstTime n (Fin.last m) := Fin.ext ha
      rw [he]
      exact positive_first_evaluation r hm (ih n) x hx
    exact aux k.val (N-k.val) (by omega) hk rfl rfl
  · have he : k=0 := Fin.ext (by change k.val=0; omega)
    subst k
    simp [signedFor,first_zero_impossible]

/-- The signed count of nonpositive zero-total walks having exactly r positive-time returns. -/
theorem exact_evaluation (r N : ℕ) (x : Fin N → ℝ) (hx : StrictMono x) :
    signedFor (exactEvent r) x = if symmetric x then orientation N * signedUnits (unitCount N) r else 0 := by
  induction r generalizing N with
  | zero => exact zero_returns N x hx
  | succ r ih =>
    rw [signed_first_sum]
    simp_rw [first_cut_evaluation r ih _ x hx]
    by_cases hs : symmetric x
    · simp only [hs,if_true,← Finset.mul_sum,scalar_renewal]
    · simp [hs]

theorem exact_formula (r N : ℕ) (x : Fin N → ℝ) (hx : StrictMono x) :
    signedFor (exactEvent r) x = if symmetric x then
      orientation N * (-1 : ℤ)^(unitCount N-r) * (r.factorial : ℤ) *
        ((unitCount N).stirlingSecond r : ℤ) else 0 := by
  rw [exact_evaluation _ _ _ hx, signed_units_value]
  simp [mul_assoc]

/-- Difference of two cardinalities of permutations of 1 through n, with ordinary signs. -/
theorem late_return_formula (n r : ℕ) :
    (lateExactCount n r 1 : ℤ) - lateExactCount n r (-1) =
      orientation n * (-1 : ℤ)^(unitCount n-r) * (r.factorial : ℤ) * ((unitCount n).stirlingSecond r : ℤ) := by
  rw [late_exact_signed]
  have he : signedFor (fun y => legal y ∧ (returnTimes y).card=r) (centered n) =
      signedFor (exactEvent r) (centered n) := by
    unfold signedFor exactEvent bridge
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hz : (∑ i, (centered n ∘ σ) i)=0 := (Equiv.sum_comp σ _).trans (symmetric_total _ (centered_symmetric _))
    by_cases hl : legal (centered n ∘ σ) <;> by_cases hc : (returnTimes (centered n ∘ σ)).card=r <;>
      simp only [hl,hc,hz,and_self,and_false,false_and,if_true,if_false]
  rw [he,exact_formula _ _ _ (centered_strict _),if_pos (centered_symmetric _)]

theorem late_return_even (q r : ℕ) :
    (lateExactCount (2*q) r 1 : ℤ) - lateExactCount (2*q) r (-1) =
      (-1 : ℤ)^(q-r) * (r.factorial : ℤ) * (q.stirlingSecond r : ℤ) := by
  rw [late_return_formula,orientation_even,one_mul,show unitCount (2*q)=q by unfold unitCount; omega]

theorem late_return_odd (q r : ℕ) :
    (lateExactCount (2*q+1) r 1 : ℤ) - lateExactCount (2*q+1) r (-1) =
      (-1 : ℤ)^q * (-1 : ℤ)^(q+1-r) * (r.factorial : ℤ) * ((q+1).stirlingSecond r : ℤ) := by
  rw [late_return_formula,orientation_odd,show unitCount (2*q+1)=q+1 by unfold unitCount; omega]

end SignedReturns
