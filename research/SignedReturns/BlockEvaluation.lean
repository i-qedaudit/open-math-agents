import SymmetricSelections
import BlockWalks

namespace SignedReturns

open Equiv SignedBallot
open scoped BigOperators Classical

noncomputable def orientation (n : ℕ) : ℤ := (Perm.sign (extremes n) : ℤ)
def unitCount (n : ℕ) : ℕ := (n+1)/2

theorem orientation_even (q : ℕ) : orientation (2*q) = 1 := sign_extremes_even q
theorem orientation_odd (q : ℕ) : orientation (2*q+1) = (-1 : ℤ)^q := sign_extremes_odd q

def splitWays (m n : ℕ) : ℕ :=
  if m%2 ≤ (m+n)%2 then ((m+n)/2).choose (m/2) else 0

theorem split_orientation (m n : ℕ) (h : m%2 ≤ (m+n)%2) :
    (-1 : ℤ)^(m*n/2) * orientation m * orientation n = orientation (m+n) := by
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' m <;> obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2*a+2*b=2*(a+b) by omega, orientation_even, orientation_even, orientation_even]
    rw [show 2*a*(2*b)/2=2*(a*b) by rw [show 2*a*(2*b)=2*(2*(a*b)) by ring]; omega, pow_mul]
    simp
  · rw [show 2*a+(2*b+1)=2*(a+b)+1 by omega, orientation_even, orientation_odd, orientation_odd]
    rw [show 2*a*(2*b+1)/2=(2*(a*b))+a by rw [show 2*a*(2*b+1)=2*(2*(a*b)+a) by ring]; omega,
      pow_add, pow_mul, pow_add]
    simp
  · rw [show (2*a+1)+2*b=2*(a+b)+1 by omega, orientation_odd, orientation_even, orientation_odd]
    rw [show (2*a+1)*(2*b)/2=2*(a*b)+b by rw [show (2*a+1)*(2*b)=2*(2*(a*b)+b) by ring]; omega,
      pow_add, pow_mul, pow_add]
    simp [mul_comm]
  · omega

theorem evaluates_bridge {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    signedFor bridge x = if symmetric x then orientation n * 1 else 0 := by
  rw [signed_bridge, mul_one]
  by_cases hs : symmetric x
  · rw [if_pos hs, if_pos (symmetric_total x hs), symmetric_signed_count x hx hs]
    rfl
  · rw [if_neg hs]
    by_cases hz : (∑ i, x i)=0
    · rw [if_pos hz, zero_total_classification x hx hz, if_neg hs]
    · rw [if_neg hz]

theorem evaluates_primitive {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : StrictMono x) :
    signedFor primitive x = if symmetric x then orientation n * (-1 : ℤ)^(unitCount n - 1) else 0 := by
  rw [signed_primitive]
  by_cases hs : symmetric x
  · rw [if_pos hs, if_pos (symmetric_total x hs)]
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' n
    · cases q with
      | zero => omega
      | succ q =>
        have he : ∀ y : Fin (2*(q+1)) → ℝ, StrictMono y → symmetric y → signedFor properNeg y = (-1 : ℤ)^q := by
          rw [Nat.mul_succ]
          exact primitive_even q
        rw [he x hx hs, orientation_even, one_mul]
        congr 1
        unfold unitCount
        omega
    · rw [primitive_odd q x hx hs, orientation_odd, show unitCount (2*q+1)-1=q by unfold unitCount; omega]
      simp [← mul_pow]
  · rw [if_neg hs]
    by_cases hz : (∑ i, x i)=0
    · rw [if_pos hz]
      cases n with
      | zero => omega
      | succ n =>
        apply primitive_missing x hz
        by_contra! he
        exact hs ((mirror_iff_closed x hx).mpr he)
    · rw [if_neg hz]

/-- Two conditions supported on symmetric subalphabets combine by choosing opposite pairs. -/
theorem combine {m n : ℕ} (P : (Fin m → ℝ) → Prop) (Q : (Fin n → ℝ) → Prop) (a b : ℤ)
    (hP : ∀ y : Fin m → ℝ, StrictMono y → signedFor P y = if symmetric y then orientation m*a else 0)
    (hQ : ∀ y : Fin n → ℝ, StrictMono y → signedFor Q y = if symmetric y then orientation n*b else 0)
    (x : Fin (m+n) → ℝ) (hx : StrictMono x) :
    signedFor (fun y => P (firstBlock y) ∧ Q (lastBlock y)) x =
      if symmetric x then orientation (m+n) * ((splitWays m n : ℤ)*a*b) else 0 := by
  rw [block_factor]
  simp_rw [hP _ (hx.comp (leftOrder _).strictMono), hQ _ (hx.comp (rightOrder _).strictMono)]
  by_cases hs : symmetric x
  · rw [if_pos hs]
    calc
      _ = ∑ S : Selection m n, (if closed S.val then orientation (m+n)*a*b else 0) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        have hl := restricted_symmetry x hx hs S.val (leftOrder S) (left_range S)
        have hr := restricted_symmetry x hx hs S.valᶜ (rightOrder S) (right_range S)
        by_cases hc : closed S.val
        · have hl' := hl.mpr hc
          have hr' := hr.mpr (closed_compl hc)
          rw [if_pos hc, if_pos hl', if_pos hr', symmetric_shuffle_sign x hx S hl' hr']
          have he := split_orientation m n (closed_sizes _ hc S.property).2.2
          calc
            _ = ((-1 : ℤ)^(m*n/2)*orientation m*orientation n)*a*b := by ring
            _ = _ := by rw [he]
        · rw [if_neg hc, if_neg (mt hl.mp hc), mul_zero, zero_mul]
      _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_const]
        change (closedSelections m n).card • _ = _
        rw [closed_selection_count]
        change (splitWays m n) • _ = _
        rw [nsmul_eq_mul]
        ring
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hl : symmetric (x ∘ leftOrder S)
    · have hr : ¬symmetric (x ∘ rightOrder S) := fun h => hs (whole_symmetric x hx S hl h)
      rw [if_neg hr, mul_zero]
    · rw [if_neg hl, mul_zero, zero_mul]

end SignedReturns
