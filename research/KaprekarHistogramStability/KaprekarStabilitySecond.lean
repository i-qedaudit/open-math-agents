import KaprekarStabilityPenultimate
import KaprekarStabilityEvaluation

/-! The next boundary discrepancy for multiplicities at least five. -/
namespace KaprekarStabilitySecond
open Finset Polynomial KaprekarMomentTerms KaprekarMomentWindows KaprekarLevelGeometry KaprekarImageCodes
open KaprekarLevelWindows KaprekarLevelPolynomial KaprekarLevelFormula KaprekarBoundaryFormula
open KaprekarBoundaryWidth KaprekarStabilityPenultimate

def edge (b a d : ℕ) (c : Term) : ℤ :=
  if enabled b a d c then (axes b a d c:ℤ)*edgeWeight (free b a d c) else 0

def familyError (b a d : ℕ) : ℤ :=
  edge b a d broad + (deficit b a d low-edge b a d low) + (deficit b a d high-edge b a d high) +
    (edge b a d both-2*deficit b a d both)

def secondError (b : ℕ) : ℤ :=
  ∑ a∈Icc 1 (half b), ∑ d∈Icc 1 (half b), familyError b a d

theorem edge_window (b a d : ℕ) (c : Term) {n : ℕ} (hn : 2≤n) :
    (windowPoly b a d c (n+3)).eval (n:ℚ)-(windowCount b a d n c (n+3):ℚ)=(edge b a d c:ℚ) := by
  by_cases ok : enabled b a d c
  · rw [windowPoly,windowCount,edge,if_pos ok,if_pos ok,if_pos ok,second_omission _ _ _ hn]
    push_cast; rfl
  · simp [windowPoly,windowCount,edge,ok]

theorem second_family (b a d : ℕ) {n : ℕ} (hn : 2≤n) :
    (familyPoly b a d (n+3)).eval (n:ℚ)-(family b a d n (n+3):ℚ)=(familyError b a d:ℚ) := by
  have prior (c : Term) :
      (windowPoly b a d c (n+2)).eval (n:ℚ)-(windowCount b a d n c (n+2):ℚ)=(deficit b a d c:ℚ) := by
    simpa using window_defect (show 2≤n+2 by omega) b a d c
  have clean := window_eval (n:=n) (v:=n+1) le_rfl b a d both
  have base := edge_window b a d broad hn
  have lo := edge_window b a d low hn
  have hi := edge_window b a d high hn
  have bo := edge_window b a d both hn
  have plo := prior low
  have phi := prior high
  have pbo := prior both
  simp only [familyPoly,family,combine,familyError,eval_add,eval_sub,Int.cast_add,Int.cast_mul,
    Int.cast_sub,Int.cast_ofNat,Int.cast_natCast,show n+3-1=n+2 by omega,show n+3-2=n+1 by omega]
  linarith

theorem second_discrepancy (b : ℕ) {v : ℕ} (hv : 5≤v) :
    atWidth b v (v-1)-(formula b (v-1) v:ℚ)=(secondError b:ℚ) := by
  obtain ⟨n,rfl⟩ : ∃ n,v=n+3 := ⟨v-3,by omega⟩
  rw [atWidth,show n+3-1=n+2 by omega,Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right]
  rw [levelPoly,formula,if_pos (show 1≤n+2 by omega),if_pos (show 2≤n+2 by omega),Nat.add_sub_cancel]
  simp only [eval_add,eval_C,eval_finsetSum,Nat.cast_add,Int.cast_add,Int.cast_natCast,Int.cast_sum,
    secondError,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro d _
  exact second_family _ _ _ (by omega)

end KaprekarStabilitySecond
