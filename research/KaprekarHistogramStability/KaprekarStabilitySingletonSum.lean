import KaprekarStabilitySingleton

/-! Counting the singleton windows leaves one exceptional base. -/
namespace KaprekarStabilitySingletonSum
open Finset KaprekarImageCodes KaprekarLevelGeometry KaprekarBoundaryWidth KaprekarLevelFormula
open KaprekarStabilitySingleton KaprekarStabilityEvaluation

def diagonal (a d k i : ℕ) : ℤ := if a=d+i ∧ a<k then 1 else 0

theorem sum_diagonal (s k i : ℕ) :
    (∑ a∈Icc 1 s, ∑ d∈Icc 1 s,diagonal a d k i)=((min (s+1) k-(i+1):ℕ):ℤ) := by
  let S:=Icc 1 s
  have sum_one (d : ℕ) : (∑ a∈S,diagonal a d k i)=if d+i∈S ∧ d+i<k then 1 else 0 := by
    have eq (a : ℕ) : (a=d+i ∧ a<k) ↔ (a=d+i ∧ d+i<k) := by omega
    simp only [diagonal,eq]
    by_cases fit : d+i<k <;> simp [fit]
  have filter : S.filter (fun d => d+i∈S ∧ d+i<k)=Ico 1 (min (s+1) k-i) := by
    ext d; simp [S]; omega
  change (∑ a∈S,∑ d∈S,diagonal a d k i)=_
  rw [sum_comm]
  simp_rw [sum_one]
  rw [← Finset.sum_filter,filter,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
  congr 1

def singletonCorrection (b : ℕ) : ℤ := if rank b=half b then 1 else 3-(half b:ℤ)

theorem singleton_total {b : ℕ} (hb : 4≤b) : singleError b=singletonCorrection b := by
  let s:=half b
  let S:=Icc 1 s
  have toInt (p : Prop) [Decidable p] : ((if p then 1 else 0:ℕ):ℤ)=if p then 1 else 0 := by
    split <;> rfl
  have each (a : ℕ) (ha : a∈S) (d : ℕ) (hd : d∈S) :
      (marker b a d broad:ℤ)-marker b a d low-marker b a d high+marker b a d both=
      (if rank b=half b then diagonal a d (s+1) 1 else 0)-
        (diagonal a d s 0+diagonal a d s 1)+diagonal a d (rank b) 0 := by
    obtain ⟨pa,ah⟩:=mem_Icc.mp ha
    obtain ⟨pd,dh⟩:=mem_Icc.mp hd
    have small : a<s+1 := by omega
    rw [broad_mark (by omega) pa ah dh,low_mark hb pa ah pd,high_mark (by omega) pa,both_mark]
    simp only [Nat.cast_add,toInt,Nat.cast_zero,sub_zero,diagonal,Nat.add_zero,small,and_true]
    by_cases e : rank b=half b <;> simp [e,s]
  unfold singleError
  rw [sum_congr rfl fun a ha => sum_congr rfl (each a ha)]
  have two : 2≤ s := by dsimp [s,half]; omega
  have rlo : s≤rank b := by unfold s half rank; omega
  have rhi : rank b≤ s+1 := by unfold s half rank; omega
  have diag (k i : ℕ) : (∑ a∈S,∑ d∈S,diagonal a d k i)=((min (s+1) k-(i+1):ℕ):ℤ) :=
    sum_diagonal s k i
  by_cases e : rank b=half b
  · simp only [singletonCorrection,if_pos e,Finset.sum_add_distrib,Finset.sum_sub_distrib,diag]
    have eq : rank b=s := e
    rw [eq]
    omega
  · simp only [singletonCorrection,if_neg e,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const_zero,diag]
    have eq : rank b=s+1 := by change rank b≠s at e; omega
    rw [eq]
    change _=3-(s:ℤ)
    omega

theorem singleton_agreement {b : ℕ} (hb : 4≤b) :
    atWidth b 1 1=(formula b 1 1:ℚ) ↔ b=7 := by
  rw [← sub_eq_zero,first_width,singleton_total hb,Int.cast_eq_zero]
  unfold singletonCorrection rank half
  split <;> omega

theorem threshold {b t : ℕ} (hb : 4≤b) :
    agreesFrom b 1 t ↔ (if b=7 then 1 else 2)≤t := by
  by_cases seven : b=7
  · subst b
    simp only [if_true]
    constructor
    · intro h; by_contra! early
      have eq := h 0 (by omega)
      rw [eval_width] at eq
      exact (by decide +kernel : evaluated 7 1 ((0:ℚ)-2)≠(formula 7 0 1:ℚ)) eq
    · intro fit m hm
      by_cases one : m=1
      · subst m; exact (singleton_agreement hb).mpr rfl
      · exact stable _ (by decide) (by omega)
  · rw [if_neg seven]
    constructor
    · intro h; by_contra! early
      exact seven ((singleton_agreement hb).mp (h 1 (by omega)))
    · intro fit m hm
      exact stable _ (by decide) (by omega)

end KaprekarStabilitySingletonSum
