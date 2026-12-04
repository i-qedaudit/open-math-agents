import LiftRegular

/-! A base-thirteen counterexample to the two proposed extensions of Theorems 13 and 14. -/
namespace FixedCounter
open LiftBags LiftRegular KaprekarDigits

/-- The two cumulative digit counts from Definition 5 of Kay and Downes-Ward. -/
def inequality (b n : ℕ) := ∀ i j : Fin b, i < j →
  ((Nat.digits b n).countP (fun d => decide (d ≤ i.val))) ≠
    ((Nat.digits b n).countP (fun d => decide (j.val ≤ d)))

def example13 : ℕ := 41463947732665589684233968

/-- The word CBA98765320CBA976543211, listed least significant digit first. -/
def word13 : List ℕ := [1,1,2,3,4,5,6,7,9,10,11,12,0,2,3,5,6,7,8,9,10,11,12]

theorem digits13 : Nat.digits 13 example13 = word13 := by
  have value : example13 = Nat.ofDigits 13 word13 := by decide
  rw [value]
  apply Nat.digits_ofDigits _ (by decide)
  · decide
  · intro _
    change 12 ≠ 0
    decide

theorem fixed13 : step 13 example13 = example13 := by
  let s : List ℕ := [0,1,1,2,2,3,3,4,5,5,6,6,7,7,8,9,9,10,10,11,11,12,12]
  have ordered : s.Pairwise (· ≤ ·) := by decide
  have perm : word13.Perm s := Multiset.coe_eq_coe.mp (by decide)
  have eqn : sortedDigits 13 example13=s := by
    rw [sortedDigits,digits13]
    apply List.Perm.eq_of_pairwise' _ ordered
    · exact (List.mergeSort_perm _ _).trans perm
    · simpa using (List.pairwise_mergeSort (le:=fun c d : ℕ => decide (c≤d))
        (by simp only [decide_eq_true_eq]; omega)
        (by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) word13)
  rw [step,eqn]
  decide

private def core13 : Bag := bag [1,1,2,2,3,3,4,5,5,6,6,7,7,8,9,9,10,10,11,11,12]

theorem primitive13 : primitiveProper 13 example13 := by
  refine ⟨core13, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro d hd
    have h : d ∈ core13 := (Multiset.mem_sort _).mp hd
    simp [core13,bag] at h
    omega
  · intro j hj hj'
    change j ≤ 12 at hj'
    interval_cases j <;> decide
  · intro q divides
    have h := divides 12 (by decide) (by decide)
    have ct : core13.count (12:ℤ) = 1 := by decide
    exact Nat.eq_one_of_dvd_one (by simpa only [Nat.cast_ofNat,ct] using h)
  · rw [KaprekarNatural.digits,digits13]
    decide

theorem collision13 :
    (Nat.digits 13 example13).countP (fun d => decide (d ≤ 4))=8 ∧
    (Nat.digits 13 example13).countP (fun d => decide (9 ≤ d))=8 := by
  rw [digits13]
  decide

theorem violates13 : ¬ inequality 13 example13 := by
  intro h
  have no := h ⟨4,by decide⟩ ⟨9,by decide⟩ (by decide)
  exact no (collision13.1.trans collision13.2.symm)

theorem counterexample : 13 % 4 = 1 ∧ step 13 example13=example13 ∧
    primitiveProper 13 example13 ∧ ¬ inequality 13 example13 ∧
    (Nat.digits 13 example13).length=23 ∧ 23 < 2*13-1 := by
  exact ⟨by decide,fixed13,primitive13,violates13,by rw [digits13]; decide,by decide⟩

end FixedCounter
