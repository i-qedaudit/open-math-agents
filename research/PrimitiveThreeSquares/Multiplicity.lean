import research.PrimitiveThreeSquares.Census
import Mathlib

/-! The integer-root interval histogram for any prescribed positive multiplicity. -/

namespace ThreeSquareMultiplicity
open ThreeSquareRanges

def hasCount (k n : ℕ) : Prop := 0<n ∧ (OMA.S_oeis_a223734.reps n).encard=(k:ℕ∞)

noncomputable def census (k L U : ℕ) : ℕ := {n : ℕ | L≤n ∧ n≤U ∧ hasCount k n}.ncard

def matchingTerms (k L U R : ℕ) : List ℕ :=
  let a := windowArray L U R
  (List.range' L (U+1-L)).filter fun n ↦ a[n-L]?.getD 0 == k

theorem census_eq (k L U R : ℕ) (large : 0<L) (order : L≤U) (cap : U<(R+1)^2) :
    census k L U=(matchingTerms k L U R).length := by
  have s : {n : ℕ | L≤n ∧ n≤U ∧ hasCount k n} = ↑(matchingTerms k L U R).toFinset := by
    ext n
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset,matchingTerms,
      List.mem_filter,List.mem_range'_1,beq_iff_eq]
    by_cases inside : L≤n ∧ n≤U
    · obtain ⟨lo,hi⟩ := inside
      have hn : 0<n := by omega
      have h' : n<L+(U+1-L) := by omega
      have count := reps_count U R n hi cap
      change ((OMA.S_oeis_a223734.reps n).encard) = _ at count
      simp [lo,hi,h',hasCount,hn,count,window_at L U R n lo hi]
    · constructor
      · rintro ⟨a,b,_⟩; exact (inside ⟨a,b⟩).elim
      · rintro ⟨⟨a,b⟩,_⟩; exact (inside ⟨a,by omega⟩).elim
  unfold census
  rw [s,Set.ncard_coe_finset]
  unfold matchingTerms
  exact List.toFinset_card_of_nodup ((List.nodup_range' 1).filter _)

theorem join_census (k L M U : ℕ) (h₁ : L≤M+1) (h₂ : M≤U) :
    census k L U=census k L M+census k (M+1) U := by
  let a := {n : ℕ | L≤n ∧ n≤M ∧ hasCount k n}
  let b := {n : ℕ | M+1≤n ∧ n≤U ∧ hasCount k n}
  have eq : {n : ℕ | L≤n ∧ n≤U ∧ hasCount k n}=a∪b := by
    ext n
    change (L≤n ∧ n≤U ∧ hasCount k n) ↔ (L≤n ∧ n≤M ∧ hasCount k n) ∨ (M+1≤n ∧ n≤U ∧ hasCount k n)
    by_cases t : hasCount k n
    · simp only [t,and_true]; omega
    · simp [t]
  have dis : Disjoint a b := Set.disjoint_left.mpr fun n ha hb ↦ by
    change L≤n ∧ n≤M ∧ hasCount k n at ha
    change M+1≤n ∧ n≤U ∧ hasCount k n at hb
    omega
  have fa : a.Finite := (Set.finite_le_nat M).subset fun _ h ↦ h.2.1
  have fb : b.Finite := (Set.finite_le_nat U).subset fun _ h ↦ h.2.1
  unfold census
  rw [eq]
  exact Set.ncard_union_eq dis fa fb

/-- Check a small interval using its computed count. -/
theorem certify (k L U R v : ℕ) (hl : 0 < L) (ho : L ≤ U) (hr : U < (R+1)^2)
    (checked : (matchingTerms k L U R).length=v) : census k L U=v :=
  (census_eq k L U R hl ho hr).trans checked

theorem combine (k L M U a b : ℕ) (hl : L ≤ M+1) (hu : M ≤ U)
    (left : census k L M=a) (right : census k (M+1) U=b) : census k L U=a+b :=
  (join_census k L M U hl hu).trans (congrArg₂ Nat.add left right)


end ThreeSquareMultiplicity
