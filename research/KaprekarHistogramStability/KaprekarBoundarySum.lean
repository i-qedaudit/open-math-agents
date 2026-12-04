import KaprekarBoundaryGeometry

/-! Summing the diagonals gives a parity-dependent closed form for the boundary error. -/
namespace KaprekarBoundarySum
open Finset Polynomial KaprekarImageCodes KaprekarLevelGeometry KaprekarBoundaryFormula
open KaprekarBoundaryGeometry KaprekarLevelFormula KaprekarLevelPolynomial

theorem broad_sum {b : ℕ} (hb : 4≤b) :
    (∑ a∈Icc 1 (half b), ∑ d∈Icc 1 (half b), deficit b a d broad)=
      if rank b=half b then half b*(half b-1)/2 else 0 := by
  let s:=half b
  let S:=Icc 1 s
  have term (d : ℕ) (hd : d∈S) : (∑ a∈S,deficit b a d broad)=
      if rank b=half b then s-d else 0 := by
    rw [sum_congr rfl fun a ha => broad_deficit (by omega : 2≤b) (mem_Icc.mp ha).1
      (mem_Icc.mp ha).2 (mem_Icc.mp hd).2]
    by_cases e : rank b=half b
    · simp only [e,true_and,if_true,Finset.sum_ite_eq']
      split
      · rfl
      · rename_i no
        change d+1∉Icc 1 s at no
        simp only [mem_Icc,not_and] at no
        have := no (by omega); omega
    · simp [e]
  change (∑ a∈S,∑ d∈S,deficit b a d broad)=_
  rw [sum_comm,sum_congr rfl term]
  by_cases e : rank b=half b
  · simp only [e,if_true]
    have bij : (∑ d∈S,(s-d))=∑ j∈range s,j := by
      apply sum_bij (fun d _ => s-d)
      · intro d hm; obtain ⟨_,_⟩ := mem_Icc.mp hm; apply mem_range.mpr; omega
      · intro a ha d hd eq; obtain ⟨_,_⟩ := mem_Icc.mp ha; obtain ⟨_,_⟩ := mem_Icc.mp hd; omega
      · intro j hj; have hj' := mem_range.mp hj
        exact ⟨s-j,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
      · intro d _; rfl
    exact bij.trans (Finset.sum_range_id _)
  · simp [e]

theorem low_sum {b : ℕ} (hb : 4≤b) :
    (∑ a∈Icc 1 (half b),∑ d∈Icc 1 (half b),deficit b a d low)=
      (half b-1)+2*(half b-2) := by
  let s:=half b
  let S:=Icc 1 s
  have term (a : ℕ) (ha : a∈S) : (∑ d∈S,deficit b a d low)=
      (if a<s then 1 else 0)+(if 2≤a ∧ a<s then 2 else 0) := by
    obtain ⟨pa,ah⟩ := mem_Icc.mp ha
    rw [sum_congr rfl fun d hd => low_deficit hb pa ah (mem_Icc.mp hd).1,Finset.sum_add_distrib]
    have eq (d : ℕ) : a=d+1 ↔ d=a-1 := by omega
    simp_rw [eq]
    change (∑ d∈S,if d=a ∧ a<s then 1 else 0)+(∑ d∈S,if d=a-1 ∧ a<s then 2 else 0)=_
    by_cases smaller : a<s
    · simp only [smaller,and_true,if_true,Finset.sum_ite_eq',ha]
      have mem : a-1∈S ↔ 2≤a := by change _∈Icc 1 s ↔ _; rw [mem_Icc]; omega
      simp only [mem]
    · simp [smaller]
  have filter1 : S.filter (·<s)=Ico 1 s := by ext j; simp [S]; omega
  have filter2 : S.filter (fun j => 2≤j ∧ j<s)=Ico 2 s := by ext j; simp [S]; omega
  change (∑ a∈S,∑ d∈S,deficit b a d low)=_
  rw [sum_congr rfl term,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,filter1,filter2]
  simp [Nat.card_Ico,s,mul_comm]

def correction (b : ℕ) : ℤ :=
  (if rank b=half b then (half b*(half b-1)/2:ℕ) else 0:ℕ) -
    (((half b-1)+2*(half b-2):ℕ):ℤ)

theorem total {b : ℕ} (hb : 4≤b) : errorSum b=correction b := by
  simp only [errorSum,Finset.sum_sub_distrib,← Nat.cast_sum,correction,broad_sum hb,low_sum hb]

theorem first_discrepancy {b v : ℕ} (hb : 4≤b) (hv : 2≤v) :
    (levelPoly b v).eval ((v-2:ℕ):ℚ)-(formula b v v:ℚ)=(correction b:ℚ) := by
  rw [boundary (by omega) hv,total hb]

end KaprekarBoundarySum
