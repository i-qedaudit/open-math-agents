import FiveIndex

/-! An explicit cycle of every positive period in fixed base five. -/
namespace FivePeriods
open FiveIndex

private def power (i : ℕ) : ℕ := 2^(i+1)
/-- The first h+1 states of the explicit cycle. -/
def stage (h i : ℕ) : Index := ⟨power i,power i,4*power h+1-3*power i⟩

private theorem power_zero : power 0=2 := rfl
private theorem power_succ (i : ℕ) : power (i+1)=2*power i := pow_succ' _ _
private theorem power_mono {i j : ℕ} (h : i≤j) : power i≤power j :=
  Nat.pow_le_pow_right (by decide) (by omega)
private theorem power_ge (i : ℕ) : 2≤power i := power_mono (i:=0) (by omega)

private theorem first_case {a b c : ℕ} (ca : c<a) (cb : c<b) :
    successor ⟨a,b,c⟩=⟨2*c,2*(a-c),b-c⟩ := by simp [successor,ca,cb]

private theorem fourth_case {a b c : ℕ} (ac : a≤c) (bc : b≤c) (small : c<a+b) :
    successor ⟨a,b,c⟩=⟨2*a+b-c,2*(c-a),c-b⟩ := by
  simp [successor,not_lt.mpr ac,not_lt.mpr bc,small]

private theorem sixth_case {a b c : ℕ} (large : 2*a+b≤c) :
    successor ⟨a,b,c⟩=⟨2*a,2*b,c-2*a-b⟩ := by
  simp [successor,show ¬c<a by omega,show ¬c<b by omega,show ¬c<a+b by omega,not_lt.mpr large]

private theorem stage_forward {h i : ℕ} (lt : i<h) : successor (stage h i)=stage h (i+1) := by
  have le : 2*power i≤power h := (power_succ i) ▸ (power_mono (i:=i+1) (by omega))
  have pos := power_ge i
  change successor ⟨power i,power i,4*power h+1-3*power i⟩=_
  rw [sixth_case (by omega)]
  apply Index.ext <;> simp only [stage,power_succ]
  omega

private theorem first_stages {h i : ℕ} (le : i≤h) :
    successor^[i] (stage h 0)=stage h i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih (by omega),stage_forward (by omega)]

private theorem last_turns (h : ℕ) :
    successor (stage h h)=⟨2*power h-1,2,1⟩ ∧
    successor ⟨2*power h-1,2,1⟩=⟨2,4*power h-4,1⟩ ∧
    successor ⟨2,4*power h-4,1⟩=stage h 0 := by
  have bound := power_ge h
  have center : stage h h=⟨power h,power h,power h+1⟩ := by
    apply Index.ext <;> simp only [stage]
    omega
  refine ⟨?_,?_,?_⟩
  · rw [center,fourth_case (by omega) (by omega) (by omega)]
    apply Index.ext <;> dsimp only <;> omega
  · rw [first_case (by omega) (by omega)]
    apply Index.ext <;> dsimp only
    omega
  · rw [first_case (by omega) (by omega)]
    apply Index.ext <;> simp only [stage,power_zero]
    omega

theorem family (h : ℕ) : good (stage h 0) ∧ mass (stage h 0)+2=2^(h+3)+3 ∧
    Function.minimalPeriod successor (stage h 0)=h+3 := by
  have bound := power_ge h
  have pow4 : 2^(h+3)=4*power h := by
    change (2:ℕ)^((h+1)+1+1)=4*2^(h+1)
    rw [pow_succ' 2 ((h+1)+1),pow_succ' 2 (h+1)]
    omega
  have first := first_stages (le_refl h)
  obtain ⟨s₁,s₂,s₃⟩ := last_turns h
  have a₁ : successor^[h+1] (stage h 0)=⟨2*power h-1,2,1⟩ := by rw [Function.iterate_succ_apply',first,s₁]
  have a₂ : successor^[h+2] (stage h 0)=⟨2,4*power h-4,1⟩ := by rw [Function.iterate_succ_apply',a₁,s₂]
  have ret : Function.IsPeriodicPt successor (h+3) (stage h 0) := by
    change successor^[h+2+1] (stage h 0)=stage h 0
    rw [Function.iterate_succ_apply',a₂,s₃]
  refine ⟨?_,?_,?_⟩
  · simp [stage,good,power_zero]
    omega
  · simp only [stage,mass,power_zero,pow4]
    omega
  · apply Nat.le_antisymm (ret.minimalPeriod_le (by omega))
    by_contra! small
    let k := Function.minimalPeriod successor (stage h 0)
    have pos : 0<k := ret.minimalPeriod_pos (by omega)
    have hk : successor^[k] (stage h 0)=stage h 0 := Function.isPeriodicPt_minimalPeriod _ _
    change k<h+3 at small
    by_cases le : k≤h
    · rw [first_stages le] at hk
      have a := congrArg Index.a hk
      have more := power_mono (i:=1) (j:=k) (by omega)
      change power k=2 at a
      change 4≤power k at more
      omega
    · have cases : k=h+1 ∨ k=h+2 := by omega
      rcases cases with eq|eq
      · rw [eq,a₁] at hk
        have c := congrArg Index.c hk
        change 1=4*power h+1-3*2 at c
        omega
      · rw [eq,a₂] at hk
        have c := congrArg Index.c hk
        change 1=4*power h+1-3*2 at c
        omega

private theorem period_one : Function.minimalPeriod successor ⟨2,2,1⟩=1 := by
  have h : Function.IsPeriodicPt successor 1 ⟨2,2,1⟩ := by decide +kernel
  exact Nat.le_antisymm (h.minimalPeriod_le (by decide)) (h.minimalPeriod_pos (by decide))

private theorem period_two : Function.minimalPeriod successor ⟨2,4,5⟩=2 := by
  have h : Function.IsPeriodicPt successor 2 ⟨2,4,5⟩ := by decide +kernel
  apply Nat.le_antisymm (h.minimalPeriod_le (by decide))
  have pos := h.minimalPeriod_pos (by decide)
  by_contra! small
  have e : Function.minimalPeriod successor ⟨2,4,5⟩=1 := by omega
  have ret := Function.isPeriodicPt_minimalPeriod successor (Index.mk 2 4 5)
  rw [e] at ret
  exact (by decide +kernel : ¬Function.IsPeriodicPt successor 1 ⟨2,4,5⟩) ret

/-- Every positive period occurs among the paper's odd-width primitive indices. -/
theorem all_periods {k : ℕ} (hk : 0<k) : ∃ x, good x ∧ Function.minimalPeriod successor x=k := by
  by_cases small : k<3
  · interval_cases k
    · exact ⟨⟨2,2,1⟩,by norm_num [good],period_one⟩
    · exact ⟨⟨2,4,5⟩,by norm_num [good],period_two⟩
  · have e : k=(k-3)+3 := by omega
    exact ⟨stage (k-3) 0,(family (k-3)).1,(family (k-3)).2.2.trans e.symm⟩

end FivePeriods
