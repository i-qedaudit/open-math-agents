import A113010Counting

/-! Exact transfer from bounded endpoint discrepancies to the counting error for candidate lengths. -/

namespace A113010Candidates
open Finset

theorem classes_per_base : ∀ a : Fin 9, (classes.filter fun ar => ar.1 = a).card = 2 := by
  decide +kernel

theorem classes_per_length (d : ℕ) : (classes.filter fun ar => ar.1.val = d%9).card = 2 := by
  let a : Fin 9 := ⟨d%9,Nat.mod_lt _ (by decide)⟩
  have h : (classes.filter fun ar => ar.1.val = d%9) = (classes.filter fun ar => ar.1=a) := by
    ext ar
    simp only [mem_filter]
    apply and_congr_right
    intro _
    change ar.1.val = a.val ↔ ar.1 = a
    exact Fin.ext_iff.symm
  rw [h,classes_per_base]

theorem ceilingError_fract (x : ℝ) : ceilingError x = Int.fract (-x) := by
  simp only [ceilingError, Int.fract, Int.floor_neg, Int.cast_neg]
  ring

noncomputable def centered (d : ℕ) (ar : Fin 9 × Fin 18) (c : ℝ) : ℝ :=
  if ar.1.val = d%9 then ceilingError ((phase d c-ar.2.val)/18) - 1/2 else 0

noncomputable def cumulative (X : ℕ) (ar : Fin 9 × Fin 18) (c : ℝ) : ℝ :=
  ∑ d ∈ Icc 10 X, centered d ar c

open scoped Classical in
noncomputable def admissibleCount (X : ℕ) : ℕ :=
  ((Icc 10 X).filter fun d => ∃ s, Candidate d s).card

noncomputable def mainTerm (X : ℕ) : ℝ :=
  ∑ d ∈ Icc 10 X, Real.log 10 / (9*Real.log d)

theorem cell_error (d : ℕ) (hd : 10 ≤ d) :
    ((cells d).card:ℝ) = Real.log 10/(9*Real.log d) +
      ∑ ar ∈ classes, (centered d ar 0 - centered d ar 1) := by
  classical
  let F := classes.filter fun ar => ar.1.val = d%9
  let E := fun (ar : Fin 9 × Fin 18) (c : ℝ) => ceilingError ((phase d c-ar.2.val)/18)
  let W := (phase d 0-phase d 1)/18
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have lpos := Real.log_pos hd'
  have width : phase d 0-phase d 1=Real.log 10/Real.log d := by unfold phase; ring
  have order : phase d 1 ≤ phase d 0 :=
    sub_nonneg.mp (by rw [width]; positivity)
  have cardF : F.card=2 := classes_per_length d
  have expand : (∑ ar ∈ F, (E ar 0 - E ar 1)) = ∑ ar ∈ classes, (centered d ar 0-centered d ar 1) := by
    simp only [F,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ar _
    by_cases test : ar.1.val=d%9 <;> simp [test,centered,E]
  calc
    ((cells d).card:ℝ) = ∑ ar ∈ F, ((indices (phase d 1) (phase d 0) ar.2.val 18).card:ℝ) := by
      simp only [cells,Finset.card_sigma,Nat.cast_sum,F]
    _ = ∑ ar ∈ F, (W + (E ar 0-E ar 1)) := by
      apply Finset.sum_congr rfl
      intro ar _
      rw [indices_card order (by norm_num)]
      dsimp [W,E]
      ring
    _ = Real.log 10/(9*Real.log d) + _ := by
      rw [sum_add_distrib,expand]
      simp only [Finset.sum_const,nsmul_eq_mul,cardF,Nat.cast_ofNat]
      dsimp [W]
      rw [width]
      ring

theorem count_identity (X : ℕ) :
    (admissibleCount X:ℝ)-mainTerm X =
      ∑ ar ∈ classes, (cumulative X ar 0 - cumulative X ar 1) := by
  classical
  have card : (admissibleCount X:ℝ) = ∑ d ∈ Icc 10 X, ((cells d).card:ℝ) := by
    unfold admissibleCount
    rw [Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [cells_card (Finset.mem_Icc.mp hd).1]
  rw [card]
  have step : (∑ d ∈ Icc 10 X, ((cells d).card:ℝ)) =
      ∑ d ∈ Icc 10 X, (Real.log 10/(9*Real.log d) + ∑ ar ∈ classes, (centered d ar 0-centered d ar 1)) :=
    Finset.sum_congr rfl fun d hd => cell_error d (Finset.mem_Icc.mp hd).1
  rw [step,Finset.sum_add_distrib,mainTerm,add_sub_cancel_left,Finset.sum_comm]
  simp only [cumulative,Finset.sum_sub_distrib]

/-- A common bound B for the two centered endpoint sums in each residue class
gives a bound 36B for the total counting error. -/
theorem transfer (X : ℕ) (B : ℝ)
    (hu : ∀ ar ∈ classes, |cumulative X ar 0| ≤ B)
    (hl : ∀ ar ∈ classes, |cumulative X ar 1| ≤ B) :
    |(admissibleCount X:ℝ)-mainTerm X| ≤ 36*B := by
  rw [count_identity]
  calc
    _ ≤ ∑ ar ∈ classes, |cumulative X ar 0 - cumulative X ar 1| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ar ∈ classes, (B+B) := Finset.sum_le_sum fun ar h =>
      (abs_sub _ _).trans (add_le_add (hu ar h) (hl ar h))
    _ = _ := by simp [classes_card]; ring

open scoped Classical in
/-- Number of distinct lengths from 10 to X at which a fixed point occurs. -/
noncomputable def fixedLengthCount (X : ℕ) : ℕ :=
  ((Icc 10 X).filter fun d => ∃ n, OeisA113010.a n=n ∧ decimalLength n=d).card

theorem fixed_le_admissible (X : ℕ) : fixedLengthCount X ≤ admissibleCount X := by
  classical
  apply Finset.card_le_card
  intro d hd
  obtain ⟨hr,n,hn,rfl⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hr,digitSum n,fixed_candidate hn⟩

end A113010Candidates
