import PoleBlockSum
import PoleBlockInertia
import PoleBlockQuantile

/-! A uniform index bound for a finite chain of K adjacent, variable-potential blocks. -/
namespace PoleJacobiBracketing
open PoleBlockInertia PoleBlockQuantile PoleCountingBlocks Finset Module

private def coordinate {k l : ℕ} (a : Fin k) (j : Fin l) :
    (Fin k → Fin l → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj j : (Fin l → ℝ) →ₗ[ℝ] ℝ).comp
    (LinearMap.proj a : (Fin k → Fin l → ℝ) →ₗ[ℝ] (Fin l → ℝ))

noncomputable def separated (k l : ℕ) (d : ℕ → ℝ) :=
  PoleBlockSum.apart (fun a : Fin k => form (fun j : Fin l => d (a.val*l+j.val)))

noncomputable def links (k l : ℕ) [NeZero l] : QuadraticForm ℝ (Fin k → Fin l → ℝ) :=
  ∑ a : Fin k, if h : 0 < a.val then
    (2:ℝ) • QuadraticMap.linMulLin
      (coordinate (⟨a.val-1,by omega⟩ : Fin k) (⟨l-1,by have := NeZero.pos l; omega⟩ : Fin l))
      (coordinate a 0)
    else 0

noncomputable def chain (k l : ℕ) [NeZero l] (d : ℕ → ℝ) := separated k l d + links k l

private def starts (k l : ℕ) [NeZero l] : (Fin k → Fin l → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi (fun a => coordinate a 0)

theorem cut_error (k l : ℕ) [NeZero l] (d : ℕ → ℝ) :
    |(sigNeg (chain k l d):ℝ) - sigNeg (separated k l d)| ≤ k := by
  let m := starts k l
  have same : ∀ x∈m.ker, (chain k l d) x = separated k l d x := by
    intro x hx
    have vanish (a : Fin k) : x a 0 = 0 := congrFun (LinearMap.mem_ker.mp hx) a
    have z : links k l x = 0 := by
      rw [links,_root_.sum_apply]
      apply sum_eq_zero
      intro a _
      split_ifs <;> simp [QuadraticMap.linMulLin_apply,coordinate,vanish]
    simpa [chain] using z
  have codim : finrank ℝ (Fin k → Fin l → ℝ)-finrank ℝ m.ker ≤ k := by
    have size := m.finrank_range_add_finrank_ker
    have cap := m.range.finrank_le
    have dim : finrank ℝ (Fin k → ℝ) = k := by simp
    omega
  have left := PoleInertiaBounds.cut _ _ _ same
  have right := PoleInertiaBounds.cut_reverse _ _ _ same
  have hl : sigNeg (chain k l d) ≤ sigNeg (separated k l d)+k := by omega
  have hr : sigNeg (separated k l d) ≤ sigNeg (chain k l d)+k := by omega
  rw [abs_le]
  constructor <;> linarith [show (sigNeg (chain k l d):ℝ) ≤ (sigNeg (separated k l d):ℝ)+k by exact_mod_cast hl,
    show (sigNeg (separated k l d):ℝ) ≤ (sigNeg (chain k l d):ℝ)+k by exact_mod_cast hr]

private theorem uniform_error (l : ℕ) [NeZero l] (v : ℝ) :
    |(sigNeg (form (fun _ : Fin l => v)):ℝ) - l*fraction v| ≤ 1 := by
  rw [inertia]
  exact error l v

theorem approximation (k l : ℕ) [NeZero l] {d : ℕ → ℝ} (inc : Monotone d) :
    |(sigNeg (chain k l d):ℝ) - inside k l (fun j => fraction (d j))| ≤ l+2*(k:ℝ) := by
  let index (a : ℕ) : ℝ := sigNeg (form (fun j : Fin l => d (a*l+j.val)))
  have dec : Antitone (fun j => fraction (d j)) := descending.comp_monotone inc
  have lower (a : ℕ) (_ : a < k) : (l:ℝ)*fraction (d ((a+1)*l))-1 ≤ index a := by
    have order := PoleBlockInertia.order (d:=fun j : Fin l => d (a*l+j.val))
      (e:=fun _ => d ((a+1)*l)) (fun j => inc (by rw [Nat.succ_mul]; omega))
    have low := (abs_le.mp (uniform_error l (d ((a+1)*l)))).1
    have comp : (sigNeg (form (fun _ : Fin l => d ((a+1)*l))):ℝ) ≤ index a := by dsimp [index]; exact_mod_cast order
    linarith
  have upper (a : ℕ) (_ : a < k) : index a ≤ (l:ℝ)*fraction (d (a*l))+1 := by
    have order := PoleBlockInertia.order (d:=fun _ : Fin l => d (a*l))
      (e:=fun j => d (a*l+j.val)) (fun j => inc (by omega))
    have high := (abs_le.mp (uniform_error l (d (a*l)))).2
    have comp : index a ≤ (sigNeg (form (fun _ : Fin l => d (a*l))):ℝ) := by dsimp [index]; exact_mod_cast order
    linarith
  have frozen := freeze k l dec (fun j => band (d j)) index 1 lower upper
  have total : (sigNeg (separated k l d):ℝ) = ∑ a∈range k, index a := by
    rw [separated,PoleBlockSum.index,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  rw [← total,mul_one] at frozen
  exact (abs_sub_le _ (sigNeg (separated k l d):ℝ) _).trans
    ((add_le_add (cut_error k l d) frozen).trans (by linarith))

end PoleJacobiBracketing
