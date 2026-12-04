import LunarFamilies
import LunarFinite

/-! Exceptional rows of the enumeration, including both overlapping-gap rules in degree three. -/
namespace LunarShortRows
open LunarRenewal LunarKernels LunarLocalLimit LunarFamilies LunarFinite Polynomial Finset
noncomputable section

def bits (s : Finset ℕ) : Poly := ∑ i∈s,C (delta i)*X^i

theorem bits_coeff (s : Finset ℕ) (k : ℕ) :
    (bits s).coeff k=if k∈s then delta k else 0 := by
  simp only [bits,Polynomial.finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  simp

def make (a b c d : Finset ℕ) (k : ℕ) :=
  (((bits a-bits b:Poly):Series)*kernel (bits c-bits d)).coeff k

theorem mask_geo (a b c d : Finset ℕ) (hc : ∀ i∈c,1 ≤ i ∧ i ≤ 8)
    (hd : ∀ i∈d,1 ≤ i ∧ i ≤ 8) : Geometric (make a b c d) := by
  apply fixed_kernel
  · simp only [coeff_sub,bits_coeff,if_neg (show 0∉c by intro h; have := hc 0 h; omega),
      if_neg (show 0∉d by intro h; have := hd 0 h; omega),sub_self]
  · let t := bits c-bits d
    have deg : t.natDegree ≤ 8 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp only [t,coeff_sub,bits_coeff,if_neg (show k∉c by intro h; have := hc k h; omega),
        if_neg (show k∉d by intro h; have := hd k h; omega),sub_self]
    have upper (i : ℕ) : |t.coeff i| ≤ if i=0 then 0 else delta i := by
      have p := (delta_pos i).le
      by_cases iz : i=0
      · subst i
        simp only [t,coeff_sub,bits_coeff,if_neg (show 0∉c by intro h; have := hc 0 h; omega),
          if_neg (show 0∉d by intro h; have := hd 0 h; omega),sub_self,abs_zero,if_true,le_rfl]
      · simp only [t,coeff_sub,bits_coeff,if_neg iz]
        split <;> split <;> simp_all only [sub_self,zero_sub,sub_zero,abs_neg,abs_of_nonneg,le_rfl]
    have bound : normEval t 1 ≤ ∑ i∈range 9,(if i=0 then 0 else delta i) := by
      simp only [normEval,one_pow,mul_one]
      apply (sum_le_sum (fun i _ => upper i)).trans
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => by split <;> first | exact le_rfl | exact (delta_pos i).le)
    apply bound.trans_lt
    norm_num [sum_range_succ,delta]

theorem regular_geo (K : Kind) {d : ℕ} (hd : 0 < d) : Geometric (fun k => (row K d).coeff k) := by
  apply fixed_kernel _ _ (zero_coeff K hd)
  rw [positive_mass _ (positive_coeff K d),T,eval_steps,zval,mul_one]
  have b := low_value K (x:=1/2) le_rfl (by norm_num)
  have p : 0 < (1/2:ℝ)^d := by positivity
  have a := algebra K (1/2:ℝ) hd
  nlinarith [mul_pos p (show 0 < 1-(1-(1/2:ℝ))*extra K (1/2) by linarith)]

def fibonacci := make {0} ∅ {1,2} ∅
def shiftedFib := make {3} ∅ {1,2} ∅
def overlapSingle := make {0} {1,2} {1,2,4,5} ∅
def overlapDouble := make {1,4} {2,3} {1,2,4,5,6} {3,7,8}

theorem small_masks : Geometric fibonacci ∧ Geometric shiftedFib ∧
    Geometric overlapSingle ∧ Geometric overlapDouble := by
  refine ⟨mask_geo _ _ _ _ ?_ ?_,mask_geo _ _ _ _ ?_ ?_,mask_geo _ _ _ _ ?_ ?_,mask_geo _ _ _ _ ?_ ?_⟩ <;>
    intro i h <;> simp at h <;> omega

def early (K : Kind) (m : ℕ) : ℕ → ℝ := match m with
  | 0 => match K with | .singleHead => fun _ => 0 | _ => delta
  | 1 => match K with | .full => fibonacci | .singleHead => shiftedFib | _ => fun _ => 0
  | 2 => match K with | .singleHead | .doubleHead => fun _ => 0 | _ => fun k => (row K 1).coeff k
  | 3 => match K with | .singleHead => overlapSingle | .doubleHead => overlapDouble | _ => fun k => (row K 2).coeff k
  | m+4 => fun k => (row K (m+3)).coeff k

theorem early_geo (K : Kind) (m : ℕ) : Geometric (early K m) := by
  rcases small_masks with ⟨a,b,c,d⟩
  match m with
  | 0 =>
    cases K with
    | full | first | doubleHead => exact delta_geometric
    | singleHead => exact zero_geometric
  | 1 =>
    cases K with
    | full => exact a
    | singleHead => exact b
    | first | doubleHead => exact zero_geometric
  | 2 =>
    cases K with
    | full => exact regular_geo .full (d:=1) (by decide)
    | first => exact regular_geo .first (d:=1) (by decide)
    | singleHead | doubleHead => exact zero_geometric
  | 3 =>
    cases K with
    | full => exact regular_geo .full (d:=2) (by decide)
    | first => exact regular_geo .first (d:=2) (by decide)
    | singleHead => exact c
    | doubleHead => exact d
  | m+4 => exact regular_geo K (by omega)

end
end LunarShortRows
