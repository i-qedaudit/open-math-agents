import LunarProfile

/-! Rational enclosures of positive dyadic sums by rounded repeated squaring. -/
namespace LunarIntervals
open Finset Real LunarProfile
noncomputable section

def unit : ℚ := 2^90
def down (x : ℚ) : ℚ := (⌊x*unit⌋ : ℤ)/unit
def up (x : ℚ) : ℚ := (⌈x*unit⌉ : ℤ)/unit
def seed (q : ℕ) : ℚ := q/2^40
def weight (q i : ℕ) : ℚ := seed q*2^i

structure Band where
  lo : ℚ
  hi : ℚ

def band (q : ℕ) : ℕ → Band
  | 0 => ⟨max 0 (1-seed q), 1/(1+seed q)⟩
  | i+1 => let a := band q i
           ⟨max 0 (down (a.lo^2)),up (a.hi^2)⟩

theorem down_le (x : ℚ) : down x ≤ x :=
  (div_le_iff₀ (show 0 < unit by norm_num [unit])).mpr (Int.floor_le _)
theorem le_up (x : ℚ) : x ≤ up x :=
  (le_div_iff₀ (show 0 < unit by norm_num [unit])).mpr (Int.le_ceil _)

theorem valid (q i : ℕ) : (0:ℝ) ≤ (band q i).lo ∧
    (((band q i).lo:ℝ) ≤ exp (-(weight q i:ℝ))) ∧ exp (-(weight q i:ℝ)) ≤ (band q i).hi := by
  induction i with
  | zero =>
    have p : 0 ≤ (seed q:ℝ) := by unfold seed; positivity
    simp only [band,weight,pow_zero,mul_one,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_add]
    refine ⟨le_max_left _ _,max_le (exp_pos _).le ?_,?_⟩
    · linarith [add_one_le_exp (-(seed q:ℝ))]
    · rw [exp_neg,one_div]
      exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr (by linarith [add_one_le_exp (seed q:ℝ)])
  | succ i ih =>
    have e : exp (-(weight q (i+1):ℝ))=exp (-(weight q i:ℝ))^2 := by
      rw [sq,← exp_add]
      congr 1
      simp only [weight,pow_succ,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
      ring
    rw [e]
    simp only [band,Rat.cast_max,Rat.cast_zero]
    have l : (down ((band q i).lo^2):ℝ) ≤ ((band q i).lo:ℝ)^2 := by
      rw [← Rat.cast_pow]; exact Rat.cast_le.mpr (down_le _)
    have u : ((band q i).hi:ℝ)^2 ≤ (up ((band q i).hi^2):ℝ) := by
      rw [← Rat.cast_pow]; exact Rat.cast_le.mpr (le_up _)
    exact ⟨le_max_left _ _,max_le (sq_nonneg _) (l.trans (pow_le_pow_left₀ ih.1 ih.2.1 2)),
      (pow_le_pow_left₀ (exp_pos _).le ih.2.2 2).trans u⟩

def lower (q : ℕ) : ℚ := ∑ i∈range 50,weight q i*(band q i).lo
def upper (q : ℕ) : ℚ := (∑ i∈range 50,weight q i*(band q i).hi)+seed q+1440/(weight q 50)^5

theorem enclosure {q : ℕ} (h : 0 < q) : (lower q:ℝ) ≤ profile q ∧ profile q ≤ (upper q:ℝ) := by
  have hs : 0 < (seed q:ℝ) := by unfold seed; positivity
  have shift' := shift 40 hs
  have uq : (seed q:ℝ)*2^40=(q:ℝ) := by simp [seed]
  rw [uq] at shift'
  rw [shift']
  obtain ⟨lo,hi⟩ := window 50 hs
  have wt (i : ℕ) : (weight q i:ℝ)=(seed q:ℝ)*2^i := by simp [weight]
  constructor
  · apply le_trans _ lo
    simp only [lower,Rat.cast_sum,Rat.cast_mul]
    apply sum_le_sum
    intro i _
    have v := (valid q i).2.1
    rw [right,term,← wt]
    exact mul_le_mul_of_nonneg_left v (by rw [wt]; positivity)
  · apply hi.trans
    simp only [upper,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,wt]
    apply add_le_add_left
    apply add_le_add_left
    apply sum_le_sum
    intro i _
    have v := (valid q i).2.2
    rw [wt] at v
    exact mul_le_mul_of_nonneg_left v (by positivity)

end
end LunarIntervals
