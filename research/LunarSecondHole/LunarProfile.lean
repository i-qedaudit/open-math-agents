import Mathlib

/-! The dyadic harmonic sum and rigorous small- and large-argument tail bounds. -/
namespace LunarProfile
open Real Finset Filter
open scoped Topology
noncomputable section

def term (t : ℝ) := t * exp (-t)
def left (s : ℝ) (k : ℕ) := term (s / 2 * (1/2)^k)
def right (s : ℝ) (k : ℕ) := term (s * 2^k)
def profile (s : ℝ) := (∑' k, left s k) + ∑' k, right s k

theorem term_nonneg {t : ℝ} (p : 0 ≤ t) : 0 ≤ term t := by unfold term; positivity

theorem term_le {t : ℝ} (p : 0 ≤ t) : term t ≤ t :=
  (mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith : -t ≤ 0)) p).trans_eq (mul_one _)

theorem decay {t : ℝ} (p : 0 < t) : term t ≤ 720/t^5 := by
  have h := Real.pow_div_factorial_le_exp t p.le 6
  norm_num [Nat.factorial] at h
  rw [term,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
  nlinarith

theorem small_bound {s : ℝ} (h : 0 ≤ s) (k : ℕ) : left s k ≤ s/2*(1/2)^k :=
  term_le (by positivity)

theorem large_bound {s : ℝ} (hs : 0 < s) (k : ℕ) : right s k ≤ (720/s^5)*(1/2)^k := by
  apply (decay (show 0 < s*2^k by positivity)).trans
  have p : (0:ℝ) < 2^k := by positivity
  have h : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  rw [mul_pow,one_div,inv_pow,← div_eq_mul_inv,div_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide : 5 ≠ 0)) (by positivity)

theorem summable_left {s : ℝ} (h : 0 ≤ s) : Summable (left s) := by
  apply Summable.of_nonneg_of_le (fun n => term_nonneg (by positivity)) (small_bound h)
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (s/2)

theorem summable_right {s : ℝ} (h : 0 < s) : Summable (right s) := by
  apply Summable.of_nonneg_of_le (fun n => term_nonneg (by positivity)) (large_bound h)
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (720/s^5)

theorem left_tail {s : ℝ} (h : 0 ≤ s) : (∑' k, left s k) ≤ s := by
  have b := (summable_left h).tsum_le_tsum (small_bound h)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (s/2))
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at b
  linarith

theorem right_tail {s : ℝ} (h : 0 < s) : (∑' k, right s k) ≤ 1440/s^5 := by
  have b := (summable_right h).tsum_le_tsum (large_bound h)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (720/s^5))
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at b
  exact b.trans_eq (by ring)

theorem positive {s : ℝ} (h : 0 < s) : 0 < profile s := by
  have p : 0 ≤ ∑' k, left s k := tsum_nonneg (fun _ => term_nonneg (by positivity))
  have q := (summable_right h).sum_le_tsum {0} (fun n _ => term_nonneg (by positivity))
  have b : 0 < term s := by unfold term; positivity
  change (∑ k∈({0}:Finset ℕ),right s k) ≤ ∑' k,right s k at q
  rw [sum_singleton,show right s 0=term s by simp [right]] at q
  exact add_pos_of_nonneg_of_pos p (b.trans_le q)

theorem double {s : ℝ} (h : 0 < s) : profile (2*s)=profile s := by
  have a := (summable_left (show 0 ≤ 2*s by positivity)).sum_add_tsum_nat_add 1
  have b := (summable_right h).sum_add_tsum_nat_add 1
  have lt' (k : ℕ) : left (2*s) (k+1)=left s k := by unfold left; rw [pow_succ]; congr 1; ring
  have rt' (k : ℕ) : right s (k+1)=right (2*s) k := by unfold right; rw [pow_succ]; congr 1; ring
  change (∑ i∈range 1,left (2*s) i)+(∑' i : ℕ,left (2*s) (i+1))=∑' i,left (2*s) i at a
  change (∑ i∈range 1,right s i)+(∑' i : ℕ,right s (i+1))=∑' i,right s i at b
  simp only [sum_range_one,lt',show left (2*s) 0=term s by simp [left]] at a
  simp only [sum_range_one,rt',show right s 0=term s by simp [right]] at b
  unfold profile
  linarith

theorem shift (k : ℕ) {s : ℝ} (h : 0 < s) : profile (s*2^k)=profile s := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,← mul_assoc,mul_comm (s*2^k),double (by positivity),ih]

theorem window (K : ℕ) {s : ℝ} (h : 0 < s) :
    (∑ k∈range K,right s k) ≤ profile s ∧
    profile s ≤ (∑ k∈range K,right s k)+s+1440/(s*2^K)^5 := by
  have eq := (summable_right h).sum_add_tsum_nat_add K
  have tails (k : ℕ) : right s (k+K)=right (s*2^K) k := by simp only [right,pow_add]; congr 1; ring
  simp only [tails] at eq
  have l := left_tail h.le
  have r := right_tail (show 0 < s*2^K by positivity)
  have lp : 0 ≤ ∑' k,left s k := tsum_nonneg (fun k => term_nonneg (by positivity))
  have rp : 0 ≤ ∑' k,right (s*2^K) k := tsum_nonneg (fun k => term_nonneg (by positivity))
  unfold profile
  constructor <;> linarith
end
end LunarProfile
