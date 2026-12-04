import LunarProfile

/-! Integer-indexed dyadic sums and reindexing a finite sum of cofactor degrees. -/
namespace LunarScales
open LunarProfile Real Finset
noncomputable section

def atom (s : ℝ) (l : ℤ) := term (s*(2:ℝ)^l)

theorem integer_sides (s : ℝ) (k : ℕ) :
    atom s (k:ℤ)=right s k ∧ atom s (-((k:ℤ)+1))=left s k := by
  constructor
  · simp [atom,right]
  · simp only [atom,left,zpow_neg,zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_natCast,zpow_one,one_div,inv_pow,mul_inv_rev]
    congr 1
    ring

theorem summable_atom {s : ℝ} (hs : 0 < s) : Summable (atom s) := by
  apply Summable.of_nat_of_neg_add_one
  · simpa only [funext (fun k => (integer_sides s k).1)] using summable_right hs
  · simpa only [funext (fun k => (integer_sides s k).2)] using summable_left hs.le

theorem sum_atom {s : ℝ} (hs : 0 < s) : (∑' l : ℤ,atom s l)=profile s := by
  have h := summable_atom hs
  have l : Summable (fun k : ℕ => atom s k) := (summable_right hs).congr (fun k => (integer_sides s k).1.symm)
  have r : Summable (fun k : ℕ => atom s (-(k+1:ℤ))) := (summable_left hs.le).congr (fun k => (integer_sides s k).2.symm)
  rw [tsum_of_nat_of_neg_add_one l r,profile]
  simp_rw [(integer_sides s _).1,(integer_sides s _).2]
  exact add_comm _ _

theorem finite_shift (f : ℕ → ℝ) (n j : ℕ) (support : ∀ k, n ≤ k → f k=0) :
    (∑' l : ℤ,if 0 ≤ (j:ℤ)-l then f ((j:ℤ)-l).toNat else 0)=∑ k∈range n,f k := by
  let g (l : ℤ) := if 0 ≤ l then f l.toNat else 0
  change (∑' l : ℤ,g ((Equiv.subLeft (j:ℤ)) l))=_
  rw [Equiv.tsum_eq]
  have pos (k : ℕ) : g k=f k := by simp [g]
  have neg (k : ℕ) : g (-(k+1:ℤ))=0 := by simp [g]; omega
  have a : Summable f := summable_of_ne_finset_zero (s:=range n) (fun i h => support i (by simpa using h))
  have p := a.congr (fun i => (pos i).symm)
  have m : Summable (fun k : ℕ => g (-(k+1:ℤ))) := summable_zero.congr (fun i => (neg i).symm)
  rw [tsum_of_nat_of_neg_add_one p m]
  simp_rw [pos,neg]
  simp only [tsum_zero,add_zero]
  exact tsum_eq_sum (fun i hi => support i (by simpa using hi))

end
end LunarScales
