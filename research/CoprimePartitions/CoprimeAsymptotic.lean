import FiniteBound
import SieveSize
import PartitionDecay

open Filter
open scoped Topology

namespace CoprimeParts

noncomputable def ratio (n : ℕ) : ℝ :=
  (n : ℝ) * (coprimePartitions n : ℝ) / ((n.totient : ℝ) * (partitions n : ℝ))

theorem finite_discrepancy {n : ℕ} (hn : 2 ≤ n) :
    |(coprimePartitions n : ℝ) - n.totient / (n : ℝ) * partitions n| ≤
      ((partitions n - partitions (n - 2) : ℕ) : ℝ) * (2 : ℝ)^n.primeFactors.card :=
  (finite_bound hn).trans (mul_le_mul_of_nonneg_left (sieveError_le (by omega)) (by positivity))

noncomputable def shiftedRatio (n q t : ℕ) : ℝ :=
  (q : ℝ) * (shiftedCount n q t : ℝ) / ((q.totient : ℝ) * (partitions n : ℝ))

@[simp] theorem diagonal_ratio (n : ℕ) : shiftedRatio n n 0 = ratio n := by
  simp [shiftedRatio, ratio]

theorem relative_finite_shifted {n q : ℕ} (t : ℕ) (hn : 0 < n) (hq : 0 < q) :
    |shiftedRatio n q t - 1| * (partitions n : ℝ) ≤
      (4 : ℝ)^q.primeFactors.card * Fintype.card (Base n) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hp : (0 : ℝ) < partitions n := by exact_mod_cast partitions_pos n
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have ha := (shifted_bound t hn hq).trans
    (mul_le_mul_of_nonneg_left (sieveError_le hq) (Nat.cast_nonneg _))
  have hw : (q : ℝ) ≤ (q.totient : ℝ) * (2 : ℝ)^q.primeFactors.card := by
    exact_mod_cast totient_lower q
  apply le_of_mul_le_mul_left (a := (q.totient : ℝ)) _ hφ
  calc
    _ = |(shiftedRatio n q t - 1) * ((q.totient : ℝ) * partitions n)| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hφ.le hp.le)]; ring
    _ = |(q : ℝ) * ((shiftedCount n q t : ℝ) - q.totient / (q : ℝ) * partitions n)| := by
      congr 1
      unfold shiftedRatio
      field_simp
    _ = q * |(shiftedCount n q t : ℝ) - q.totient / (q : ℝ) * partitions n| := by
      rw [abs_mul, abs_of_pos hq₀]
    _ ≤ ((q.totient : ℝ) * 2^q.primeFactors.card) *
        (Fintype.card (Base n) * (2 : ℝ)^q.primeFactors.card) :=
      mul_le_mul hw ha (abs_nonneg _) (by positivity)
    _ = _ := by rw [show (4 : ℝ) = 2*2 by norm_num, mul_pow]; ring

/-- Uniform over every shift and every positive modulus at most n to a fixed positive power. -/
theorem uniform_quantitative {A s : ℝ} (hA : 0 < A) (hs : 0 < s) (hs' : s < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q t : ℕ, 0 < q → (q : ℝ) ≤ (n : ℝ)^A →
      |shiftedRatio n q t - 1| ≤ C * (n : ℝ)^(-s) := by
  let r := (s + 1/2)/2
  have hrs : 0 < r-s := by dsimp [r]; linarith
  have hr : 0 < r := by linarith
  have hr' : r < 1/2 := by dsimp [r]; linarith
  obtain ⟨C,hC,hweight⟩ := four_pow_omega_bound (div_pos hrs hA)
  refine ⟨5*C, by positivity, ?_⟩
  filter_upwards [base_saving hr hr', eventually_ge_atTop 1] with n hb hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < partitions n := by exact_mod_cast partitions_pos n
  intro q t hq hbound
  have hpower : (q : ℝ)^((r-s)/A) ≤ (n : ℝ)^(r-s) := by
    calc
      _ ≤ ((n : ℝ)^A)^((r-s)/A) :=
        Real.rpow_le_rpow (by positivity) hbound (div_nonneg hrs.le hA.le)
      _ = _ := by rw [← Real.rpow_mul hn₀.le, show A * ((r-s)/A) = r-s by field_simp]
  rw [Real.rpow_neg hn₀.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn₀ _)]
  apply le_of_mul_le_mul_right (a := (partitions n : ℝ)) _ hp
  calc
    _ = (|shiftedRatio n q t - 1| * partitions n) * (n : ℝ)^s := by ring
    _ ≤ ((4 : ℝ)^q.primeFactors.card * Fintype.card (Base n)) * (n : ℝ)^s :=
      mul_le_mul_of_nonneg_right (relative_finite_shifted t hn hq) (by positivity)
    _ ≤ ((C * (n : ℝ)^(r-s)) * Fintype.card (Base n)) * (n : ℝ)^s := by
      gcongr
      exact (hweight q hq).trans (mul_le_mul_of_nonneg_left hpower hC.le)
    _ = C * (Fintype.card (Base n) * (n : ℝ)^r) := by
      calc
        _ = C * (Fintype.card (Base n) * ((n : ℝ)^(r-s) * n^s)) := by ring
        _ = _ := by rw [← Real.rpow_add hn₀, sub_add_cancel]
    _ ≤ C * (5 * partitions n) := mul_le_mul_of_nonneg_left hb hC.le
    _ = _ := by ring

/-- For any s strictly between zero and one half, the relative error is O(n^(-s)). -/
theorem quantitative {s : ℝ} (hs : 0 < s) (hs' : s < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |ratio n - 1| ≤ C * (n : ℝ)^(-s) := by
  obtain ⟨C,hC,h⟩ := uniform_quantitative (A := 1) (by norm_num) hs hs'
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn₁
  simpa only [diagonal_ratio] using hn n 0 hn₁ (by simp)

/-- Pierre Colmant's Conjecture 12.8 for OEIS A102628. -/
theorem conjecture_12_8 : Tendsto ratio atTop (𝓝 1) := by
  obtain ⟨C,_,hC⟩ := quantitative (s := 1/4) (by norm_num) (by norm_num)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  refine squeeze_zero' (.of_forall fun n => abs_nonneg _) hC ?_
  simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    tendsto_natCast_atTop_atTop).const_mul C)

end CoprimeParts
