import ScaledIdentity
import TotalRowMaxima
import FactorialLogBounds

/-! An effective finite error bound from the two classical permanent inequalities. -/

noncomputable section
namespace WronskianGrowth
open Finset Real

def size (n : ℕ) := n*(2*n-1)

def rowRank (n : ℕ) (hn : 0<n) (p : ℕ × ℕ) : ℕ := ⌊(n : ℝ)/rowMaximum n hn p⌋₊

theorem rowMaximum_range (n : ℕ) (hn : 0<n) {p : ℕ × ℕ} (hp : p ∈ rows (2*n+1)) :
    1 ≤ (2*n-1 : ℕ)*rowMaximum n hn p ∧ rowMaximum n hn p ≤ 1 := by
  constructor
  · rw [← rowWeight_sum hp]
    apply (sum_le_sum (fun r (hr : r ∈ positions (2*n+1)) =>
      show rowWeight (2*n+1) p r ≤ rowMaximum n hn p from le_sup' (rowWeight (2*n+1) p) hr)).trans_eq
    simp [positions, nsmul_eq_mul]
  · apply sup'_le
    intro r hr
    rw [← rowWeight_sum hp]
    exact single_le_sum (fun j _ => rowWeight_nonneg hp j) hr

theorem rank_bounds (n : ℕ) (hn : 0<n) {p : ℕ × ℕ} (hp : p ∈ rows (2*n+1)) :
    0 < rowRank n hn p ∧ rowRank n hn p ≤ size n ∧
      (rowRank n hn p : ℝ)⁻¹ ≤ 2*rowMaximum n hn p/n := by
  let M := rowMaximum n hn p
  let k := rowRank n hn p
  obtain ⟨hlo,hhi⟩ := rowMaximum_range n hn hp
  have hM : 0 < M := by
    by_contra! hz
    have hh := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (2*n-1)) hz
    linarith
  have hN : (0 : ℝ)<n := by exact_mod_cast hn
  have hk : n ≤ k := Nat.le_floor ((le_div_iff₀ hM).mpr (by
    simpa using mul_le_mul_of_nonneg_left hhi hN.le))
  have hkl : (k : ℝ) ≤ n/M := Nat.floor_le (div_nonneg hN.le hM.le)
  have hku : (n : ℝ)/M < k+1 := Nat.lt_floor_add_one _
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ)<k := by linarith
  refine ⟨by omega, ?_, ?_⟩
  · have upper : (k : ℝ) ≤ n * (2*n-1 : ℕ) := by
      apply hkl.trans ((div_le_iff₀ hM).mpr ?_)
      calc
        (n : ℝ) = n*1 := by ring
        _ ≤ n*((2*n-1 : ℕ)*M) := mul_le_mul_of_nonneg_left hlo hN.le
        _ = _ := by ring
    exact_mod_cast upper
  · have aux := (div_lt_iff₀ hM).mp hku
    change (k : ℝ)⁻¹ ≤ 2*M/n
    rw [← one_div, div_le_div_iff₀ hkpos hN, one_mul]
    nlinarith only [aux, mul_nonneg (sub_nonneg.mpr hkR) hM.le]

def errorBound (n : ℕ) : ℝ :=
  6*π^2*((2*n+1 : ℕ) : ℝ)/n * (1+log (size n)) * (1+log (2*n+1 : ℕ))

def bregmanLog (n : ℕ) (hn : 0<n) : ℝ :=
  ∑ p ∈ rows (2*n+1),
    (log (rowRank n hn p).factorial / rowRank n hn p - log (rowRank n hn p))

theorem bregman_log_bound (n : ℕ) (hn : 0<n) :
    bregmanLog n hn + size n ≤ errorBound n := by
  let N := size n
  let h := 2*n+1
  have hp : (0 : ℝ)<n := by exact_mod_cast hn
  have hnp : 1≤N := by dsimp [N,size]; exact Nat.mul_pos hn (by omega)
  have hlog : 0 ≤ 1+log N := by linarith [log_nonneg (show (1:ℝ)≤N by exact_mod_cast hnp)]
  let A : ℝ := 2*(1+log N)/n
  have hA : 0≤A := div_nonneg (mul_nonneg (by norm_num) hlog) hp.le
  have perRow (p : ℕ × ℕ) (hp' : p ∈ rows h) :
      log (rowRank n hn p).factorial / rowRank n hn p - log (rowRank n hn p) ≤
      -1 + A*rowMaximum n hn p := by
    obtain ⟨hk, hsize, hr⟩ := rank_bounds n hn hp'
    apply (factorial_log_per_row _ hk).trans
    apply add_le_add_right
    have hle : 1 + log (rowRank n hn p) ≤ 1 + log N := by
      exact add_le_add_right (log_le_log (by exact_mod_cast hk) (by exact_mod_cast hsize)) _
    rw [div_eq_mul_inv]
    calc
      _ ≤ (1+log N)*(rowRank n hn p : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ (1+log N)*(2*rowMaximum n hn p/n) := mul_le_mul_of_nonneg_left hr hlog
      _ = _ := by dsimp [A]; ring
  have he := sum_le_sum perRow
  have hc : (rows h).card = N := (Fintype.card_coe _).symm.trans (card_rows n hn)
  rw [sum_add_distrib, sum_const, hc, nsmul_eq_mul, ← mul_sum] at he
  have hm := mul_le_mul_of_nonneg_left (total_row_maxima n hn) hA
  change (∑ p ∈ rows h, (log (rowRank n hn p).factorial / rowRank n hn p - log (rowRank n hn p))) + (N : ℝ) ≤ _
  calc
    _ ≤ A*(3*π^2*(h : ℝ)*(1+log h)) := by linarith only [he,hm]
    _ = _ := by change (2*(1+log N)/n)*_ = 6*π^2*(h : ℝ)/n * (1+log N)*(1+log h); ring

/-- The hypotheses are the van der Waerden lower bound and the logarithmic rowwise Brégman bound,
respectively. The finite matrix, its entries, and its rank parameters are explicit. -/
theorem effective_error_of_permanent_bounds (n : ℕ) (hn : 0<n)
    (lower : (size n).factorial / ((size n : ℝ)^(size n)) ≤ (scaledMatrix n hn).permanent)
    (upper : log (scaledMatrix n hn).permanent ≤ bregmanLog n hn) :
    1 ≤ log (scaledMatrix n hn).permanent + size n ∧
      log (scaledMatrix n hn).permanent + size n ≤ errorBound n := by
  let N := size n
  have he : 0<N := Nat.mul_pos hn (by dsimp [N,size] at *; omega)
  have hr : (0 : ℝ)<N := by exact_mod_cast he
  have hf : (0 : ℝ)<N.factorial := by exact_mod_cast N.factorial_pos
  have hlow := log_le_log (div_pos hf (pow_pos hr N)) lower
  rw [log_div hf.ne' (pow_ne_zero _ hr.ne'), log_pow] at hlow
  constructor
  · have h₁ := (factorial_log_bounds N he).1
    change 1 ≤ _ + (N : ℝ)
    linarith only [hlow,h₁]
  · exact (add_le_add_left upper _).trans (bregman_log_bound n hn)

def growthBaseline (n : ℕ) : ℝ :=
  size n * log n + capacityLog n - log (Wronskian.superfactorial (2*n)) - size n

theorem operator_error_of_permanent_bounds (n : ℕ) (hn : 0<n)
    (lower : (size n).factorial / ((size n : ℝ)^(size n)) ≤ (scaledMatrix n hn).permanent)
    (upper : log (scaledMatrix n hn).permanent ≤ bregmanLog n hn) :
    1 ≤ log (Wronskian.operatorConstant n) - growthBaseline n ∧
      log (Wronskian.operatorConstant n) - growthBaseline n ≤ errorBound n := by
  have hN : (0 : ℝ) < size n := by
    exact_mod_cast (show 0 < size n from Nat.mul_pos hn (by omega))
  have hp : 0 < (scaledMatrix n hn).permanent := lt_of_lt_of_le (div_pos
    (show (0 : ℝ) < (size n).factorial by exact_mod_cast (size n).factorial_pos)
    (pow_pos hN _)) lower
  have hd : (0 : ℝ) < Wronskian.superfactorial (2*n) := by
    exact_mod_cast (Nat.pos_of_ne_zero (Wronskian.superfactorial_ne_zero (2*n)))
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have he := scaled_operator_identity n hn
  have hc : (0 : ℝ) < Wronskian.operatorConstant n := by
    by_contra! hz
    have hbad := mul_nonpos_of_nonneg_of_nonpos hd.le hz
    rw [he] at hbad
    exact (not_lt_of_ge hbad) (mul_pos (mul_pos (pow_pos hnR _) (exp_pos _)) hp)
  have hl := congrArg log he
  rw [log_mul hd.ne' hc.ne', log_mul (mul_pos (pow_pos hnR _) (exp_pos _)).ne' hp.ne',
    log_mul (pow_ne_zero _ hnR.ne') (exp_pos _).ne', log_pow, log_exp] at hl
  obtain ⟨a,b⟩ := effective_error_of_permanent_bounds n hn lower upper
  change log _ + log _ = (size n : ℝ)*log n + capacityLog n + log _ at hl
  dsimp only [growthBaseline]
  constructor <;> linarith only [a,b,hl]

end WronskianGrowth
