import LatePermutations
import LocalWeights
import FoldedSum

namespace LateGrowing

open Finset Filter
open scoped Topology

noncomputable section

def excess (m : ℕ) : ℝ := (a m : ℝ)/(m-1).factorial - 1

def density (s : ℕ) : ℝ :=
  if s = 0 then 0 else if s = 1 then 1 else
  (∑ j ∈ range (s/2+1), (-1:ℝ)^j * (s.choose j : ℝ) * ((s:ℝ)/2 - j)^(s-1)) / (s-1).factorial

@[simp] theorem density_one : density 1 = 1 := by norm_num [density]
@[simp] theorem density_two : density 2 = 1 := by
  norm_num [density, Finset.sum_range_succ, Nat.choose]

def evenDensity (s : ℕ) : ℝ := if Even s then density s else 0

def oddConstant : ℝ := ∑' s : ℕ, density s / s
def evenConstant : ℝ := ∑' s : ℕ, evenDensity s / s

theorem rate_from_arithmetic {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (d : ℕ → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hsmall : ∀ n s, 0 < s → 2*s ≤ m n →
      (m n : ℝ) * zeroProbability (alphabet (m n)) s ≤ K / Real.sqrt s)
    (hfixed : ∀ s, 0 < s → Tendsto (fun n => (m n : ℝ)*zeroProbability (alphabet (m n)) s)
      atTop (𝓝 (d s))) :
    Tendsto (fun n => (m n : ℝ) * excess (m n)) atTop (𝓝 (∑' s : ℕ, d s / s)) := by
  let w (n s : ℕ) := (m n : ℝ) * mass (alphabet (m n)) s
  have hbound (n s : ℕ) (hp : 0<s) (hlt : s<m n) :
      (m n : ℝ)*zeroProbability (alphabet (m n)) s ≤ K/Real.sqrt (min s (m n-s) : ℕ) := by
    by_cases hl : 2*s ≤ m n
    · rw [min_eq_left (by omega)]
      exact hsmall n s hp hl
    · rw [min_eq_right (by omega)]
      have h := complement_probability (A := alphabet (m n)) (s := s) (total_alphabet _)
        (by simpa using hlt.le)
      rw [card_alphabet] at h
      rw [h]
      exact hsmall n _ (by omega) (by omega)
  have hcontrol (n s : ℕ) (hp : 0<s) (hlt : s<m n) :
      0 ≤ w n s ∧ w n s ≤ (64*K)/Real.sqrt (min s (m n-s) : ℕ) := by
    have hmass := mass_le (A := alphabet (m n)) (s := s) (K := 64)
      (fun B hB => ratio_uniform B (mem_zeroSets.mp hB).2)
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (mass_nonneg _ _), ?_⟩
    calc
      w n s ≤ (m n : ℝ) * (64 * zeroProbability (alphabet (m n)) s) :=
        mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)
      _ = 64 * ((m n : ℝ)*zeroProbability (alphabet (m n)) s) := by ring
      _ ≤ _ := by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (hbound n s hp hlt) (by norm_num : (0:ℝ) ≤ 64)
  have hpoints (s : ℕ) (hs : 0<s) : Tendsto (w · s) atTop (𝓝 (d s)) := by
    apply local_weight_limit (A := fun n => alphabet (m n)) (by simpa using hm) s hs
      (by simpa using hfixed s hs) |>.congr'
    exact Filter.Eventually.of_forall (fun n => by simp [w])
  apply (folded_limit hm w d (by positivity : 0 ≤ 64*K) hcontrol hpoints).congr'
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  have he := excess_formula (alphabet (m n)) (total_alphabet _) (by simpa using hn)
  rw [normalized_count, card_alphabet] at he
  unfold excess
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  dsimp [w]
  ring

theorem constants_gap (hpos : ∀ s, 0 ≤ density s)
    (hs : Summable (fun s : ℕ => density s / s)) : evenConstant + 1 ≤ oddConstant := by
  let ev (s : ℕ) := evenDensity s / s
  have ev_le (s : ℕ) : ev s ≤ density s / s := by
    simp only [ev, evenDensity]
    split_ifs
    · exact le_rfl
    · simp [div_nonneg (hpos s) (Nat.cast_nonneg _)]
  have ev_nonneg (s : ℕ) : 0 ≤ ev s := by
    simp only [ev, evenDensity]
    split_ifs
    · exact div_nonneg (hpos s) (Nat.cast_nonneg _)
    · simp
  have hev : Summable ev := Summable.of_nonneg_of_le ev_nonneg ev_le hs
  let delta (s : ℕ) : ℝ := if s=1 then 1 else 0
  have hd : Summable delta := summable_of_ne_finset_zero (s := {1}) (by simp [delta])
  have hsum : (∑' s, delta s) = 1 := by simp [delta]
  change (∑' s, ev s) + 1 ≤ ∑' s : ℕ, density s / s
  rw [← hsum, ← hev.tsum_add hd]
  apply Summable.tsum_le_tsum _ (hev.add hd) hs
  intro s
  by_cases he : s=1
  · subst s
    norm_num [ev, evenDensity, delta]
  · simpa [delta, he] using ev_le s

theorem even_length_tendsto : Tendsto (fun k : ℕ => 2*k+2) atTop atTop := by
  exact tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun _ h => by omega))

theorem odd_length_tendsto : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
  exact tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun _ h => by omega))

/-- The two first-order coefficients compare an even excess with both surrounding odd excesses. -/
theorem adjacent_comparison {co ce : ℝ} (hgap : ce < co)
    (ho : Tendsto (fun k : ℕ => ((2*k+1 : ℕ):ℝ)*excess (2*k+1)) atTop (𝓝 co))
    (he : Tendsto (fun k : ℕ => ((2*k+2 : ℕ):ℝ)*excess (2*k+2)) atTop (𝓝 ce)) :
    ∀ᶠ k : ℕ in atTop, excess (2*k+2) < excess (2*k+1) ∧ excess (2*k+2) < excess (2*k+3) := by
  have hq := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp even_length_tendsto
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have left : Tendsto (fun k : ℕ => ((2*k+1 : ℕ):ℝ)*excess (2*k+2)) atTop (𝓝 ce) := by
    have h := (h1.sub hq).mul he
    convert! h using 1
    · funext k
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp
      ring
    · simp
  have right : Tendsto (fun k : ℕ => ((2*k+3 : ℕ):ℝ)*excess (2*k+2)) atTop (𝓝 ce) := by
    have h := (h1.add hq).mul he
    convert! h using 1
    · funext k
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring
    · simp
  have honext : Tendsto (fun k : ℕ => ((2*k+3 : ℕ):ℝ)*excess (2*k+3)) atTop (𝓝 co) := by
    convert! ho.comp (tendsto_add_atTop_nat 1) using 1
  filter_upwards [left.eventually_lt ho hgap, right.eventually_lt honext hgap] with k hl hr
  exact ⟨lt_of_mul_lt_mul_left hl (by positivity), lt_of_mul_lt_mul_left hr (by positivity)⟩

end

end LateGrowing
