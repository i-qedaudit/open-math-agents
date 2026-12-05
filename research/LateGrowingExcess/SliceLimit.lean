import OrderedSlices
import ParityLimit
import Mathlib.RingTheory.Polynomial.Pochhammer

namespace LateGrowing

open Finset Filter
open scoped Topology

noncomputable section

theorem scaled_choose_limit {m q : ℕ → ℕ} (hm : Tendsto m atTop atTop) {c : ℝ}
    (hq : Tendsto (fun n => (q n : ℝ)/m n) atTop (𝓝 c)) (r : ℕ) :
    Tendsto (fun n => ((q n).choose r : ℝ)/(m n : ℝ)^r) atTop (𝓝 (c^r/r.factorial)) := by
  have h (i : ℕ) : Tendsto (fun n => ((q n:ℝ)-i)/m n) atTop (𝓝 c) := by
    simpa [sub_div, Function.comp_def] using hq.sub ((tendsto_const_div_atTop_nhds_zero_nat (i:ℝ)).comp hm)
  have ht := (tendsto_finsetProd (range r) (fun i _ => h i)).div_const (r.factorial : ℝ)
  simpa [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range, Finset.prod_div_distrib,
    div_right_comm] using ht

theorem target_ratio {m t : ℕ → ℕ} {s : ℕ} (hm : Tendsto m atTop atTop)
    (ht : ∀ n, CenteredTarget (m n) s (t n)) :
    Tendsto (fun n => (t n:ℝ)/m n) atTop (𝓝 ((s:ℝ)/2)) := by
  have hconst : Tendsto (fun _ : ℕ => (s:ℝ)/2) atTop (𝓝 ((s:ℝ)/2)) := tendsto_const_nhds
  have h := hconst.sub
    ((tendsto_const_div_atTop_nhds_zero_nat ((s:ℝ)/2)).comp hm)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  have hreal : 2*(t n:ℝ) = (s:ℝ)*((m n:ℝ)-1) := by exact_mod_cast (ht n : (2:ℤ)*t n = (s:ℤ)*((m n:ℤ)-1))
  change (s:ℝ)/2 - ((s:ℝ)/2)/(m n:ℝ) = (t n:ℝ)/m n
  have hm' : (m n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  linarith

def limitingTerm (s j : ℕ) : ℝ :=
  if 2*j < s then ((s:ℝ)/2-j)^(s-1)/(s-1).factorial else 0

theorem bounded_term_limit {m t : ℕ → ℕ} {s : ℕ} (hm : Tendsto m atTop atTop)
    (ht : ∀ n, CenteredTarget (m n) s (t n)) (hs : 0<s) (j : ℕ) :
    Tendsto (fun n => boundedTerm (m n) s (t n) j / (m n:ℝ)^(s-1)) atTop (𝓝 (limitingTerm s j)) := by
  have htend := target_ratio hm ht
  by_cases hj : 2*j<s
  · have hj' : (j:ℝ) < (s:ℝ)/2 := by
      have h' : 2*(j:ℝ)<s := by exact_mod_cast hj
      linarith
    have good : ∀ᶠ n in atTop, m n * j ≤ t n := by
      filter_upwards [htend.eventually_const_lt hj', hm.eventually_gt_atTop 0] with n h hn
      have hn' : (0:ℝ) < m n := by exact_mod_cast hn
      have he := (lt_div_iff₀ hn').mp h
      exact_mod_cast (show (m n:ℝ)*j ≤ t n by linarith)
    let q (n : ℕ) := s-1+(t n-m n*j)
    have hq : Tendsto (fun n => (q n:ℝ)/m n) atTop (𝓝 ((s:ℝ)/2-j)) := by
      have hadd := ((tendsto_const_div_atTop_nhds_zero_nat ((s-1 : ℕ):ℝ)).comp hm).add
        (htend.sub_const (j:ℝ))
      rw [zero_add] at hadd
      apply hadd.congr'
      filter_upwards [good, hm.eventually_gt_atTop 0] with n h hn
      change ((s-1:ℕ):ℝ)/m n + ((t n:ℝ)/m n-j) = (q n:ℝ)/m n
      simp only [q, Nat.cast_add, Nat.cast_sub h, Nat.cast_mul]
      have hn' : (m n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    rw [limitingTerm, if_pos hj]
    apply (scaled_choose_limit hm hq (s-1)).congr'
    filter_upwards [good] with n h
    simp [q, boundedTerm, h]
  · rw [limitingTerm, if_neg hj]
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).congr'
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    have hval := ht n
    unfold CenteredTarget at hval
    have hle : (s:ℤ) ≤ 2*(j:ℤ) := by exact_mod_cast Nat.le_of_not_gt hj
    have hprod := mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (m n))
    have him : ¬m n*j ≤ t n := by
      intro hcontra
      have hh : (m n:ℤ)*j ≤ t n := by exact_mod_cast hcontra
      have hs' : (0:ℤ) < s := by exact_mod_cast hs
      nlinarith
    simp [boundedTerm, him]

theorem limiting_term_sum {s : ℕ} (hs : 2≤s) :
    (∑ j ∈ range (s+1), ((-1:ℝ)^j * (s.choose j:ℝ))*limitingTerm s j) = density s := by
  rw [density, if_neg (by omega), if_neg (by omega), Finset.sum_div]
  calc
    _ = ∑ j ∈ range (s/2+1), ((-1:ℝ)^j * (s.choose j:ℝ))*limitingTerm s j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      have h : ¬2*j<s := by simp only [mem_range] at hj; omega
      simp [limitingTerm, h]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      by_cases h : 2*j<s
      · simp [limitingTerm, h, mul_div_assoc]
      · have he : (s:ℝ) = 2*(j:ℝ) := by exact_mod_cast (show s=2*j by omega)
        have hb : (s:ℝ)/2-j=0 := by linarith
        simp [limitingTerm, h, hb, zero_pow (show s-1≠0 by omega)]

theorem centered_slice_limit {m t : ℕ → ℕ} {s : ℕ} (hm : Tendsto m atTop atTop)
    (ht : ∀ n, CenteredTarget (m n) s (t n)) (hs : 2≤s) :
    Tendsto (fun n => ((slice (m n) s (t n)).card:ℝ)/(m n:ℝ)^(s-1)) atTop (𝓝 (density s)) := by
  have H := tendsto_finsetSum (range (s+1)) (fun j _ =>
    (bounded_term_limit hm ht (by omega) j).const_mul ((-1:ℝ)^j*(s.choose j:ℝ)))
  rw [limiting_term_sum hs] at H
  apply H.congr (fun n => ?_)
  rw [slice_formula _ _ _ (by omega), Finset.sum_div]
  simp only [mul_div_assoc]

end

end LateGrowing
