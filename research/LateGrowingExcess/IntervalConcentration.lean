import OrientationCounts
import SwitchWeights

namespace LateGrowing

open Finset

noncomputable section

theorem even_interval_bound {n k : ℕ} (hk : k≤n) (target : ℕ) :
    ((nearSets (2*n) k (2*n) target).card:ℝ)*Real.sqrt ((k:ℝ)+1) ≤ 12*((2*n).choose k:ℝ) := by
  have point (t : ℕ) (ht : t ∈ range (k/2+1)) :
      ((nearClass n k t target).card:ℝ)*Real.sqrt ((k:ℝ)+1) ≤
        4*(classWeight n k t:ℝ) + 8*previousWeight n k t := by
    have h2 : 2*t≤k := by have := mem_range.mp ht; omega
    let a := Real.sqrt ((k:ℝ)+1)
    let b := Real.sqrt (((k-2*t : ℕ):ℝ)+1)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hc : ((nearClass n k t target).card:ℝ) ≤ 2*classWeight n k t/b :=
      (le_div_iff₀ hb).mpr (near_class_root n k t target)
    have hw := weighted_root_bound hk h2
    change (classWeight n k t:ℝ)*a/b ≤ _ at hw
    calc
      _ ≤ (2*classWeight n k t/b)*a := mul_le_mul_of_nonneg_right hc ha
      _ = 2*((classWeight n k t:ℝ)*a/b) := by ring
      _ ≤ _ := by linarith
  have hprev : (∑ t ∈ range (k/2+1), (previousWeight n k t:ℝ)) ≤
      ∑ t ∈ range (k/2+1), (classWeight n k t:ℝ) := by exact_mod_cast sum_previous_le n k
  have hsum : (∑ t ∈ range (k/2+1), (classWeight n k t:ℝ)) = (2*n).choose k := by
    exact_mod_cast sum_weights_eq_choose n k
  have H := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at H
  rw [sum_near_classes, Nat.cast_sum]
  linarith only [H,hprev,hsum]

private theorem choose_enlarge (m k : ℕ) (hk : 2*k≤m+1) :
    (m+1).choose k ≤ 2*m.choose k := by
  apply Nat.le_of_mul_le_mul_right (c := m+1-k) _ (by omega)
  rw [← Nat.choose_mul_succ_eq]
  calc
    _ ≤ m.choose k * (2*(m+1-k)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem interval_bound {m k : ℕ} (hk : 2*k≤m) (target : ℕ) :
    ((nearSets m k m target).card:ℝ)*Real.sqrt ((k:ℝ)+1) ≤ 24*(m.choose k:ℝ) := by
  obtain he | ho := Nat.even_or_odd m
  · obtain ⟨n, he⟩ := he
    have hm : m=2*n := by omega
    clear he
    subst m
    have he := even_interval_bound (n := n) (k := k) (by omega) target
    linarith only [he,Nat.cast_nonneg (α:=ℝ) ((2*n).choose k)]
  · obtain ⟨n, he⟩ := ho
    have hnext : 2*(n+1)=m+1 := by omega
    have hsub : nearSets m k m target ⊆ nearSets (2*(n+1)) k (2*(n+1)) target := by
      intro U hU
      obtain ⟨hc,hw⟩ := Finset.mem_filter.mp hU
      obtain ⟨hset,hcard⟩ := Finset.mem_powersetCard.mp hc
      obtain ⟨hl,hh⟩ := hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hset.trans
        (Finset.range_mono (by omega)), hcard⟩, hl, by omega⟩
    have hc : ((nearSets m k m target).card:ℝ) ≤
        (nearSets (2*(n+1)) k (2*(n+1)) target).card := by exact_mod_cast Finset.card_le_card hsub
    have he := even_interval_bound (n := n+1) (k := k) (by omega) target
    have hb : ((2*(n+1)).choose k:ℝ) ≤ 2*m.choose k := by
      rw [hnext]
      exact_mod_cast choose_enlarge m k (by omega)
    have hmul := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg ((k:ℝ)+1))
    linarith only [hmul, he, hb]

end

end LateGrowing
