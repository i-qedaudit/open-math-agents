import CapacityMinimum
import ProjectiveSums

/-! Evaluation of the exact minimum of the interval Vandermonde at every positive order. -/

noncomputable section
namespace WronskianGrowth
open Finset Real

def chordLog (h i j : ℕ) : ℝ := log (2*sin (angle h (j-i)))

def vertexLog (h i : ℕ) : ℝ :=
  log 2 / 2 + if i = 0 then 0 else log (sin (angle h i))

def differenceLog (h i j : ℕ) : ℝ := if i=0 then 0 else log (node h j - node h i)

theorem difference_chord {h i j : ℕ} (hij : i<j) (hj : j<h) :
    differenceLog h i j = chordLog h i j - (vertexLog h i + vertexLog h j) := by
  have hjs := (sin_angle_pos (by omega : 0<j) hj).ne'
  have hds := (sin_angle_pos (by omega : 0<j-i) (by omega : j-i<h)).ne'
  have hd : angle h j - angle h i = angle h (j-i) := by
    simp [angle, Nat.cast_sub hij.le, sub_mul]
  by_cases hi : i=0
  · subst i
    simp [differenceLog, chordLog, vertexLog, show j ≠ 0 by omega, log_mul (by norm_num : (2 : ℝ) ≠ 0) hjs]
    ring
  · have hip : 0 < i := Nat.pos_of_ne_zero hi
    have his := (sin_angle_pos hip (hij.trans hj)).ne'
    rw [differenceLog, if_neg hi, node_diff hip hij hj, hd,
      log_div hds (mul_ne_zero his hjs), log_mul his hjs]
    simp only [chordLog, vertexLog, if_neg hi, if_neg (show j ≠ 0 by omega), log_mul (by norm_num : (2 : ℝ) ≠ 0) hds]
    ring

theorem cycle_chord (h : ℕ) (hh : 1 < h) :
    cycleSum h (chordLog h) = h * log (2*sin (step h)) := by
  have he : angle h (h-1) = π-step h := by
    rw [← angle_self h (by omega)]
    simp [angle, Nat.cast_sub (show 1≤h by omega), sub_mul]
  rw [cycleSum]
  simp only [chordLog, Nat.add_sub_cancel_left, angle, Nat.cast_one, one_mul, sum_const,
    card_range, nsmul_eq_mul, Nat.sub_zero]
  change _ + log (2 * sin (angle h (h-1))) = _
  rw [he, sin_pi_sub, Nat.cast_sub (show 1≤h by omega), Nat.cast_one]
  ring

def capacityLog (n : ℕ) : ℝ :=
  let h := 2*n+1
  (h : ℝ)/2 * log h - n*h*log (2*sin (step h))

theorem exact_capacity_value (n : ℕ) (hn : 0<n) :
    logRatio n (gap (2*n+1)) = capacityLog n := by
  let h := 2*n+1
  have h0 (j : ℕ) : differenceLog h 0 j = 0 := by simp [differenceLog]
  have row (p : ℕ × ℕ) (hp : p ∈ rows h) :
      log (intervalSum (gap h) p) = differenceLog h p.1 p.2 := by
    obtain ⟨hi,hij,_⟩ := mem_rows.mp hp
    rw [intervalSum, sum_gaps _ _ _ hij.le, differenceLog, if_neg hi.ne']
  have adj (i : ℕ) (hi : i ∈ positions h) :
      log (gap h i) = differenceLog h i (i+1) := by
    have hpos := (mem_Ico.mp (show i ∈ Ico 1 (h-1) from hi)).1
    simp [differenceLog, show i≠0 by omega, gap]
  change (∑ p ∈ rows h, log (intervalSum (gap h) p)) - n * ∑ i ∈ positions h, log (gap h i) = _
  rw [sum_congr rfl row, sum_congr rfl adj, pair_of_rows h _ h0, cycle_of_gaps h _ h0]
  have hpair := pair_congr (h := h) (f := differenceLog h) (fun _ _ hij hj => difference_chord hij hj)
  have hcycle := cycle_congr (h := h) (by dsimp [h]; omega) (f := differenceLog h)
    (fun _ _ hij hj => difference_chord hij hj)
  rw [hpair, hcycle, cancel_vertex_factors n, cycle_chord h (by dsimp [h]; omega)]
  have hp := polygon_chord_log (2*n)
  change 2 * pairSum h (chordLog h) = ((2*n : ℕ)+1 : ℝ) * log ((2*n : ℕ)+1 : ℝ) at hp
  have he : ((2*n : ℕ)+1 : ℝ) = (h : ℝ) := by simp [h]
  rw [he] at hp
  change _ = (h : ℝ)/2 * log h - (n : ℝ)*h*log (2*sin (step h))
  linarith only [hp]

theorem capacity_lower_bound (n : ℕ) (hn : 0<n) (u : ℕ → ℝ)
    (hu : ∀ r ∈ positions (2*n+1), 0 < u r) :
    capacityLog n ≤ logRatio n u := by
  rw [← exact_capacity_value n hn]
  exact minimizing_grid n hn u hu

theorem attained_capacity (n : ℕ) (hn : 0<n) :
    IsLeast {x : ℝ | ∃ u : ℕ → ℝ, (∀ r ∈ positions (2*n+1), 0 < u r) ∧ x = logRatio n u}
      (capacityLog n) := by
  refine ⟨⟨gap _, fun _ hr => gap_pos_at hr, (exact_capacity_value n hn).symm⟩, ?_⟩
  rintro x ⟨u,hu,rfl⟩
  exact capacity_lower_bound n hn u hu

end WronskianGrowth
