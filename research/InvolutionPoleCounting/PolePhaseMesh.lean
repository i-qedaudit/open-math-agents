import PoleBlockQuantile

/-! Exact bounds for counting the exponential potential levels below a given energy. -/
namespace PolePhaseMesh
open Real Finset

noncomputable def height (h κ : ℝ) (j : ℕ) := κ*exp (h*j)

theorem increasing {h κ : ℝ} (hh : 0 < h) (hk : 0 < κ) : Monotone (height h κ) := by
  intro i j le
  unfold height
  gcongr

private theorem mesh (M : ℕ) (z : ℝ) (cap : z ≤ M) :
    let C := ((range M).filter (fun j : ℕ => (j:ℝ) ≤ z)).card
    max 0 z ≤ (C:ℝ) ∧ (C:ℝ) ≤ max 0 z+1 := by
  classical
  dsimp only
  by_cases hz : 0 ≤ z
  · let m := ⌊z⌋₊+1
    have eq : ((range M).filter (fun j : ℕ => (j:ℝ) ≤ z)) = range (min M m) := by
      ext j
      simp only [mem_filter,mem_range,lt_min_iff]
      rw [← Nat.le_floor_iff hz]
      omega
    rw [eq,card_range,Nat.cast_min,max_eq_right hz]
    have low : z ≤ (m:ℝ) := by simpa [m] using (Nat.lt_floor_add_one z).le
    have high : (m:ℝ) ≤ z+1 := by simpa [m] using add_le_add_right (Nat.floor_le hz) 1
    exact ⟨le_min cap low,(min_le_right _ _).trans high⟩
  · have eq : ((range M).filter (fun j : ℕ => (j:ℝ) ≤ z)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro j _ h
      exact hz ((Nat.cast_nonneg j).trans h)
    simp [eq,max_eq_left (le_of_not_ge hz)]

theorem bounds {h κ E : ℝ} (M : ℕ) (hh : 0 < h) (hk : 0 < κ) (he : 0 < E)
    (cap : E ≤ height h κ M) :
    let C := ((range M).filter (fun j => height h κ j ≤ E)).card
    max 0 (log (E/κ)) ≤ h*C ∧ h*C ≤ max 0 (log (E/κ))+h := by
  classical
  let z := log (E/κ)/h
  have positive := div_pos he hk
  have compare (j : ℕ) : height h κ j ≤ E ↔ (j:ℝ) ≤ z := by
    rw [height,mul_comm κ,← le_div_iff₀ hk,← Real.le_log_iff_exp_le positive,le_div_iff₀ hh,mul_comm]
  have cap' : z ≤ M := by
    unfold z
    rw [div_le_iff₀ hh,mul_comm,Real.log_le_iff_le_exp positive,div_le_iff₀ hk,mul_comm]
    exact cap
  dsimp only
  simp_rw [compare]
  obtain ⟨lo,hi⟩ := mesh M z cap'
  have center : h*max 0 z = max 0 (log (E/κ)) := by
    rw [mul_max_of_nonneg _ _ hh.le,mul_zero]
    unfold z
    field_simp
  have a := mul_le_mul_of_nonneg_left lo hh.le
  have b := mul_le_mul_of_nonneg_left hi hh.le
  rw [center] at a
  rw [mul_add,center,mul_one] at b
  exact ⟨a,b⟩

end PolePhaseMesh
