import ParityLimit
import LatticeParity

namespace LateGrowing

open Filter
open scoped Topology

noncomputable section

theorem half_le_evenConstant (hpos : ∀ s, 0 ≤ density s)
    (hs : Summable (fun s : ℕ => density s / s)) : 1/2 ≤ evenConstant := by
  let g (s : ℕ) := evenDensity s / s
  have h0 (s) : 0 ≤ g s := by
    dsimp [g, evenDensity]
    split_ifs
    · exact div_nonneg (hpos s) (Nat.cast_nonneg _)
    · simp
  have hle (s) : g s ≤ density s / s := by
    dsimp [g, evenDensity]
    split_ifs
    · exact le_rfl
    · simp [div_nonneg (hpos s) (Nat.cast_nonneg _)]
  have summ := Summable.of_nonneg_of_le h0 hle hs
  have ht := summ.sum_le_tsum ({2} : Finset ℕ) (fun i _ => h0 i)
  simpa [g, evenConstant, evenDensity, density_two] using ht

/-- The remaining arithmetic inputs are the uniform local bound and the fixed-size
    local limits on allowed lattice parities. The forbidden lattice classes vanish exactly. -/
theorem first_corrections_of_lattice_estimates {K : ℝ} (hK : 0 ≤ K)
    (hsmall : ∀ m s : ℕ, 0 < s → 2*s ≤ m →
      (m : ℝ)*zeroProbability (alphabet m) s ≤ K / Real.sqrt s)
    (hodd : ∀ s, 0<s → Tendsto (fun k : ℕ =>
      ((2*k+1 : ℕ):ℝ)*zeroProbability (alphabet (2*k+1)) s) atTop (𝓝 (density s)))
    (heven : ∀ s, 0<s → Even s → Tendsto (fun k : ℕ =>
      ((2*k+2 : ℕ):ℝ)*zeroProbability (alphabet (2*k+2)) s) atTop (𝓝 (density s))) :
    Tendsto (fun k : ℕ => ((2*k+1 : ℕ):ℝ)*excess (2*k+1)) atTop (𝓝 oddConstant) ∧
    Tendsto (fun k : ℕ => ((2*k+2 : ℕ):ℝ)*excess (2*k+2)) atTop (𝓝 evenConstant) ∧
    1/2 ≤ evenConstant ∧ evenConstant+1 ≤ oddConstant ∧
    ∀ᶠ k : ℕ in atTop, excess (2*k+2) < excess (2*k+1) ∧ excess (2*k+2) < excess (2*k+3) := by
  have hpos (s : ℕ) : 0 ≤ density s := by
    cases s with
    | zero => simp [density]
    | succ k =>
      apply ge_of_tendsto (hodd _ (by omega))
      exact Filter.Eventually.of_forall (fun _ => by unfold zeroProbability; positivity)
  have hsum : Summable (fun s : ℕ => density s / s) := by
    refine Summable.of_nonneg_of_le (fun s => div_nonneg (hpos s) (Nat.cast_nonneg _)) ?_ (summable_envelope K)
    intro s
    cases s with
    | zero => simp [envelope]
    | succ k =>
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply le_of_tendsto (hodd _ (by omega))
      filter_upwards [odd_length_tendsto.eventually_ge_atTop (2*(k+1))] with n hn
      exact hsmall _ _ (by omega) hn
  have ho := rate_from_arithmetic (m := fun k : ℕ => 2*k+1) odd_length_tendsto density hK (fun n => hsmall (2*n+1)) hodd
  have hev (s) (hs : 0<s) : Tendsto (fun k : ℕ =>
      ((2*k+2 : ℕ):ℝ)*zeroProbability (alphabet (2*k+2)) s) atTop (𝓝 (evenDensity s)) := by
    by_cases h : Even s
    · simpa [evenDensity, h] using heven s hs h
    · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp h
      have he : s = 2*j+1 := by omega
      subst s
      simp [forbidden_probability, evenDensity, h]
  have he := rate_from_arithmetic (m := fun k : ℕ => 2*k+2) even_length_tendsto evenDensity hK (fun n => hsmall (2*n+2)) hev
  have hgap := constants_gap hpos hsum
  exact ⟨ho, he, half_le_evenConstant hpos hsum, hgap, adjacent_comparison (by linarith : evenConstant < oddConstant) ho he⟩

end

end LateGrowing
