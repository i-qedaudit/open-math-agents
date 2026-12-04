import KaprekarLevelLimits

/-! Every fixed positive cutoff has the same limiting cumulative frequency. -/
namespace KaprekarLevelCutoff
open Filter KaprekarImageWords KaprekarImageCounts KaprekarFiberHistogram KaprekarFiberSpectrum
open KaprekarLevelLimits KaprekarImageCodes
open scoped Topology

def atMost (b : ℕ) (pad : Bool) (w t : ℕ) :=
  {y∈wordImage b pad w | (fiber b pad w y).ncard≤t}

noncomputable def cumulative (b : ℕ) (pad : Bool) (w t : ℕ) : ℚ :=
  (atMost b pad w t).ncard / ((wordImage b pad w).ncard:ℚ)

private theorem size_pos {b w : ℕ} (hb : 2≤b) (pad : Bool) {y : KaprekarHistograms.Hist b}
    (hy : y∈wordImage b pad w) : 0<(fiber b pad w y).ncard := by
  have finite : (fiber b pad w y).Finite := (KaprekarFiberTotals.output_finite hb w).subset fun _ h => h.1
  apply (Set.ncard_pos finite).mpr
  obtain ⟨v,valid,len,rfl⟩ := hy
  exact ⟨KaprekarWidth.fixed b v,⟨v,valid,len,rfl⟩,by cases pad <;> rfl⟩

theorem cumulative_one {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) :
    cumulative b pad w 1=proportion b pad w 1 := by
  have eq : atMost b pad w 1=level b pad w 1 := by
    ext h
    change (_ ∧ _≤1) ↔ (_ ∧ _=1)
    exact and_congr_right (fun hh => by have := size_pos hb pad hh; omega)
  rw [cumulative,proportion,eq]

theorem cumulative_succ {b : ℕ} (hb : 2≤b) (pad : Bool) (w t : ℕ) :
    cumulative b pad w (t+1)=cumulative b pad w t+proportion b pad w (t+1) := by
  have eq : atMost b pad w (t+1)=atMost b pad w t ∪ level b pad w (t+1) := by
    ext y
    change (_ ∧ _≤t+1) ↔ (_ ∧ _≤t) ∨ (_ ∧ _=t+1)
    rw [← and_or_left]; apply and_congr_right; intro; omega
  have disj : Disjoint (atMost b pad w t) (level b pad w (t+1)) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨_,le⟩ ⟨_,eq⟩
    omega
  have fin := image_finite hb pad w
  rw [cumulative,cumulative,proportion,eq,Set.ncard_union_eq disj (fin.subset fun _ h => h.1)
    (fin.subset fun _ h => h.1),Nat.cast_add,add_div]

theorem vanishing {b e v : ℕ} (hb : 4≤b) (pad : Bool) (he : e≤1) (hv : 2≤v) :
    Tendsto (fun m : ℕ => proportion b pad (2*m+e) v) atTop (𝓝 0) := by
  have h := (fixed_fraction hb pad he hv).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℚ))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have ne : (m:ℚ)≠0 := by positivity
  change (m:ℚ)*_*(m:ℚ)⁻¹=_
  field_simp

theorem fixed_cutoff {b e t : ℕ} (hb : 4≤b) (pad : Bool) (he : e≤1) (ht : 1≤t) :
    Tendsto (fun m : ℕ => cumulative b pad (2*m+e) t) atTop (𝓝 (1/(half b:ℚ))) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  induction n with
  | zero => simpa only [cumulative_one (by omega : 2≤b)] using singleton_fraction hb pad he
  | succ n ih =>
    have h := ih (by omega) |>.add (vanishing (v:=n+1+1) hb pad he (by omega))
    simpa only [cumulative_succ (by omega : 2≤b) pad _ (n+1),add_zero] using h

end KaprekarLevelCutoff
