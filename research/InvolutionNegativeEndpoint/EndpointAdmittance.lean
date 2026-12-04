import EndpointNetwork

/-! The limiting shunt, its certified finite enclosures and its infinite recursion. -/
namespace EndpointAdmittance
open EndpointNetwork Filter
open scoped Topology

noncomputable def lead (b : ℕ → ℝ) (d : ℝ) (i : ℕ) :=
  sSup (Set.range (fun n => shunt b d i n d))

private theorem band (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) {d : ℝ} (hd : 0 < d) (i n : ℕ) :
    d ≤ shunt b d i n d ∧ shunt b d i n d ≤ d+b i := by
  cases n with
  | zero => exact ⟨le_rfl,le_add_of_nonneg_right (hb i).le⟩
  | succ n =>
    have h := shunt_pos b hb hd hd (i+1) n
    exact ⟨le_add_of_nonneg_right (positive (hb i) h).le,
      by dsimp only [shunt]; linarith [bounded (hb i) h]⟩

theorem monotone (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) {d : ℝ} (hd : 0 < d) (i : ℕ) :
    Monotone (fun n => shunt b d i n d) := by
  intro m n le
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  change shunt b d i m d ≤ shunt b d i (m+t) d
  rw [compose]
  exact sub_nonneg.mp (shunt_bounds b hb hd hd (band b hb hd (i+m) t).1 i m).1

theorem enclose (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) {d : ℝ} (hd : 0 < d) (i n : ℕ) :
    shunt b d i n d ≤ lead b d i ∧ lead b d i ≤ shunt b d i n (d+b (i+n)) := by
  let f := fun m => shunt b d i m d
  have bound : BddAbove (Set.range f) := ⟨d+b i,by rintro _ ⟨m,rfl⟩; exact (band b hb hd i m).2⟩
  constructor
  · exact le_csSup bound ⟨n,rfl⟩
  · apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨m,rfl⟩
    rcases le_total m n with left | right
    · exact (monotone b hb hd i left).trans (sub_nonneg.mp
        (shunt_bounds b hb hd hd (le_add_of_nonneg_right (hb (i+n)).le) i n).1)
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le right
      dsimp [f]
      rw [compose]
      exact sub_nonneg.mp (shunt_bounds b hb hd (shunt_pos b hb hd hd (i+n) t)
        (band b hb hd (i+n) t).2 i n).1

theorem error (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) {d : ℝ} (hd : 0 < d) (i n : ℕ) :
    |shunt b d i n d-lead b d i| ≤ b (i+n) := by
  obtain ⟨lo,hi⟩ := enclose b hb hd i n
  have width := (shunt_bounds b hb hd hd (le_add_of_nonneg_right (hb (i+n)).le) i n).2
  rw [abs_of_nonpos (sub_nonpos.mpr lo)]
  linarith

theorem converges (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) {d : ℝ} (hd : 0 < d)
    (decay : Tendsto b atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun n => shunt b d i n d) atTop (𝓝 (lead b d i)) := by
  rw [Metric.tendsto_atTop]
  intro ε pos
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp decay ε pos
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h := hN (i+n) (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_pos (hb _)] at h
  exact (error b hb hd i n).trans_lt h

theorem recursion (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) {d : ℝ} (hd : 0 < d)
    (decay : Tendsto b atTop (𝓝 0)) (i : ℕ) :
    lead b d i = d+series (b i) (lead b d (i+1)) := by
  have tail := converges b hb hd decay (i+1)
  have below := (enclose b hb hd (i+1) 0).1
  change d ≤ lead b d (i+1) at below
  have cont : ContinuousAt (fun y => d+series (b i) y) (lead b d (i+1)) := by
    unfold series
    fun_prop (disch := linarith [hb i])
  have increased : Tendsto (fun n => n+1) atTop atTop := tendsto_add_atTop_nat 1
  exact tendsto_nhds_unique ((converges b hb hd decay i).comp increased) (cont.tendsto.comp tail)

end EndpointAdmittance
