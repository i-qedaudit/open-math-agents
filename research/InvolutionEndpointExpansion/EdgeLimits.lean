import EdgeRemainder

/-! Limits and cancellation of nonzero factors for finite asymptotic expansions. -/
namespace EdgeLimits
open EdgeRemainder Real Filter Set PowerSeries
open scoped Topology
noncomputable section

theorem mesh_limit : Tendsto (fun h : ℝ => h) mesh (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds

theorem limit_zero {n : ℕ} {f : ℝ → ℝ} (a : Small (n+1) f) : Tendsto f mesh (𝓝 0) := by
  obtain ⟨A,_,est⟩ := a
  apply squeeze_zero_norm'
  · simpa [Real.norm_eq_abs] using est
  · simpa using (mesh_limit.pow (2*(n+1))).const_mul A

theorem trunc_limit (n : ℕ) (P : PowerSeries ℝ) : Tendsto (evalTrunc (n+1) P) mesh (𝓝 (P.coeff 0)) := by
  have t := (P.trunc (n+1)).continuous.continuousAt.tendsto.comp (mesh_limit.pow 2)
  change Tendsto (fun h : ℝ => (P.trunc (n+1)).eval (h^2)) mesh _
  simpa only [zero_pow (by decide : 2 ≠ 0),← Polynomial.coeff_zero_eq_eval_zero,PowerSeries.coeff_trunc,
    if_pos (Nat.zero_lt_succ n),Function.comp_def] using t

theorem fits_limit {n : ℕ} {f : ℝ → ℝ} {P : PowerSeries ℝ} (a : Fits (n+1) f P) :
    Tendsto f mesh (𝓝 (P.coeff 0)) := by
  simpa only [sub_add_cancel,zero_add] using (limit_zero a).add (trunc_limit n P)

theorem cancel {n : ℕ} {f g : ℝ → ℝ} {v : ℝ} (gv : Tendsto g mesh (𝓝 v)) (nv : v ≠ 0)
    (prod : Small n (fun h => f h*g h)) : Small n f := by
  have inv := bounded_of_limit (gv.inv₀ nv)
  have q := prod.multiply inv
  simp only [Nat.add_zero] at q
  apply q.congr
  filter_upwards [gv.eventually_ne nv] with h hn
  field_simp

theorem fits_of_product {n : ℕ} {f g : ℝ → ℝ} {P Q : PowerSeries ℝ} {v : ℝ}
    (gq : Fits n g Q) (gv : Tendsto g mesh (𝓝 v)) (nv : v ≠ 0) (fg : Fits n (fun h => f h*g h) (P*Q)) :
    Fits n f P := by
  have e := fg.same ((exact_trunc n P).multiply gq) rfl
  apply cancel gv nv
  exact e.congr (Eventually.of_forall (fun h => by ring))

end
end EdgeLimits
