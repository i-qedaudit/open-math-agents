import EdgeBridge

/-! All orders at the physical endpoint of the infinite Jacobi fraction. -/
namespace EdgeTheorem
open EdgeRemainder EdgeLimits EdgeEvaluation EdgeHyperbolic EdgeSeries EdgeDivision EdgeBridge
open EndpointExpansion EndpointParameters EndpointTheorem Finset Set Filter
open scoped Topology
noncomputable section

def coefficient (n : ℕ) := answer data n
def partialSum (N : ℕ) (w : ℝ) := ∑ j∈range (N+1),evalPoly limitValue (coefficient j)*w^j

theorem polynomial_shape (n : ℕ) : (coefficient n).natDegree=n+1 ∧
    (coefficient n).leadingCoeff=(2/3)^n := by
  obtain ⟨d,b⟩ := shape data n
  exact ⟨d,by rw [Polynomial.leadingCoeff,show (coefficient n).natDegree=n+1 from d]; exact b⟩

theorem partial_fits (N : ℕ) :
    Fits (N+1) (fun h => partialSum N (chord h)) (approximation data limitValue N) := by
  apply Fits.finsetSum
  intro j _
  apply (fits_constant N _).multiply
  rw [physical_coordinate]
  exact (coordinate_fit N).pow j

theorem mesh_estimate (N : ℕ) : Small (N+1) (fun h => F h-partialSum N (chord h)) := by
  have modeled := ((denominator_fits N).multiply (partial_fits N)).same (numerator_fits N) (matching data limitValue N)
  apply cancel (denominator_limit N) (by norm_num)
  apply ((residual N).add modeled.neg).congr
  exact Eventually.of_forall (fun h => by ring)

theorem all_orders (N : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in 𝓝[>] endpoint,
    |extension x-partialSum N (1+2*x)| ≤ M*(1+2*x)^(N+1) := by
  obtain ⟨A,a,err⟩ := mesh_estimate N
  have xlim : Tendsto (fun x : ℝ => x) (𝓝[>] endpoint) (𝓝 endpoint) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto parameter (𝓝[>] endpoint) (𝓝 0) := by
    rw [← parameter_at]
    exact parameter_continuous.tendsto.mono_left nhdsWithin_le_nhds
  have pn : ∀ᶠ x in 𝓝[>] endpoint, endpoint < x ∧ x < 0 := by
    filter_upwards [self_mem_nhdsWithin,xlim.eventually (Iio_mem_nhds (show endpoint < 0 by norm_num [endpoint]))] with x lo hi
    exact ⟨lo,hi⟩
  have toMesh : Tendsto parameter (𝓝[>] endpoint) mesh :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,pn.mono (fun _ p => (coordinates p.1 p.2).1)⟩
  refine ⟨A*16^(N+1),by positivity,?_⟩
  filter_upwards [pn,toMesh.eventually err,toMesh.eventually unit_mesh] with x px est cap
  obtain ⟨hp,hx⟩ := coordinates px.1 px.2
  have coordx := physical (parameter x)
  rw [hx] at coordx
  change |F (parameter x)-partialSum N (chord (parameter x))| ≤ _ at est
  rw [extension,if_neg (ne_of_gt px.1),coordx]
  apply est.trans
  have b := pow_le_pow_left₀ (sq_nonneg _) (chord_bounds hp cap).2.1 (N+1)
  rw [← pow_mul,mul_pow] at b
  exact (mul_le_mul_of_nonneg_left b a).trans_eq (by ring)

end
end EdgeTheorem
