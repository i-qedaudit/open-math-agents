import EndpointFlux
import EndpointSampling

/-! Accumulation of the certified local errors along the infinite mesh. -/
namespace EndpointQuadrature
open EndpointMesh EndpointMidpoint EndpointDecay EndpointFlux EndpointSampling EndpointConsistency EndpointProfile
open EndpointDiscrete EndpointVariational EndpointParameters EndpointExpansion Real Finset Filter
open scoped Topology
noncomputable section

def grid {h : ℝ} (hh : 0 < h) (cap : h ≤ 1) (j : ℕ) : Cell :=
  ⟨h,j*h+h/2,hh,cap,by nlinarith [mul_nonneg (Nat.cast_nonneg j) hh.le]⟩

private theorem ends {h : ℝ} (hh : 0 < h) (cap : h ≤ 1) (j : ℕ) :
    (grid hh cap j).t+(grid hh cap j).h/2=(j+1:ℕ)*h ∧
    (grid hh cap j).t-(grid hh cap j).h/2=j*h := by
  dsimp [grid]
  push_cast
  constructor <;> ring

private theorem single {h : ℝ} (hh : 0 < h) (cap : h ≤ 1) (j : ℕ) :
    h*density (grid hh cap j) = cell (EndpointDiscrete.weight h) (interior h) (sample h) j+
      (interior h/2)*((sample h j)^2-(sample h (j+1))^2) := by
  unfold density delta average
  rw [(ends hh cap j).1,(ends hh cap j).2]
  simp only [EndpointMesh.weight,grid,U2,EndpointDecay.val,cell,EndpointVariational.diff,sample,(coefficients hh j).1,(coefficients hh j).2]
  field_simp
  ring

private theorem increment {h : ℝ} (hh : 0 < h) (cap : h ≤ 1) (j : ℕ) :
    h*gradient (grid hh cap j) =
      val flux ((j+1:ℕ)*h)-val flux (j*h)+h^2*(val correction ((j+1:ℕ)*h)-val correction (j*h)) := by
  unfold EndpointFlux.gradient delta
  rw [(ends hh cap j).1,(ends hh cap j).2]
  change h*((_-_)/h+h^2*((_-_)/h))=_
  field_simp

private theorem finite {h : ℝ} (hh : 0 < h) (cap : h ≤ 1) (n : ℕ) :
    (∑ j∈range n,h*(density (grid hh cap j)-gradient (grid hh cap j))) =
    (∑ j∈range n,cell (EndpointDiscrete.weight h) (interior h) (sample h) j)+
    interior h/2*((sample h 0)^2-(sample h n)^2)-
    (val flux (n*h)-val flux 0+h^2*(val correction (n*h)-val correction 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih,mul_sub h (density (grid hh cap n)) (EndpointFlux.gradient (grid hh cap n)),single hh cap,increment hh cap]
    ring

private theorem mesh_weight {h : ℝ} (hh : 0 < h) (cap : h ≤ 1) (n : ℕ) :
    (∑ j∈range n,h*EndpointMesh.weight (grid hh cap j)) ≤ exp 1 := by
  have pt (j : ℕ) : h*EndpointMesh.weight (grid hh cap j)=exp (h/2)*(h*exp (-(((j:ℝ)+1)*h))) := by
    change h*exp (-(j*h+h/2))=_
    rw [mul_left_comm,← exp_add]
    congr 2
    ring
  simp_rw [pt]
  rw [← mul_sum,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (mesh_mass h n) (exp_pos _).le).trans ((mul_one _).le.trans (exp_le_exp.mpr (by linarith)))

theorem sampled_expansion : ∃ A : ℝ, 0 ≤ A ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 →
    |energy (EndpointDiscrete.weight h) (interior h) (interior h/2) (sample h)-
      (constant+energyCoefficient*h^2)| ≤ A*h^4 := by
  obtain ⟨A,p,e⟩ := cell_error
  refine ⟨A*exp 1,mul_nonneg p (exp_pos _).le,fun {h} hh cap => ?_⟩
  have bound (n : ℕ) : |∑ j∈range n,h*(density (grid hh cap j)-gradient (grid hh cap j))| ≤ A*exp 1*h^4 := by
    apply (abs_sum_le_sum_abs _ _).trans
    have pt (j : ℕ) : |h*(density (grid hh cap j)-gradient (grid hh cap j))| ≤
        A*h^4*(h*EndpointMesh.weight (grid hh cap j)) := by
      rw [abs_mul,abs_of_pos hh]
      exact (mul_le_mul_of_nonneg_left (e (grid hh cap j)) hh.le).trans_eq (by dsimp [grid]; ring)
    apply (sum_le_sum (fun j _ => pt j)).trans
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (mesh_weight hh cap n) (by positivity)).trans_eq (by ring)
  have advance : Tendsto (fun n : ℕ => (n:ℝ)*h) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hh
  obtain ⟨nonneg,b,_⟩ := weight_bounds hh
  have summ := (cell_summable (fun i => (nonneg i).le) b (summable_sample hh) (m:=interior h)).hasSum.tendsto_sum_nat
  have s := (EndpointVariational.vanishes (summable_sample hh)).pow 2
  have f := ((EndpointDecay.vanishes flux).comp advance).sub_const (val flux 0)
  have q := ((EndpointDecay.vanishes correction).comp advance).sub_const (val correction 0)
  have total := (summ.add ((s.const_sub ((sample h 0)^2)).const_mul (interior h/2))).sub (f.add (q.const_mul (h^2)))
  have result := le_of_tendsto' total.abs (fun n => (finite hh cap n) ▸ bound n)
  rw [EndpointFlux.boundary.1,EndpointFlux.boundary.2] at result
  apply le_of_eq_of_le _ result
  unfold energy
  congr 1
  ring

theorem capacity_expansion : ∃ K : ℝ, 0 ≤ K ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 →
    |capacity h-(constant+energyCoefficient*h^2)| ≤ K*h^4 := by
  obtain ⟨A,p,e⟩ := sampled_expansion
  refine ⟨(4/normalizer)^2+A,add_nonneg (sq_nonneg _) p,fun {h} hh cap => ?_⟩
  have a := sampling_error hh cap
  have b := e hh cap
  exact (abs_sub_le (capacity h) _ _).trans ((add_le_add a b).trans_eq (by ring))

theorem endpoint_expansion : ∃ M : ℝ, 0 ≤ M ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 →
    |EndpointJacobi.value (size h)-limitValue-linearCoefficient*(1+2*location (size h))| ≤
      M*(1+2*location (size h))^2 := by
  obtain ⟨K,p,e⟩ := capacity_expansion
  exact ⟨256*(2*K+12),by positivity,fun hh cap => normalized_bound hh cap p (e hh cap)⟩

end
end EndpointQuadrature
