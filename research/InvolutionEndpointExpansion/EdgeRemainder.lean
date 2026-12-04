import Mathlib

/-! Remainder estimates on the positive mesh, including algebra of truncated power series. -/
namespace EdgeRemainder
open Real Filter Set Polynomial PowerSeries
open scoped Topology Polynomial
noncomputable section

def mesh : Filter ℝ := 𝓝[>] 0
def Small (n : ℕ) (f : ℝ → ℝ) := ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ h in mesh, |f h| ≤ A*h^(2*n)

theorem positive : ∀ᶠ h in mesh, 0 < h := self_mem_nhdsWithin
theorem unit_mesh : ∀ᶠ h in mesh, h ≤ 1 :=
  (show Tendsto id mesh (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).eventually
    (Iic_mem_nhds (by norm_num : (0:ℝ)<1))

theorem zero_small (n : ℕ) : Small n (fun _ => 0) :=
  ⟨0,le_rfl,Eventually.of_forall (fun h => by simp)⟩

theorem bounded_of_limit {f : ℝ → ℝ} {v : ℝ} (t : Tendsto f mesh (𝓝 v)) : Small 0 f := by
  refine ⟨|v|+1,by positivity,?_⟩
  filter_upwards [t.abs.eventually (Iio_mem_nhds (show |v| < |v|+1 by linarith))] with h hh
  simpa using (le_of_lt hh)

theorem Small.add {n : ℕ} {f g : ℝ → ℝ} (a : Small n f) (b : Small n g) : Small n (fun h => f h+g h) := by
  obtain ⟨A,p,ea⟩ := a
  obtain ⟨B,q,eb⟩ := b
  refine ⟨A+B,add_nonneg p q,?_⟩
  filter_upwards [ea,eb] with h ha hb
  exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))

theorem Small.neg {n : ℕ} {f : ℝ → ℝ} (a : Small n f) : Small n (fun h => -f h) := by
  simpa only [Small,abs_neg] using a

theorem Small.multiply {n m : ℕ} {f g : ℝ → ℝ} (a : Small n f) (b : Small m g) :
    Small (n+m) (fun h => f h*g h) := by
  obtain ⟨A,p,ea⟩ := a
  obtain ⟨B,q,eb⟩ := b
  refine ⟨A*B,mul_nonneg p q,?_⟩
  filter_upwards [positive,ea,eb] with h hh ha hb
  rw [abs_mul]
  apply (mul_le_mul ha hb (abs_nonneg _) (mul_nonneg p (pow_nonneg hh.le _))).trans_eq
  rw [Nat.mul_add,pow_add]
  ring

theorem Small.bounded {n : ℕ} {f : ℝ → ℝ} (a : Small n f) : Small 0 f := by
  obtain ⟨A,p,ea⟩ := a
  refine ⟨A,p,?_⟩
  filter_upwards [positive,unit_mesh,ea] with h hh cap ha
  simpa using ha.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ hh.le cap (n:=2*n)) p)

theorem Small.congr {n : ℕ} {f g : ℝ → ℝ} (a : Small n f) (eq : ∀ᶠ h in mesh, f h=g h) : Small n g := by
  obtain ⟨A,p,e⟩ := a
  exact ⟨A,p,by filter_upwards [e,eq] with h ha he; simpa only [← he] using ha⟩

theorem poly_bounded (p : ℝ[X]) : Small 0 (fun h : ℝ => p.eval (h^2)) := by
  apply bounded_of_limit (v:=p.eval (0^2))
  exact (p.continuous.comp (continuous_id.pow 2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem poly_small {n : ℕ} (p : ℝ[X]) (vanish : ∀ k<n, p.coeff k=0) : Small n (fun h => p.eval (h^2)) := by
  obtain ⟨q,eq⟩ := Polynomial.X_pow_dvd_iff.mpr vanish
  have hpow : Small n (fun h : ℝ => h^(2*n)) := by
    refine ⟨1,zero_le_one,?_⟩
    filter_upwards [positive] with h hh
    simp [abs_of_nonneg (pow_nonneg hh.le _)]
  have term := hpow.multiply (poly_bounded q)
  simp only [Nat.add_zero] at term
  apply term.congr (Eventually.of_forall fun h => ?_)
  simp [eq,← pow_mul]

def evalTrunc (n : ℕ) (p : PowerSeries ℝ) (h : ℝ) := (p.trunc n).eval (h^2)
def Fits (n : ℕ) (f : ℝ → ℝ) (p : PowerSeries ℝ) := Small n (fun h => f h-evalTrunc n p h)

theorem exact_trunc (n : ℕ) (p : PowerSeries ℝ) : Fits n (evalTrunc n p) p := by
  simpa only [Fits,sub_self] using zero_small n

theorem eval_sum (n : ℕ) (p : PowerSeries ℝ) (h : ℝ) :
    evalTrunc n p h = ∑ j∈Finset.range n,h^(2*j)*p.coeff j := by
  rw [evalTrunc,PowerSeries.trunc_apply,Polynomial.eval_finsetSum,Finset.range_eq_Ico]
  apply Finset.sum_congr rfl
  intro j _
  simp [Polynomial.eval_monomial,← pow_mul,mul_comm]

theorem fits_constant (n : ℕ) (c : ℝ) : Fits (n+1) (fun _ => c) (PowerSeries.C c) := by
  simpa only [Fits,evalTrunc,PowerSeries.trunc_C,Polynomial.eval_C,sub_self] using zero_small (n+1)

theorem Fits.bounded {n : ℕ} {f : ℝ → ℝ} {P : PowerSeries ℝ} (a : Fits n f P) : Small 0 f := by
  have b := (Small.bounded a).add (poly_bounded (P.trunc n))
  simpa only [evalTrunc,sub_add_cancel] using b

theorem Fits.add {n : ℕ} {f g : ℝ → ℝ} {P Q : PowerSeries ℝ} (a : Fits n f P) (b : Fits n g Q) :
    Fits n (fun h => f h+g h) (P+Q) := by
  apply (Small.add a b).congr (Eventually.of_forall fun h => ?_)
  simp only [evalTrunc,map_add,Polynomial.eval_add]
  ring

theorem Fits.neg {n : ℕ} {f : ℝ → ℝ} {P : PowerSeries ℝ} (a : Fits n f P) : Fits n (fun h => -f h) (-P) := by
  apply (Small.neg a).congr (Eventually.of_forall fun h => ?_)
  simp only [evalTrunc,map_neg,Polynomial.eval_neg]
  ring

theorem Fits.multiply {n : ℕ} {f g : ℝ → ℝ} {P Q : PowerSeries ℝ} (a : Fits n f P) (b : Fits n g Q) :
    Fits n (fun h => f h*g h) (P*Q) := by
  let p := P.trunc n
  let q := Q.trunc n
  have vanish (k : ℕ) (hk : k<n) : (p*q-(P*Q).trunc n).coeff k=0 := by
    rw [Polynomial.coeff_sub,PowerSeries.coeff_trunc,if_pos hk]
    apply sub_eq_zero.mpr
    rw [← Polynomial.coeff_coe,Polynomial.coe_mul]
    exact (PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc P Q hk).symm
  have poly := poly_small _ vanish
  have first := Small.multiply a b.bounded
  have second := Small.multiply (poly_bounded p) b
  simp only [Nat.zero_add,Nat.add_zero] at first second
  apply ((first.add second).add poly).congr (Eventually.of_forall fun h => ?_)
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,evalTrunc,p,q]
  ring

theorem Fits.pow {n : ℕ} {f : ℝ → ℝ} {P : PowerSeries ℝ} (a : Fits (n+1) f P) (j : ℕ) :
    Fits (n+1) (fun h => (f h)^j) (P^j) := by
  induction j with
  | zero => simpa using fits_constant n 1
  | succ j ih => simpa only [pow_succ] using ih.multiply a

theorem Fits.finsetSum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (P : ι → PowerSeries ℝ)
    (a : ∀ i∈s,Fits (n+1) (f i) (P i)) :
    Fits (n+1) (fun h => ∑ i∈s,f i h) (∑ i∈s,P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fits_constant n 0
  | insert k s hk ih =>
    simpa only [Finset.sum_insert hk] using (a k (Finset.mem_insert_self _ _)).add (ih (fun i hi => a i (Finset.mem_insert_of_mem hi)))

theorem Fits.same {n : ℕ} {f g : ℝ → ℝ} {P Q : PowerSeries ℝ} (a : Fits n f P) (b : Fits n g Q)
    (same : P.trunc n=Q.trunc n) : Small n (fun h => f h-g h) := by
  apply (Small.add a (Small.neg b)).congr (Eventually.of_forall fun h => ?_)
  simp only [evalTrunc,same]
  ring

end
end EdgeRemainder
