import PoleIntervals
import GreenDerivative

/-! Each certified interval contains precisely one real zero of the outer
denominator for every differentiable row-16 tail satisfying the analytic bounds. -/

namespace PoleWitness

open RationalBox GreenBounds PoleIntervals GreenDerivative

noncomputable def denominator (f : ℝ → ℝ) (s : ℝ) := (realOuter s (f s) 0).value

theorem denominator_value (f : ℝ → ℝ) (s v : ℝ) :
    denominator f s = (realOuter s (f s) v).value := by
  simp only [denominator, realOuter, value_indep s (f s) 0 v 15]

def TailOn (a : Site) (f : ℝ → ℝ) : Prop :=
  ∀ x, Contains a.s x → HasDerivAt f (deriv f x) x ∧ Contains ⟨-16,16⟩ (f x) ∧
    Contains ⟨-600,600⟩ (deriv f x)

def Isolated (a : Site) (f : ℝ → ℝ) : Prop :=
  ∃ x, PoleIntervals.interior a.s x ∧ denominator f x = 0 ∧ deriv (denominator f) x < 0 ∧
    AtSite a x (f x) (deriv f x) ∧
    ∀ y, Contains a.s y → denominator f y = 0 → y = x

theorem unique_zero {a : Site} {f : ℝ → ℝ} (hs : signs a = true) (hp : parameters a = true)
    (hab : a.s.lo ≤ a.s.hi) (hf : TailOn a f) : Isolated a f := by
  have hle : (a.s.lo : ℝ) ≤ a.s.hi := by exact_mod_cast hab
  have jets {x : ℝ} (hx : Contains a.s x) :
      HasDerivAt (denominator f) (realOuter x (f x) (deriv f x)).slope x ∧
      AtSite a x (f x) (deriv f x) := by
    obtain ⟨hf',ht,hd⟩ := hf x hx
    have h := parameters_spec hp hx ht hd
    exact ⟨denominator_hasDerivAt hf' h.1,h⟩
  have cont : ContinuousOn (denominator f) (Set.Icc (a.s.lo : ℝ) a.s.hi) :=
    fun _ hx => (jets hx).1.continuousAt.continuousWithinAt
  have decreasing := strictAntiOn_of_deriv_neg (convex_Icc (a.s.lo : ℝ) a.s.hi) cont
    (fun x hx => by
      have hcc : x ∈ Set.Icc (a.s.lo : ℝ) a.s.hi := _root_.interior_subset hx
      obtain ⟨hd,ht⟩ := jets (x := x) hcc
      rw [hd.deriv]; exact ht.2.1)
  obtain ⟨_, tl, dl⟩ := hf _ ⟨le_rfl,hle⟩
  obtain ⟨_, tr, dr⟩ := hf _ ⟨hle,le_rfl⟩
  have lpos : 0 < denominator f a.s.lo := by
    rw [denominator_value f a.s.lo (deriv f a.s.lo)]
    exact (signs_spec hs _ _ tl dl).2.1
  have rneg : denominator f a.s.hi < 0 := by
    rw [denominator_value f a.s.hi (deriv f a.s.hi)]
    exact (signs_spec hs _ _ tr dr).2.2.2
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Ioo' hle cont ⟨rneg,lpos⟩
  have hxc := Set.Ioo_subset_Icc_self hx
  obtain ⟨hd,ht⟩ := jets hxc
  refine ⟨x, hx, hzero, hd.deriv ▸ ht.2.1, ht, ?_⟩
  exact fun y hy he => decreasing.injOn hy hxc (he.trans hzero.symm)

theorem both_intervals (f : ℝ → ℝ) (h₁ : TailOn first f) (h₂ : TailOn second f) :
    Isolated first f ∧ Isolated second f :=
  ⟨unique_zero first_signs first_parameters (by decide +kernel) h₁,
   unique_zero second_signs second_parameters (by decide +kernel) h₂⟩

end PoleWitness
