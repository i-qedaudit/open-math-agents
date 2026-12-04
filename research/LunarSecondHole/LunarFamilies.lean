import LunarRational
import LunarDyadic

/-! Scaling limits of all four concrete rational kernels. -/
namespace LunarFamilies
open LunarRenewal LunarKernels LunarLocalLimit LunarDyadic LunarRational LunarProfile Polynomial Finset Filter
open scoped Topology
noncomputable section

def family (K : Kind) : Family where
  v := fun d k => (row K d).coeff k
  c := (Q K).coeff
  start := (P K).eval 1
  bound := ∑ i∈range ((J K).natDegree+1), |(J K).coeff i| *2^i
  rate := 1/16
  bound_nonneg := sum_nonneg (fun _ _ => by positivity)
  rate_pos := by norm_num
  rate_one := by norm_num
  q_pos := by rw [mass_value]; cases K <;> norm_num [Q,extra,Z]
  initial := fun _ hd => LunarRational.initial K hd
  difference := fun _ hd _ hk => recurrence K hd hk
  estimate := by
    intro d hd k
    obtain ⟨pr,inv,tilt⟩ := tilted K hd
    have h := polynomial_bound (J K) (T K d) (zero_coeff K (by omega)) (positive_coeff K d) pr tilt inv
      ((J K).natDegree+1) (by omega) k
    rw [show ratio d=1-(1/16:ℝ)*delta d by unfold ratio; ring] at h
    exact h

def limitValue (K : Kind) (u : ℝ) : ℝ := match K with
  | .full => profile u
  | .first => profile (5*u)/5
  | .singleHead => profile (11*u)/11
  | .doubleHead => profile (21*u)/21

theorem identification (K : Kind) {u : ℝ} (p : 0 < u) :
    (family K).start/(4*mass (family K))*profile (mass (family K)*u)=limitValue K u := by
  have q : mass (family K)=(Q K).eval 1 := mass_value K
  rw [q]
  change (P K).eval 1/(4*(Q K).eval 1)*profile ((Q K).eval 1*u)=_
  have shift' (a : ℝ) (pa : 0 < a) (j : ℕ) : profile ((a/(2:ℝ)^j)*u)=profile (a*u) := by
    have h := shift j (s:=(a/(2:ℝ)^j)*u) (by positivity)
    simpa only [show a/2^j*u*2^j=a*u by field_simp] using h.symm
  cases K <;> norm_num [P,Q,J,Z,entry,extra,limitValue]
  · have s := shift' 1 one_pos 3
    norm_num at s
    exact s
  · have s := shift' 5 (by norm_num) 4
    norm_num at s
    rw [s]
    ring
  · have s := shift' 11 (by norm_num) 5
    norm_num at s
    rw [s]
    ring
  · have s := shift' 21 (by norm_num) 5
    norm_num at s
    rw [s]
    ring

theorem tail_limit (K : Kind) {u : ℕ} (p : 0 < u) :
    Tendsto (fun j => total (family K) (u*2^j)) atTop (𝓝 (limitValue K u)) := by
  rw [← identification K (by exact_mod_cast p)]
  exact summed_limit (family K) p

end
end LunarFamilies
