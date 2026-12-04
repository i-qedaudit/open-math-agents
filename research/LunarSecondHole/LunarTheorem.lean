import LunarShortRows
import LunarSeparation

/-! Coefficients of the complete generating functions and their nonconvergent ratios. -/
namespace LunarTheorem
open LunarRenewal LunarKernels LunarLocalLimit LunarFamilies LunarFinite LunarDyadic LunarProfile
open LunarShortRows Finset Filter
open scoped Topology
noncomputable section

def value (K : Kind) (m k : ℕ) := if m < 8 then early K m k else (row K (m-1)).coeff k
def count (K : Kind) (n : ℕ) := ∑ m∈range n,(2:ℝ)^(n-(m+1))*value K m (n-(m+1))
def scale (n : ℕ) := (n:ℝ)*delta n
def shortSum (K : Kind) (n : ℕ) := ∑ m∈range 8,(n:ℝ)*delta (m+1)*early K m (n-(m+1))
def largeTerm (K : Kind) (n m : ℕ) := if 8 ≤ m ∧ m+1 ≤ n then
  (n:ℝ)*delta (m+1)*(row K (m-1)).coeff (n-(m+1)) else 0

theorem shift_large (K : Kind) (n : ℕ) : (∑ m∈range n,largeTerm K n m)=total (family K) n := by
  cases n with
  | zero => simp [total]
  | succ n =>
    rw [sum_range_succ',total,sum_range_succ]
    have firstZero : largeTerm K (n+1) 0=0 := by simp [largeTerm]
    have lastZero : piece (family K) (n+1) n=0 := by
      rw [piece,if_neg (by omega)]
    rw [firstZero,lastZero,add_zero,add_zero]
    apply sum_congr rfl
    intro i _
    by_cases good : 7 ≤ i ∧ i+2 ≤ n+1
    · have alt : 8 ≤ i+1 ∧ i+1+1 ≤ n+1 := by omega
      rw [largeTerm,piece,if_pos alt,if_pos good,Nat.add_sub_cancel]
      change _=((n+1:ℕ):ℝ)*delta i/4*(row K i).coeff (n+1-(i+2))
      rw [delta,delta,pow_add]
      ring
    · simp only [largeTerm,piece,if_neg good,if_neg (by omega : ¬(8 ≤ i+1 ∧ i+1+1 ≤ n+1))]

theorem split_total (K : Kind) (f : ℕ → ℕ → ℝ) {n : ℕ} (ge : 8 ≤ n) :
    scale n*(∑ m∈range n,(2:ℝ)^(n-(m+1))*(if m<8 then f m (n-(m+1)) else (row K (m-1)).coeff (n-(m+1))))=
    total (family K) n+∑ m∈range 8,(n:ℝ)*delta (m+1)*f m (n-(m+1)) := by
  rw [mul_sum,← shift_large]
  let p (m : ℕ) := if m<8 then (n:ℝ)*delta (m+1)*f m (n-(m+1)) else 0
  have small : ∑ m∈range 8,p m=∑ m∈range n,p m := by
    apply sum_subset (range_mono ge)
    intro m _ hm
    simp [p,show ¬m<8 by simpa using hm]
  have short : (∑ m∈range 8,p m)=∑ m∈range 8,(n:ℝ)*delta (m+1)*f m (n-(m+1)) := by
    apply sum_congr rfl
    intro i hi
    simp [p,mem_range.mp hi]
  rw [← short,small,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have room : i+1 ≤ n := by have := mem_range.mp hi; omega
  have fac : delta n*2^(n-(i+1))=delta (i+1) := by
    rw [delta,delta,one_div,inv_pow,inv_pow,show (2:ℝ)^n=2^(n-(i+1))*2^(i+1) by rw [← pow_add,Nat.sub_add_cancel room]]
    field_simp
  by_cases cut : i<8
  · simp only [largeTerm,if_neg (by omega : ¬(8 ≤ i ∧ i+1 ≤ n)),p,if_pos cut,zero_add,scale]
    linear_combination (n:ℝ)*f i (n-(i+1))*fac
  · have large : 8 ≤ i ∧ i+1 ≤ n := ⟨by omega,room⟩
    simp only [largeTerm,if_pos large,p,if_neg cut,add_zero,scale]
    linear_combination (n:ℝ)*(row K (i-1)).coeff (n-(i+1))*fac

theorem normalize (K : Kind) {n : ℕ} (ge : 8 ≤ n) : scale n*count K n=total (family K) n+shortSum K n :=
  split_total K (early K) ge

theorem shortSum_vanish (K : Kind) : Tendsto (shortSum K) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (range 8) (fun m _ => finite_vanish (early_geo K m) (m+1))
  unfold shortSum
  simpa only [sum_const_zero] using h

theorem length_tendsto {u : ℕ} (hu : 0 < u) : Tendsto (fun j : ℕ => u*2^j) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun j : ℕ => 2^j) _ (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  intro j
  nlinarith [Nat.mul_le_mul_right (2^j) (show 1≤u by omega)]

theorem coefficient_limit (K : Kind) {u : ℕ} (hu : 0 < u) :
    Tendsto (fun j : ℕ => scale (u*2^j)*count K (u*2^j)) atTop (𝓝 (limitValue K u)) := by
  have base := (tail_limit K hu).add ((shortSum_vanish K).comp (length_tendsto hu))
  rw [add_zero] at base
  apply base.congr' _
  filter_upwards [(length_tendsto hu).eventually_ge_atTop 8] with j ge
  exact (normalize K ge).symm

def firstRatio (n : ℕ) := count .first n/count .full n
def secondRatio (n : ℕ) := (count .singleHead n+count .doubleHead n)/count .full n

theorem ratio_limits {u : ℕ} (hu : 0 < u) :
    Tendsto (fun j : ℕ => firstRatio (u*2^j)) atTop (𝓝 (LunarSeparation.first u)) ∧
    Tendsto (fun j : ℕ => secondRatio (u*2^j)) atTop (𝓝 (LunarSeparation.second u)) := by
  have base := coefficient_limit .full hu
  have nonzero : limitValue .full (u:ℝ) ≠ 0 := (positive (show 0 < (u:ℝ) by exact_mod_cast hu)).ne'
  have nz (j : ℕ) : scale (u*2^j) ≠ 0 := (mul_pos (by positivity : 0 < ((u*2^j:ℕ):ℝ)) (delta_pos _)).ne'
  have cancel (n : ℕ) (hn : scale n≠0) (f g : ℝ) : (scale n*f)/(scale n*g)=f/g := mul_div_mul_left f g hn
  constructor
  · have h := (coefficient_limit .first hu).div base nonzero
    have e : limitValue .first (u:ℝ)/limitValue .full u=LunarSeparation.first u := by unfold limitValue LunarSeparation.first; ring
    rw [e] at h
    exact h.congr (fun j => cancel _ (nz j) _ _)
  · have h := ((coefficient_limit .singleHead hu).add (coefficient_limit .doubleHead hu)).div base nonzero
    apply h.congr
    intro j
    change (scale _*count .singleHead (u*2^j)+scale _*count .doubleHead (u*2^j))/(scale _*count .full (u*2^j))=_
    rw [← mul_add]
    exact cancel _ (nz j) _ _

theorem both_diverge : (¬∃ c, Tendsto firstRatio atTop (𝓝 c)) ∧ (¬∃ c, Tendsto secondRatio atTop (𝓝 c)) := by
  obtain ⟨a,b,c,d⟩ := LunarSeparation.separation
  have one := ratio_limits (u:=1) (by decide)
  have three := ratio_limits (u:=3) (by decide)
  simp only [Nat.cast_one,one_mul] at one
  exact ⟨LunarSeparation.no_limit (a.trans b).ne one.1 three.1,
    LunarSeparation.no_limit (c.trans d).ne one.2 three.2⟩

end
end LunarTheorem
