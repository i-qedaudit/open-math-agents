import LunarLocalLimit
import LunarScales

/-! Summing the local coefficient limit over all cofactor degrees. -/
namespace LunarDyadic
open LunarTracking LunarLocalLimit LunarProfile LunarScales Finset Real Filter
open scoped Topology
noncomputable section

def piece (F : Family) (n d : ℕ) : ℝ := if 7 ≤ d ∧ d+2 ≤ n then
  (n:ℝ)*delta d/4*F.v d (n-(d+2)) else 0
def total (F : Family) (n : ℕ) := ∑ d∈range n,piece F n d
def shifted (F : Family) (u j : ℕ) (l : ℤ) :=
  if 0 ≤ (j:ℤ)-l then piece F (u*2^j) ((j:ℤ)-l).toNat else 0

theorem shift_sum (F : Family) (u j : ℕ) : (∑' l,shifted F u j l)=total F (u*2^j) := by
  apply finite_shift
  intro i hi
  simp [piece,show ¬(7 ≤ i ∧ i+2 ≤ u*2^j) by omega]

theorem scale_id (u j : ℕ) (l : ℤ) (p : 0 ≤ (j:ℤ)-l) :
    ((u*2^j:ℕ):ℝ)*delta ((j:ℤ)-l).toNat=(u:ℝ)*(2:ℝ)^l := by
  push_cast
  rw [delta,one_div,inv_pow,← div_eq_mul_inv,mul_div_assoc]
  congr 1
  rw [← zpow_natCast,← zpow_natCast,Int.toNat_of_nonneg p,← zpow_sub₀ (by norm_num : (2:ℝ)≠0)]
  congr 1
  omega

theorem cap_degree (d : ℕ) : ((d:ℝ)+2)*delta d ≤ 2 := by
  induction d with
  | zero => norm_num [delta]
  | succ d ih =>
    simp only [Nat.cast_succ,delta,pow_succ] at ih ⊢
    have p : 0 ≤ (1/2:ℝ)^d := by positivity
    have m : 0 ≤ (d:ℝ) := by positivity
    nlinarith [mul_nonneg m p]

theorem shifted_limit (F : Family) {u : ℕ} (hu : 0 < u) (l : ℤ) :
    Tendsto (fun j => shifted F u j l) atTop
      (𝓝 ((u*(2:ℝ)^l)/4*(F.start*exp (-mass F*(u*2^l))))) := by
  let d (j : ℕ) := ((j:ℤ)-l).toNat
  let n (j : ℕ) := u*2^j
  have dd : Tendsto d atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [eventually_ge_atTop (t+l.toNat)] with j h
    dsimp [d]
    omega
  have nn : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono (f:=fun j : ℕ => 2^j) (fun j => ?_) (tendsto_pow_atTop_atTop_of_one_lt (by decide))
    dsimp [n]
    nlinarith [Nat.mul_le_mul_right (2^j) (show 1 ≤ u by omega)]
  have nz : ∀ᶠ j : ℕ in atTop, 0 ≤ (j:ℤ)-l := (eventually_ge_atTop l.toNat).mono (fun j h => by omega)
  have phase := nz.mono (fun j h => scale_id u j l h)
  have xp : 0 < (u:ℝ)*(2:ℝ)^l := by positivity
  have local' := row_limit F xp dd nn phase
  apply ((local'.const_mul ((u*(2:ℝ)^l)/4))).congr' _
  have small := ((shifted_degree 2).comp dd).eventually (gt_mem_nhds xp)
  filter_upwards [nz,dd.eventually_ge_atTop 7,phase,small] with j hj hd e gap
  change ((d j:ℝ)+2)*delta (d j) < (u:ℝ)*2^l at gap
  have cmp : (d j:ℝ)+2 < (u*2^j:ℕ) := lt_of_mul_lt_mul_right (a:=delta (d j)) (by dsimp [d] at *; linarith) (delta_pos _).le
  have room : d j+2 ≤ u*2^j := by exact_mod_cast cmp.le
  simp only [shifted,if_pos hj,piece,if_pos (And.intro hd room),e,n,d ]

theorem dominating (F : Family) {u : ℕ} (hu : 0 < u) (j : ℕ) (l : ℤ) :
    ‖shifted F u j l‖ ≤ (F.bound*exp (2*F.rate)/(4*F.rate))*atom (F.rate*u) l := by
  let n := u*2^j
  let d := ((j:ℤ)-l).toNat
  let x := (u:ℝ)*(2:ℝ)^l
  have xp : 0 < x := by dsimp [x]; positivity
  have fr := F.rate_pos
  have fv := F.bound_nonneg
  have goalpos : 0 ≤ (F.bound*exp (2*F.rate)/(4*F.rate))*atom (F.rate*u) l := by
    apply mul_nonneg (by positivity)
    exact term_nonneg (by positivity)
  by_cases hj : 0 ≤ (j:ℤ)-l
  · by_cases good : 7 ≤ d ∧ d+2 ≤ n
    · have phase : (n:ℝ)*delta d=x := scale_id u j l hj
      have ee := F.estimate d good.1 (n-(d+2))
      have cp := decay_base F d
      have basic : 1-F.rate*delta d ≤ exp (-F.rate*delta d) := by
        linarith [add_one_le_exp (-F.rate*delta d)]
      have pow := pow_le_pow_left₀ cp.1 basic (n-(d+2))
      rw [← exp_nat_mul] at pow
      have cap := cap_degree d
      have growth : ((n-(d+2):ℕ):ℝ)*(-F.rate*delta d) ≤ 2*F.rate-F.rate*x := by
        rw [Nat.cast_sub good.2,← phase]
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left cap fr.le]
      have ev := ee.trans (mul_le_mul_of_nonneg_left (pow.trans (exp_le_exp.mpr growth)) fv)
      change ‖if 0 ≤ (j:ℤ)-l then piece F n d else 0‖ ≤ _
      rw [if_pos hj,piece,if_pos good,phase,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ x/4)]
      apply (mul_le_mul_of_nonneg_left ev (by positivity : 0 ≤ x/4)).trans_eq
      rw [exp_sub,atom,term,← mul_assoc F.rate (u:ℝ)]
      dsimp [x]
      rw [exp_neg]
      field_simp
    · change ‖if 0 ≤ (j:ℤ)-l then piece F n d else 0‖ ≤ _
      rw [if_pos hj,piece,if_neg good,norm_zero]
      exact goalpos
  · simpa only [shifted,if_neg hj,norm_zero] using goalpos

theorem summed_limit (F : Family) {u : ℕ} (hu : 0 < u) :
    Tendsto (fun j => total F (u*2^j)) atTop (𝓝 (F.start/(4*mass F)*profile (mass F*u))) := by
  have fr := F.rate_pos
  have mq : 0 < mass F := F.q_pos
  have h := tendsto_tsum_of_dominated_convergence
    ((summable_atom (show 0 < F.rate*(u:ℝ) by positivity)).mul_left (F.bound*exp (2*F.rate)/(4*F.rate)))
    (shifted_limit F hu) (Eventually.of_forall (dominating F hu))
  have eq (l : ℤ) : (u*(2:ℝ)^l)/4*(F.start*exp (-mass F*(u*2^l)))=
      F.start/(4*mass F)*atom (mass F*u) l := by
    unfold atom term
    rw [show -mass F*(u*2^l)=-(mass F*u*2^l) by ring]
    field_simp
  simp_rw [eq] at h
  rw [tsum_mul_left,sum_atom (by positivity)] at h
  exact h.congr (fun j => shift_sum F u j)

end
end LunarDyadic
