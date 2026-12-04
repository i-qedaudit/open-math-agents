import KaprekarMomentLimits
import KaprekarMomentExamples

/-! Sampling two different output values, with the exceptional ternary rate. -/
namespace KaprekarMomentSampling
open Polynomial Filter KaprekarMomentFormula KaprekarMomentLeading KaprekarMomentLimits
open KaprekarMomentPairs KaprekarImageCodes
open scoped Topology

def population (b m : ℕ) := (m+(b-1)).choose (b-1)

noncomputable def probability {b : ℕ} (hb : 2≤b) (w : ℕ) : ℚ :=
  (collisions hb w : ℚ) / (population b (w/2)).choose 2

private theorem twice (n : ℕ) : 2*n.choose 2+n=n^2 := by
  cases n with
  | zero => decide
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    simp only [Nat.choose_one_right] at h
    nlinarith

private theorem denom (n : ℕ) : (n:ℚ)^2-n=2*(n.choose 2:ℚ) := by
  have h : 2*(n.choose 2:ℚ)+n=(n:ℚ)^2 := by exact_mod_cast twice n
  linarith

theorem probability_ratio {b : ℕ} (hb : 2≤b) (w : ℕ) :
    probability hb w=((formula b (w/2) 2:ℚ)-population b (w/2)) /
      ((population b (w/2):ℚ)^2-population b (w/2)) := by
  let v:=population b (w/2)
  have e : 2*(collisions hb w:ℚ)+(v:ℚ)=(formula b (w/2) 2:ℚ) := by exact_mod_cast distinct_pairs hb w
  have diff : (formula b (w/2) 2:ℚ)-v=2*(collisions hb w:ℚ) := by linarith
  change _=(_-(v:ℚ))/(_-v)
  rw [diff,denom]
  unfold probability
  exact (mul_div_mul_left _ _ (by norm_num : (2:ℚ)≠0)).symm

private theorem diagonal {b : ℕ} (hb : 2≤b) {j : ℕ} (lt : j<b-1) :
    Tendsto (fun m : ℕ => (m:ℚ)^j/(population b m : ℚ)) atTop (𝓝 0) := by
  let p : ℚ[X] := (X+C 2)^j
  let q:=momentPoly b 1
  have deg : q.natDegree=b-1 := by
    dsimp only [q]
    rw [(leading_term hb (by decide : 1≤1)).1]
    unfold KaprekarMomentGeometry.degree KaprekarFiberFactors.interior rank half
    omega
  have gap : p.degree<q.degree := degree_lt_degree (by simpa only [p,natDegree_pow,natDegree_X_add_C,mul_one,deg] using lt)
  have lim := (Polynomial.div_tendsto_atTop_zero_of_degree_lt p q gap).comp (tendsto_natCast_atTop_atTop (R:=ℚ))
  apply (tendsto_add_atTop_iff_nat 2).mp
  simpa [q,p,Function.comp_def,polynomial_value,first_moment hb,population] using lim

theorem distinct_limit {b : ℕ} (hb : 4≤b) {e : ℕ} (he : e≤1) :
    Tendsto (fun m : ℕ => (m:ℚ)^rank b * probability (by omega : 2≤b) (2*m+e))
      atTop (𝓝 (collisionConstant b)) := by
  have hb' : 2≤b := by omega
  have dr := diagonal hb' (j:=rank b) (by unfold rank; omega)
  have dc := diagonal hb' (j:=0) (by omega)
  have lim := ((collision_limit hb').sub dr).div
    ((tendsto_const_nhds (x:=(1:ℚ))).sub dc) (by norm_num)
  simp only [sub_zero,div_one] at lim
  apply lim.congr'
  filter_upwards with m
  rw [probability_ratio,show (2*m+e)/2=m by omega]
  let v : ℚ := population b m
  let s : ℚ := formula b m 2
  let x : ℚ := (m:ℚ)^rank b
  change (x*s/v^2-x/v)/(1-(m:ℚ)^0/v)=x*((s-v)/(v^2-v))
  rw [pow_zero]
  by_cases zz : v=0
  · simp [zz]
  by_cases oo : v=1
  · simp [oo]
  have vs : v-1≠0 := sub_ne_zero.mpr oo
  have v2 : v^2-v≠0 := by simpa only [mul_sub,mul_one,pow_two] using mul_ne_zero zz vs
  have inv : 1-1/v≠0 := by
    intro h; apply oo; field_simp [zz] at h; linarith
  field_simp

theorem ternary_limit {e : ℕ} (he : e≤1) :
    Tendsto (fun m : ℕ => (m:ℚ)^3 * probability (b:=3) (by decide) (2*m+e)) atTop (𝓝 16) := by
  let q:=momentPoly 3 1
  let num : ℚ[X] := (X+C 2)^3*(C 4*X+C 6)
  let den : ℚ[X] := q^2-q
  have deg : q.natDegree=2 := (leading_term (b:=3) (k:=1) (by decide) (by decide)).1
  have lc : q.leadingCoeff=1/2 := by
    dsimp only [q]
    rw [(leading_term (b:=3) (k:=1) (by decide) (by decide)).2]
    norm_num [lead,KaprekarMomentGeometry.degree,rank,KaprekarFiberFactors.interior,half,Nat.factorial]
  have gap : q.natDegree<(q^2).natDegree := by rw [natDegree_pow,deg]; decide
  have ndeg : num.natDegree=4 := by
    have lin : (C (4:ℚ)*X+C 6).natDegree=1 := by compute_degree!
    dsimp only [num]
    rw [natDegree_mul (pow_ne_zero _ (X_add_C_ne_zero _)) (ne_zero_of_natDegree_gt (by omega : 0<(C (4:ℚ)*X+C 6).natDegree)),
      natDegree_pow,natDegree_X_add_C,lin]
  have ddeg : den.natDegree=4 := by dsimp only [den]; rw [natDegree_sub_eq_left_of_natDegree_lt gap,natDegree_pow,deg]
  have nl : num.leadingCoeff=4 := by
    have lin : (C (4:ℚ)*X+C 6).leadingCoeff=4 := by
      rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree (by compute_degree!)),leadingCoeff_mul]; simp
    simp [num,leadingCoeff_pow,leadingCoeff_X_add_C,lin]
  have dl : den.leadingCoeff=(1/2:ℚ)^2 := by dsimp only [den]; rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree gap),leadingCoeff_pow,lc]
  have eqd : num.degree=den.degree := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (by omega : 0<num.natDegree)),
        degree_eq_natDegree (ne_zero_of_natDegree_gt (by omega : 0<den.natDegree)),ndeg,ddeg]
  have lim := (Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq num den eqd).comp
    (tendsto_natCast_atTop_atTop (R:=ℚ))
  rw [nl,dl] at lim
  norm_num at lim
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply lim.congr'
  filter_upwards with n
  change num.eval (n:ℚ)/den.eval (n:ℚ)=((n+2:ℕ):ℚ)^3*probability _ _
  have m : (2*(n+2)+e)/2=n+2 := by omega
  rw [probability,KaprekarMomentExamples.ternary,m,if_pos (by omega)]
  let v := population 3 (n+2)
  have qe : q.eval (n:ℚ)=(v:ℚ) := by rw [show q=momentPoly 3 1 by rfl,polynomial_value,first_moment (by decide)]; rfl
  simp only [num,den,eval_mul,eval_pow,eval_add,eval_sub,eval_C,eval_X,qe,denom]
  have cn : (2*(n+2)-1 : ℕ)=2*n+3 := by omega
  rw [cn]
  push_cast
  change _/(2*(v.choose 2:ℚ))=_*(_/(v.choose 2:ℚ))
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end KaprekarMomentSampling
