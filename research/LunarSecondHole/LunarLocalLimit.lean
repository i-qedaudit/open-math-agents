import LunarTracking

/-! Dyadic scaling limit for the delayed coefficients when the cofactor degree grows. -/
namespace LunarLocalLimit
open LunarTracking Real Filter Finset
open scoped Topology
noncomputable section

def delta (d : ℕ) : ℝ := (1/2)^d

structure Family where
  v : ℕ → ℕ → ℝ
  c : ℕ → ℝ
  start : ℝ
  bound : ℝ
  rate : ℝ
  bound_nonneg : 0 ≤ bound
  rate_pos : 0 < rate
  rate_one : rate ≤ 1
  q_pos : 0 < ∑ i∈range 6,c i
  initial : ∀ d, 7 ≤ d → v d 6=start
  estimate : ∀ d, 7 ≤ d → ∀ k, |v d k| ≤ bound*(1-rate*delta d)^k
  difference : ∀ d, 7 ≤ d → ∀ k, 6 ≤ k →
    v d (k+1)-v d k = -delta d*∑ i∈range 6,c i*delayed (v d) (d+i) (k+1)

def mass (F : Family) := ∑ i∈range 6,F.c i

theorem delta_pos (d : ℕ) : 0 < delta d := by unfold delta; positivity
theorem delta_le (d : ℕ) : delta d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem delta_limit : Tendsto delta atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
theorem scaled_degree : Tendsto (fun d : ℕ => (d:ℝ)*delta d) atTop (𝓝 0) :=
  tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
theorem shifted_degree (C : ℝ) : Tendsto (fun d : ℕ => ((d:ℝ)+C)*delta d) atTop (𝓝 0) := by
  simpa only [add_mul,zero_add,mul_zero,add_zero] using scaled_degree.add (delta_limit.const_mul C)

theorem decay_base (F : Family) (d : ℕ) : 0 ≤ 1-F.rate*delta d ∧ 1-F.rate*delta d ≤ 1 := by
  constructor
  · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (delta_le d) F.rate_pos.le).trans (by simpa using F.rate_one))
  · linarith [mul_nonneg F.rate_pos.le (delta_pos d).le]

theorem uniform (F : Family) {d : ℕ} (hd : 7 ≤ d) (k : ℕ) : |F.v d k| ≤ F.bound := by
  apply (F.estimate d hd k).trans
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (decay_base F d).1 (decay_base F d).2) F.bound_nonneg).trans_eq (mul_one _)

theorem row_limit (F : Family) {d n : ℕ → ℕ} {x : ℝ} (pos : 0 < x)
    (dd : Tendsto d atTop atTop) (nn : Tendsto n atTop atTop)
    (phase : ∀ᶠ j in atTop, (n j:ℝ)*delta (d j)=x) :
    Tendsto (fun j => F.v (d j) (n j-(d j+2))) atTop (𝓝 (F.start*exp (-mass F*x))) := by
  let q := mass F
  let W := ∑ i∈range 6,|F.c i|
  let b (j : ℕ) := (d j:ℝ)+12
  let r (j : ℕ) := 1-delta (d j)*q
  have qpos : 0 < q := F.q_pos
  have Wp : 0 ≤ W := sum_nonneg (fun _ _ => abs_nonneg _)
  have bd : Tendsto (fun j => b j*delta (d j)) atTop (𝓝 0) := (shifted_degree 12).comp dd
  have sm : Tendsto (fun j => delta (d j)*q) atTop (𝓝 0) := by simpa using (delta_limit.comp dd).mul_const q
  have cap := sm.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  have space : ∀ᶠ j : ℕ in atTop, 6+d j+6 ≤ n j-(d j+2) := by
    have small := ((shifted_degree 14).comp dd).eventually (gt_mem_nhds (half_pos pos))
    filter_upwards [small,phase] with j h e
    change ((d j:ℝ)+14)*delta (d j) < x/2 at h
    have cmp : (d j:ℝ)*2+14 < (n j:ℝ) := lt_of_mul_lt_mul_right (a:=delta (d j)) (by nlinarith) (delta_pos _).le
    have nat : d j*2+14 < n j := by exact_mod_cast cmp
    omega
  have errlimit : Tendsto (fun j => b j*delta (d j)*(F.bound*W+|F.start| *q)+
      x*(b j*delta (d j))*(F.bound*W^2)+|F.start| *(b j*delta (d j))*q) atTop (𝓝 0) := by
    simpa using ((bd.mul_const _).add ((bd.const_mul x).mul_const (F.bound*W^2))).add
      ((bd.const_mul |F.start|).mul_const q)
  have err : Tendsto (fun j => F.v (d j) (n j-(d j+2))-F.start*(r j)^(n j)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ errlimit
    filter_upwards [phase,cap,space,dd.eventually_ge_atTop 7] with j ph cp ns ds
    change delta (d j)*q < 1 at cp
    have rp : 0 ≤ r j := sub_nonneg.mpr cp.le
    have ru : r j ≤ 1 := by dsimp [r]; linarith [mul_nonneg (delta_pos (d j)).le qpos.le]
    have e := tracking (show 0 < d j by omega) (delta_pos _).le F.bound_nonneg (uniform F ds)
      (F.difference _ ds) qpos.le cp.le ns
    dsimp only at e
    rw [F.initial _ ds] at e
    have expn : n j-(d j+2)+(d j+2)=n j := by omega
    have drop : |(r j)^(n j-(d j+2))-(r j)^n j| ≤ ((d j:ℝ)+2)*(delta (d j)*q) := by
      have prod : (r j)^(n j-(d j+2))*(r j)^(d j+2)=(r j)^n j := by rw [← pow_add,expn]
      rw [show (r j)^(n j-(d j+2))-(r j)^n j=(r j)^(n j-(d j+2))*(1-(r j)^(d j+2)) by rw [mul_sub,mul_one,prod],abs_mul,abs_of_nonneg (pow_nonneg rp _)]
      apply (mul_le_mul_of_nonneg_right (pow_le_one₀ rp ru) (abs_nonneg _)).trans
      rw [one_mul]
      exact (power_loss rp ru (d j+2)).trans_eq (by dsimp [r]; push_cast; ring)
    rw [Real.norm_eq_abs]
    apply (abs_sub_le _ (F.start*r j^(n j-(d j+2))) _).trans
    rw [← mul_sub,abs_mul]
    have inc := add_le_add e (mul_le_mul_of_nonneg_left drop (abs_nonneg F.start))
    have index : ((n j-(d j+2):ℕ):ℝ) ≤ n j := by exact_mod_cast Nat.sub_le (n j) (d j+2)
    change _ ≤ _ + _ + _ at inc
    apply inc.trans
    dsimp [b,q,W,mass] at *
    push_cast
    have bv := F.bound_nonneg
    nlinarith only [mul_le_mul_of_nonneg_right index (show 0 ≤ delta (d j)^2*(F.bound*(∑ i∈range 6, |F.c i|)^2*((d j:ℝ)+12)) by positivity),
      congrArg (fun v : ℝ => v*delta (d j)*((d j:ℝ)+12)*(F.bound*(∑ i∈range 6, |F.c i|)^2)) ph,
      mul_nonneg (abs_nonneg F.start) (mul_nonneg (delta_pos (d j)).le F.q_pos.le)]
  have power : Tendsto (fun j => (r j)^(n j)) atTop (𝓝 (exp (-q*x))) := by
    have u := (Real.tendsto_one_add_div_pow_exp (-q*x)).comp nn
    apply u.congr' _
    filter_upwards [phase,nn.eventually_ge_atTop 1] with j h hn
    change (1+(-q*x)/(n j:ℝ))^(n j)=(r j)^(n j)
    congr 1
    rw [← h]
    dsimp [r]
    field_simp
    ring
  simpa only [sub_add_cancel,zero_add] using err.add (power.const_mul F.start)

end
end LunarLocalLimit
