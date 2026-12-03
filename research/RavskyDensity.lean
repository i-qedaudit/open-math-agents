import RavskyCounts
import RavskyRows

/-! Normal order of the coprime approximation width defined in Mathematics Stack
Exchange question 447334. We count the exceptional endpoints in natural order. -/

namespace RavskyDensity

open RavskyWindows RavskyRows RavskyCounts RavskyMoments OMA.S_mse_447334 Finset Filter Real
open scoped Topology BigOperators

/-- Endpoints n from 3 through N whose width differs from log log n by a
relative error greater than ε. -/
noncomputable def outliers (ε : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 3 N).filter (fun n => ε < |(d n:ℝ)/L n-1|)

private def spread (E : Finset ℕ) (H : ℕ) :=
  E.biUnion (fun m => (range H).image (fun k => m+k))

private theorem spread_card (E : Finset ℕ) (H : ℕ) : (spread E H).card ≤ E.card*H := by
  calc
    _ ≤ ∑ m ∈ E, ((range H).image (fun k => m+k)).card := card_biUnion_le
    _ ≤ ∑ _m ∈ E,H := sum_le_sum (fun _ _ => card_image_le.trans_eq (card_range H))
    _ = _ := by simp

private theorem close_window {n lo hi : ℕ} {U : ℝ} (lp : 0<lo) (lh : lo≤hi) (hn : hi≤n)
    (upper : ∀ a b, Block a b hi → ∃ i : Fin hi, U ≤ (a+i.val).primeFactors.card)
    (typ : ∀ m, n-hi < m → m≤n →
      lo ≤ (m.primeFactors.filter (hi≤·)).card ∧ (m.primeFactors.card:ℝ)<U) :
    lo≤d n ∧ d n<hi := by
  have hig : 0<hi := by omega
  constructor
  · let e := lo-1
    let a := n-e
    have ap : 0<a := by dsimp [a,e]; omega
    have eq : a+e=n := by dsimp [a,e]; omega
    have side : e+1=lo := by dsimp [e]; omega
    have rooms (i : Fin (e+1)) : e+1 ≤ ((a+i.val).primeFactors.filter (fun p => e+1≤p)).card := by
      have ix := i.isLt
      have good := (typ (a+i.val) (by omega) (by omega)).1
      apply (side.le.trans good).trans (card_le_card ?_)
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,side.le.trans (lh.trans (mem_filter.mp hp).2)⟩
    have result := d_ge_of_large_factors ap rooms
    rw [eq] at result
    omega
  · by_contra! bad
    let e := hi-1
    let a := n-e
    have ap : 0<a := by dsimp [a,e]; omega
    have eq : a+e=n := by dsimp [a,e]; omega
    have side : e+1=hi := by dsimp [e]; omega
    obtain ⟨b,_,block⟩ := (bad_iff (e:=e) ap).mp (by rw [eq]; omega)
    rw [side] at block
    obtain ⟨i,g⟩ := upper a b block
    have ix := i.isLt
    exact ((typ (a+i.val) (by omega) (by omega)).2).not_ge g

private theorem high_atTop {δ : ℝ} (δp : 0<δ) : Tendsto (high δ) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (L_atTop.const_mul_atTop' (by linarith : 0<1+4*δ))

private theorem L_le_self {t : ℕ} (tp : 2≤t) : L t ≤ t :=
  (Real.log_le_self (log_nonneg (by exact_mod_cast (show 1≤t by omega)))).trans
    (Real.log_le_self (Nat.cast_nonneg t))

private theorem L_range {t n : ℕ} (two : 2≤t) (tn : t≤n) (nt : n≤t^4) :
    L t ≤ L n ∧ L n ≤ L t+log 4 := by
  have rt : (1:ℝ)<t := by exact_mod_cast (show 1<t by omega)
  have rn : (1:ℝ)<n := rt.trans_le (by exact_mod_cast tn)
  have nt' : (n:ℝ)≤(t:ℝ)^4 := by exact_mod_cast nt
  have a := Real.log_le_log (by positivity : 0<(t:ℝ)) (by exact_mod_cast tn : (t:ℝ)≤n)
  have b := Real.log_le_log (by positivity : 0<(n:ℝ)) nt'
  rw [Real.log_pow] at b
  refine ⟨Real.log_le_log (log_pos rt) a,(Real.log_le_log (log_pos rn) b).trans_eq ?_⟩
  norm_num [L,Real.log_mul (by norm_num : (4:ℝ)≠0) (log_pos rt).ne',add_comm]

private theorem prime_card_le (t : ℕ) : t.primesLE.card ≤ t := by
  have sub : t.primesLE ⊆ Icc 1 t := fun _ hp => mem_Icc.mpr
    ⟨(Nat.mem_primesLE.mp hp).2.one_le,(Nat.mem_primesLE.mp hp).1⟩
  simpa using card_le_card sub

/-- A fourth moment gives two powers of log log t in the exceptional row count. -/
private theorem few_rows {δ : ℝ} (δp : 0<δ) :
    ∀ᶠ t : ℕ in atTop, ((exceptional t.primesLE (t^4) (δ*L t)).card:ℝ)*(L t)^2 ≤
      (30/δ^4)*(t:ℝ)^4 := by
  filter_upwards [mass_approx (δ:=1) zero_lt_one,L_atTop.eventually_ge_atTop 1] with t ma l
  let μ := mass t.primesLE
  let E := exceptional t.primesLE (t^4) (δ*L t)
  have μp : 0≤μ := by dsimp [μ,mass,weight]; positivity
  have μb : μ≤2*L t := by dsimp [μ]; linarith [(abs_le.mp ma).2]
  have sq : μ^2≤(2*L t)^2 := pow_le_pow_left₀ μp μb 2
  have mu : μ+3*μ^2≤14*(L t)^2 := by nlinarith [sq, mul_nonneg (by linarith : 0≤L t) (sub_nonneg.mpr l)]
  have c : (t.primesLE.card:ℝ)^4≤(t:ℝ)^4 := by gcongr; exact_mod_cast prime_card_le t
  have t4 : (0:ℝ)≤(t:ℝ)^4 := by positivity
  have a := exceptional_bound t.primesLE (fun _ hp => (Nat.mem_primesLE.mp hp).2) (t^4)
    (t:=δ*L t) (mul_nonneg δp.le (by linarith))
  change (E.card:ℝ)*(δ*L t)^4 ≤ ((t^4:ℕ):ℝ)*(μ+3*μ^2)+16*(t.primesLE.card:ℝ)^4 at a
  push_cast at a
  have b := mul_le_mul_of_nonneg_left mu t4
  have c' := mul_le_mul_of_nonneg_left (show 1≤(L t)^2 by nlinarith) t4
  have tight : (E.card:ℝ)*(δ*L t)^4 ≤ 30*(t:ℝ)^4*(L t)^2 := by linarith
  apply le_of_mul_le_mul_right (a:=δ^4*(L t)^2) _ (by positivity)
  calc
    _ = (E.card:ℝ)*(δ*L t)^4 := by ring
    _ ≤ 30*(t:ℝ)^4*(L t)^2 := tight
    _ = _ := by field_simp [δp.ne']

/-- On the scale t^4, simultaneous typical prime counts throughout the
backwards window force the width to lie close to log log n. -/
private theorem regular_scale {δ : ℝ} (δp : 0<δ) (δs : δ≤1/16) :
    ∀ᶠ t : ℕ in atTop, ∀ n, 2*t≤n → n≤t^4 →
      n∉spread (exceptional t.primesLE (t^4) (δ*L t)) (high δ t) →
      |(d n:ℝ)/L n-1|≤8*δ := by
  have ht := high_atTop δp
  filter_upwards [mass_approx δp,ht.eventually (large_prime_row (δ/2) (half_pos δp)),
    ht.eventually (primes_sparse (δ:=δ/2) (half_pos δp)),
    L_atTop.eventually_ge_atTop ((max 8 (log 4))/δ),L_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 2] with t ma row sparse grow l two
  let k := low δ t
  let H := high δ t
  have big := (div_le_iff₀ δp).mp grow
  have eight : 8≤δ*L t := by linarith [le_max_left (8:ℝ) (log 4)]
  have logSmall : log 4≤δ*L t := by linarith [le_max_right (8:ℝ) (log 4)]
  have lp : 0<L t := by linarith
  have δlp := mul_le_mul_of_nonneg_right δs lp.le
  have lt0 : 0≤(1-4*δ)*L t := mul_nonneg (by linarith) lp.le
  have ht0 : 0≤(1+4*δ)*L t := by positivity
  have fk : (k:ℝ)≤(1-4*δ)*L t := Nat.floor_le lt0
  have kf : (1-4*δ)*L t < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have fH : (1+4*δ)*L t ≤ (H:ℝ) := Nat.le_ceil _
  have Hf : (H:ℝ)<(1+4*δ)*L t+1 := Nat.ceil_lt_add_one ht0
  have Hle : (H:ℝ)≤2*L t := by linarith
  have kle : k≤H := by exact_mod_cast (show (k:ℝ)≤(H:ℝ) by linarith)
  have kp : 0<k := by exact_mod_cast (show (0:ℝ)<k by linarith)
  have cut : H≤2*t := by exact_mod_cast (show (H:ℝ)≤2*(t:ℝ) by linarith [L_le_self two])
  have sieve : (H.primesLE.card:ℝ) ≤ δ*L t := by
    change _ ≤ (δ/2)*(H:ℝ) at sparse
    linarith [mul_le_mul_of_nonneg_left Hle (half_pos δp).le]
  have coeff : 1+3*δ ≤ (1-δ/2)*(1+4*δ) := by
    nlinarith [mul_nonneg δp.le (show 0≤1/4-δ by linarith)]
  have upper : (1+3*δ)*L t ≤ (1-δ/2)*(H:ℝ) := by
    have first := mul_le_mul_of_nonneg_right coeff lp.le
    have second := mul_le_mul_of_nonneg_left fH (show 0≤1-δ/2 by linarith)
    linarith
  intro n near far clean
  have Hn := cut.trans near
  have typ (m : ℕ) (left : n-H < m) (right : m≤n) :
      k ≤ (m.primeFactors.filter (H≤·)).card ∧
      (m.primeFactors.card:ℝ)<(1-δ/2)*(H:ℝ) := by
    have mp : 0 < m := by omega
    have centered : |(count t.primesLE m:ℝ)-mass t.primesLE| < δ*L t := by
      by_contra! bad
      have me : m∈exceptional t.primesLE (t^4) (δ*L t) :=
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨mp,right.trans far⟩,bad⟩
      apply clean
      exact mem_biUnion.mpr ⟨m,me,mem_image.mpr ⟨n-m,mem_range.mpr (by omega),by omega⟩⟩
    have mm := abs_le.mp ma
    have cm := abs_lt.mp centered
    have small : (count t.primesLE m:ℝ) ≤
        ((m.primeFactors.filter (H≤·)).card:ℝ) + H.primesLE.card := by
      exact_mod_cast count_le_large m t H mp
    have large : (m.primeFactors.card:ℝ) ≤ (count t.primesLE m:ℝ)+3 := by
      exact_mod_cast omega_upper mp (right.trans far)
    exact ⟨by exact_mod_cast (show (k:ℝ)≤((m.primeFactors.filter (H≤·)).card:ℝ) by linarith),
      by linarith⟩
  obtain ⟨bot,top⟩ := close_window kp kle Hn row typ
  have dn : (k:ℝ)≤d n := by exact_mod_cast bot
  have nd : (d n:ℝ)<H := by exact_mod_cast top
  obtain ⟨lower,up⟩ := L_range two (by omega : t≤n) far
  have ln : 0<L n := lp.trans_le lower
  have lr := mul_le_mul_of_nonneg_left lower (show 0≤8*δ by positivity)
  apply abs_le.mpr
  constructor
  · apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ ln).mpr
    linarith
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ ln).mpr
    linarith

private theorem scale_count {δ : ℝ} (δp : 0<δ) (δs : δ≤1/16) :
    ∀ᶠ t : ℕ in atTop, ((outliers (8*δ) (t^4)).card:ℝ)*L t ≤
      (2+60/δ^4)*(t:ℝ)^4 := by
  classical
  filter_upwards [regular_scale δp δs,few_rows δp,L_atTop.eventually_ge_atTop 2,
    eventually_ge_atTop 2] with t regular few l two
  let E := exceptional t.primesLE (t^4) (δ*L t)
  let H := high δ t
  have lp : 0<L t := by linarith
  have ceil : (H:ℝ)<(1+4*δ)*L t+1 := Nat.ceil_lt_add_one (by positivity)
  have Hle : (H:ℝ)≤2*L t := by linarith [mul_le_mul_of_nonneg_right δs lp.le]
  have sub : outliers (8*δ) (t^4) ⊆ range (2*t) ∪ spread E H := by
    intro n hn
    obtain ⟨atN,bad⟩ := mem_filter.mp hn
    by_cases small : n<2*t
    · exact mem_union_left _ (mem_range.mpr small)
    · apply mem_union_right
      by_contra clean
      exact bad.not_ge (regular n (by omega) (mem_Icc.mp atN).2 clean)
  have ca : (outliers (8*δ) (t^4)).card ≤ 2*t+E.card*H := by
    calc
      _ ≤ (range (2*t) ∪ spread E H).card := card_le_card sub
      _ ≤ _ := (card_union_le ..).trans (by rw [card_range]; exact Nat.add_le_add_left (spread_card E H) _)
  have cast : ((outliers (8*δ) (t^4)).card:ℝ) ≤ 2*(t:ℝ)+(E.card:ℝ)*H := by exact_mod_cast ca
  have t1 : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by omega)
  have t24 : (t:ℝ)^2 ≤ (t:ℝ)^4 := pow_le_pow_right₀ t1 (by decide)
  have tL := mul_le_mul_of_nonneg_left (L_le_self two) (Nat.cast_nonneg (α:=ℝ) t)
  have work := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hle
    (Nat.cast_nonneg (α:=ℝ) E.card)) lp.le
  change (E.card:ℝ)*(L t)^2 ≤ _ at few
  have count := mul_le_mul_of_nonneg_right cast lp.le
  have coeff : 2+60/δ^4 = 2+2*(30/δ^4) := by ring
  rw [coeff]
  linarith

private def root (N : ℕ) := N.sqrt.sqrt+1

private theorem root_atTop : Tendsto root atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k^4)] with n hn
  have h₁ : k^2 ≤ n.sqrt := Nat.le_sqrt'.mpr (by nlinarith)
  have h₂ := Nat.le_sqrt'.mpr h₁
  dsimp [root]
  omega

private theorem root_bounds {N : ℕ} (hp : 0<N) : N≤(root N)^4 ∧ (root N)^4≤16*N := by
  let s := N.sqrt.sqrt
  have lower : s^4 ≤ N := by
    calc
      _ = (s^2)^2 := by ring
      _ ≤ N.sqrt^2 := Nat.pow_le_pow_left (Nat.sqrt_le' N.sqrt) 2
      _ ≤ N := Nat.sqrt_le' N
  have upper : N < (s+1)^4 := by
    have step : N.sqrt+1 ≤ (s+1)^2 := Nat.lt_succ_sqrt' N.sqrt
    calc
      _ < (N.sqrt+1)^2 := Nat.lt_succ_sqrt' N
      _ ≤ ((s+1)^2)^2 := Nat.pow_le_pow_left step 2
      _ = _ := by ring
  have sp : 0<s := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hp)
  refine ⟨upper.le,?_⟩
  calc
    _ ≤ (2*s)^4 := Nat.pow_le_pow_left (by change s+1≤2*s; omega) 4
    _ = 16*s^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lower

/-- The number of exceptional n ≤ N is O_ε(N / log log N). -/
theorem normal_order_rate (ε : ℝ) (εp : 0<ε) : ∃ C : ℝ, 0<C ∧
    ∀ᶠ N : ℕ in atTop, ((outliers ε N).card:ℝ) ≤ C*N/L N := by
  classical
  let δ := min (1/16) (ε/8)
  have δp : 0<δ := lt_min (by norm_num) (by positivity)
  have δs : δ≤1/16 := min_le_left .. 
  have δε : 8*δ≤ε := by have := min_le_right (1/16) (ε/8); dsimp [δ]; linarith
  let A := 2+60/δ^4
  have Ap : 0<A := by dsimp [A]; positivity
  refine ⟨32*A,by positivity,?_⟩
  filter_upwards [root_atTop.eventually (scale_count δp δs),root_atTop.eventually_ge_atTop 2,
    (L_atTop.comp root_atTop).eventually_ge_atTop (log 4),L_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 2] with N count t₂ lroot ln N₂
  let t := root N
  obtain ⟨nt,tn⟩ := root_bounds (by omega : 0<N)
  have sub : outliers ε N ⊆ outliers (8*δ) (t^4) := by
    intro n hn
    obtain ⟨near,bad⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp near).1,(mem_Icc.mp near).2.trans nt⟩,δε.trans_lt bad⟩
  have ca : ((outliers ε N).card:ℝ) ≤ (outliers (8*δ) (t^4)).card := by exact_mod_cast card_le_card sub
  have big : L N ≤ 2*L t := by
    have rp : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
    have tp : (1:ℝ)<t := by exact_mod_cast (show 1<t by dsimp [t]; omega)
    have le := Real.log_le_log (by positivity : (0:ℝ)<N) (by exact_mod_cast nt : (N:ℝ)≤(t:ℝ)^4)
    rw [Real.log_pow] at le
    have le' := Real.log_le_log (log_pos rp) le
    change log 4 ≤ L t at lroot
    rw [Nat.cast_ofNat,Real.log_mul (by norm_num : (4:ℝ)≠0) (log_pos tp).ne'] at le'
    change log (log (N:ℝ)) ≤ 2*log (log (t:ℝ))
    dsimp [L] at lroot
    linarith
  have small : (t:ℝ)^4 ≤ 16*N := by exact_mod_cast tn
  change ((outliers (8*δ) (t^4)).card:ℝ)*L t ≤ A*(t:ℝ)^4 at count
  apply (le_div_iff₀ (by linarith : 0<L N)).mpr
  have c₁ := mul_le_mul_of_nonneg_right ca (show 0≤L N by linarith)
  have c₂ := mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α:=ℝ) (outliers (8*δ) (t^4)).card)
  have c₃ := mul_le_mul_of_nonneg_left small Ap.le
  linarith

/-- The original width d(n) has normal order log log n in natural density. -/
theorem normal_order (ε : ℝ) (εp : 0<ε) :
    Tendsto (fun N : ℕ => ((outliers ε N).card:ℝ)/N) atTop (nhds 0) := by
  obtain ⟨C,_,bound⟩ := normal_order_rate ε εp
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _
    (tendsto_const_nhds.div_atTop L_atTop (a:=C))
  filter_upwards [bound,eventually_ge_atTop 1] with N h np
  apply (div_le_iff₀ (by exact_mod_cast (show 0<N by omega) : (0:ℝ)<N)).mpr
  exact h.trans_eq (by ring)

end RavskyDensity
