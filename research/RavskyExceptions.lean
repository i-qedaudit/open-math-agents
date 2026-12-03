import RavskyExtremes

/-! Large exceptional values of the coprime-approximation width. Distinct
primes first prescribe the rows by CRT and then give a hidden square. -/

namespace RavskyExceptions

open OMA.S_mse_447334 RavskyWindows RavskyCounts Finset Filter Real
open scoped BigOperators Topology

/-- A finite stock of primes supplies a hidden square and bounds its first endpoint. -/
theorem bounded_witness {h T : ℕ} (hp : 0<h)
    (stock : h^2 ≤ (T.primesLE.filter (h≤·)).card) :
    ∃ n, h≤n ∧ h≤d n ∧ n≤T^(h^2)+h := by
  classical
  let P := T.primesLE.filter (h≤·)
  have enough : Nonempty ((Fin h × Fin h) ↪ P) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa [P,pow_two] using stock)
  let select := Classical.choice enough
  let p (v : Fin h × Fin h) : ℕ := select v
  have spec (v : Fin h × Fin h) : (p v).Prime ∧ h≤p v ∧ p v≤T := by
    obtain ⟨pt,ph⟩ := mem_filter.mp (select v).property
    exact ⟨(Nat.mem_primesLE.mp pt).2,ph,(Nat.mem_primesLE.mp pt).1⟩
  have inject : Function.Injective p := fun _ _ eq => select.injective (Subtype.ext eq)
  let res (v : Fin h × Fin h) := p v-(v.1.val+1)
  have nz (v : Fin h × Fin h) (_ : v∈(univ : Finset _)) : p v≠0 := (spec v).1.ne_zero
  have cp : Set.Pairwise (univ : Finset (Fin h × Fin h)) (fun v w => (p v).Coprime (p w)) :=
    fun v _ w _ ne => (Nat.coprime_primes (spec v).1 (spec w).1).mpr (fun eq => ne (inject eq))
  let sol := Nat.chineseRemainderOfFinset res p univ nz cp
  let a := sol.val+1
  have ap : 0<a := by dsimp [a]; omega
  have maxA : a ≤ T^(h^2) := by
    have lt : sol.val < ∏ v, p v := Nat.chineseRemainderOfFinset_lt_prod res p nz cp
    have prod : (∏ v, p v) ≤ T^(h^2) := by
      calc
        _ ≤ ∏ _v : Fin h × Fin h,T := prod_le_prod' (fun v _ => (spec v).2.2)
        _ = _ := by simp [pow_two]
    dsimp [a]
    omega
  have room (i : Fin h) : h ≤ ((a+i.val).primeFactors.filter (h≤·)).card := by
    apply (show h=(univ : Finset (Fin h)).card by simp).le.trans
    apply card_le_card_of_injOn (fun j : Fin h => p (i,j))
    · intro j _
      let v := (i,j)
      have rem : res v+(i.val+1)=p v := Nat.sub_add_cancel (i.isLt.trans_le (spec v).2.1)
      have mod := (sol.property v (mem_univ v)).add_right (i.val+1)
      rw [rem] at mod
      have dvd : p v ∣ a+i.val := Nat.modEq_zero_iff_dvd.mp
        (by simpa [a,add_assoc,add_comm,add_left_comm] using mod.trans dvd_rfl.modEq_zero_nat)
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(spec v).1,dvd,by omega⟩,(spec v).2.1⟩
    · intro j _ k _ eq
      exact congrArg Prod.snd (inject eq)
  have side : h-1+1=h := by omega
  have transport {width : ℕ} (eq : width=h) :
      ∀ i : Fin width, width ≤ ((a+i.val).primeFactors.filter (width≤·)).card := by
    subst width
    exact room
  have bad := d_ge_of_large_factors (e:=h-1) ap (transport side)
  exact ⟨a+(h-1),by omega,by omega,by omega⟩

/-- There are h² distinct eligible primes with a cutoff of logarithm
at most (2+γ) log h, for every positive γ. -/
private theorem prime_stock {γ : ℝ} (γp : 0<γ) (γs : γ≤1) :
    ∀ᶠ h : ℕ in atTop, ∃ T : ℕ, h≤T ∧
      h^2 ≤ (T.primesLE.filter (h≤·)).card ∧ log T ≤ (2+γ)*log h := by
  have logtop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ratio : Tendsto (fun y : ℝ => (log 2+log y)/y) atTop (nhds 0) := by
    have logr := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa [add_div] using ((tendsto_const_nhds.div_atTop tendsto_id (a:=log 2)).add logr)
  have logtwo : 0<log 2 := log_pos (by norm_num)
  filter_upwards [(ratio.comp logtop).eventually_lt_const (half_pos γp),
    logtop.eventually_ge_atTop (12/log 2),logtop.eventually_ge_atTop 1,eventually_ge_atTop 2]
    with h negligible large one two
  change 1≤log (h:ℝ) at one
  change 12/log 2≤log (h:ℝ) at large
  let k := ⌈log (h:ℝ)⌉₊
  let T := h^2*k^2
  have hr : (2:ℝ)≤h := by exact_mod_cast two
  have u : 0<log (h:ℝ) := by linarith
  have hk : log (h:ℝ)≤k := Nat.le_ceil _
  have kh : (k:ℝ)≤2*log (h:ℝ) := by
    have ceil : (k:ℝ)<log (h:ℝ)+1 := Nat.ceil_lt_add_one u.le
    linarith
  have kr : (1:ℝ)≤k := one.trans hk
  have kn : 1≤k := by exact_mod_cast kr
  have kpos : 0<k^2 := pow_pos (by omega) _
  have Tpos : h≤T := by dsimp [T]; nlinarith [Nat.mul_le_mul_left (h^2) kpos]
  have tr : (2:ℝ)≤T := by exact_mod_cast two.trans Tpos
  have rt : (T:ℝ)=(h:ℝ)^2*(k:ℝ)^2 := by simp [T]
  have logT : log (T:ℝ)=2*log (h:ℝ)+2*log (k:ℝ) := by
    rw [rt,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    norm_num
  have logk : log (k:ℝ)≤log 2+log (log (h:ℝ)) := by
    rw [←Real.log_mul (by norm_num) u.ne']
    exact Real.log_le_log (by linarith) kh
  change (log 2+log (log (h:ℝ)))/log (h:ℝ) < γ/2 at negligible
  have ne := (div_lt_iff₀ u).mp negligible
  have maxT : log (T:ℝ)≤(2+γ)*log (h:ℝ) := by linarith
  have max3 : log (T:ℝ)≤3*log (h:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right γs u.le]
  have k2 := pow_le_pow_left₀ u.le hk 2
  have scale : 12≤log (h:ℝ)*log 2 := (div_le_iff₀ logtwo).mp large
  have room : 12*(h:ℝ)^2*log (h:ℝ) ≤ (T:ℝ)*log 2 := by
    rw [rt]
    have a := mul_le_mul_of_nonneg_right k2 logtwo.le
    have b := mul_le_mul_of_nonneg_left scale u.le
    have c : 12*log (h:ℝ) ≤ (k:ℝ)^2*log 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left c (sq_nonneg (h:ℝ))]
  have logp : 0<log (T:ℝ) := log_pos (by linarith)
  have lognext : log ((T:ℝ)+1) ≤ 2*log (T:ℝ) := by
    calc
      _ ≤ log ((T:ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; norm_num
  have pi := (div_le_iff₀ logp).mp (Chebyshev.pi_ge T)
  have many : h^2+h ≤ T.primeCounting := by
    by_contra! few
    have small : (T.primeCounting:ℝ)<(h:ℝ)^2+h := by exact_mod_cast few
    have upper := mul_lt_mul_of_pos_right small logp
    have bound := mul_le_mul_of_nonneg_left max3 (show 0≤(h:ℝ)^2+h+2 by positivity)
    nlinarith [mul_nonneg (show 0≤3*(h:ℝ)^2-h-2 by nlinarith) u.le]
  have small : T.primesLE.filter (·<h) ⊆ range h := fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  have counts := card_filter_add_card_filter_not (s:=T.primesLE) (p:=(h≤·))
  simp only [not_le,Nat.primesLE_card_eq_primeCounting] at counts
  have loss := card_le_card small
  rw [card_range] at loss
  exact ⟨T,Tpos,by omega,maxT⟩

private theorem witnesses {γ : ℝ} (γp : 0<γ) (γs : γ≤1) :
    ∀ᶠ h : ℕ in atTop, ∃ n, h≤n ∧ h≤d n ∧
      log n ≤ (2+2*γ)*(h:ℝ)^2*log h := by
  have logtop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [prime_stock γp γs,logtop.eventually_ge_atTop (log 2/γ),
    eventually_ge_atTop 2] with h stock grow two
  obtain ⟨T,hT,primes,ltop⟩ := stock
  obtain ⟨n,hn,hd,maxn⟩ := bounded_witness (by omega : 0<h) primes
  refine ⟨n,hn,hd,?_⟩
  have hp : 0<(h:ℝ) := by positivity
  have hs : (1:ℝ)≤(h:ℝ)^2 := by exact_mod_cast (show 1≤h^2 by nlinarith)
  have tp : 0<(T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have onepow : T≤T^(h^2) := by
    calc
      _ = T^1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have upper : n≤2*T^(h^2) := by omega
  have realn : (n:ℝ)≤2*(T:ℝ)^(h^2) := by exact_mod_cast upper
  have logn := Real.log_le_log (by exact_mod_cast (show 0<n by omega) : 0<(n:ℝ)) realn
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at logn
  push_cast at logn
  change log 2/γ ≤ log (h:ℝ) at grow
  have additive := (div_le_iff₀ γp).mp grow
  have cost := mul_le_mul_of_nonneg_right hs (show 0≤γ*log (h:ℝ) from
    mul_nonneg γp.le (log_nonneg (by exact_mod_cast (show 1≤h by omega))))
  have total := mul_le_mul_of_nonneg_left ltop (sq_nonneg (h:ℝ))
  linarith

/-- For every ε>0, arbitrarily large n satisfy
log n ≤ (1+ε)d(n)² log log n. -/
theorem exceptional_large (ε : ℝ) (εp : 0<ε) (N : ℕ) :
    ∃ n≥N, log n ≤ (1+ε)*(d n:ℝ)^2*L n := by
  let γ := min ε 1
  have γp : 0<γ := lt_min εp zero_lt_one
  have γs : γ≤1 := min_le_right .. 
  have γε : γ≤ε := min_le_left .. 
  have eventually : ∀ᶠ h : ℕ in atTop, N≤h ∧ 2≤h ∧ 1≤L h ∧
      ∃ n, h≤n ∧ h≤d n ∧ log n ≤ (2+2*γ)*(h:ℝ)^2*log h := by
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2,L_atTop.eventually_ge_atTop 1,
      witnesses γp γs] with h below two large wit using ⟨below,two,large,wit⟩
  obtain ⟨h,Nh,two,large,n,hn,hd,logn⟩ := eventually.exists
  refine ⟨n,Nh.trans hn,?_⟩
  have hp : (1:ℝ)<h := by exact_mod_cast (show 1<h by omega)
  have lower := Real.log_le_log (show 0<(h:ℝ) by linarith) (by exact_mod_cast hn : (h:ℝ)≤n)
  have Ln : 1≤L n := large.trans (Real.log_le_log (log_pos hp) lower)
  have hn' : (h:ℝ)≤d n := by exact_mod_cast hd
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) h) hn' 2
  have comb : (1+γ)*(h:ℝ)^2*L n ≤ (1+ε)*(d n:ℝ)^2*L n := by
    gcongr
  apply le_trans _ comb
  by_cases small : log (n:ℝ)≤(h:ℝ)^2
  · apply small.trans
    calc
      (h:ℝ)^2 = 1*(h:ℝ)^2*1 := by ring
      _ ≤ _ := by
        gcongr
        linarith
  · have en := Real.log_le_log (show 0<(h:ℝ)^2 by positivity) (le_of_lt (lt_of_not_ge small))
    rw [Real.log_pow] at en
    norm_num only [Nat.cast_ofNat] at en
    change 2*log (h:ℝ) ≤ L n at en
    have full := mul_le_mul_of_nonneg_left en (show 0≤(1+γ)*(h:ℝ)^2 by positivity)
    linarith

end RavskyExceptions
