import RavskyDensity

/-! Pointwise bounds and the first possible positive width for Ravsky's problem. -/

namespace RavskyExtremes

open RavskyWindows RavskyRows RavskyCounts OMA.S_mse_447334 Finset Real Filter
open scoped BigOperators Topology

theorem d_le_pred {n : ℕ} (np : 0<n) : d n ≤ n-1 := by
  apply (d_le_iff np).mpr
  intro t ht
  exact ⟨1,t,by decide,by omega,by omega,np,by omega,le_rfl,by simp⟩

theorem one_le_d {n : ℕ} (two : 2≤n) : 1≤d n := by
  by_contra! bad
  have good := (d_le_iff (e:=0) (by omega : 0<n)).mp (by omega)
  obtain ⟨p,q,_,_,lp,rp,lq,rq,c⟩ := good n le_rfl
  have e₁ : p=n := by omega
  have e₂ : q=n := by omega
  subst p; subst q
  have one : n=1 := by simpa [Nat.coprime_self] using c
  omega

private theorem power_row {m : ℕ} (power : IsPrimePow m) (b : ℕ) :
    m.Coprime b ∨ m.Coprime (b+1) := by
  obtain ⟨p,k,pp,kp,rfl⟩ := (isPrimePow_nat_iff m).mp power
  rw [Nat.coprime_pow_left_iff kp,Nat.coprime_pow_left_iff kp,pp.coprime_iff_not_dvd,
    pp.coprime_iff_not_dvd]
  by_cases divides : p∣b
  · right
    intro next
    have one : p∣1 := (Nat.dvd_add_iff_left divides).mpr (by simpa [add_comm] using next)
    exact pp.ne_one (Nat.dvd_one.mp one)
  · exact Or.inl divides

/-- Width one is characterized by a prime power in the two-row interval. -/
theorem d_eq_one_iff {n : ℕ} (three : 3≤n) :
    d n=1 ↔ IsPrimePow (n-1) ∨ IsPrimePow n := by
  let a := n-1
  have ap : 0<a := by dsimp [a]; omega
  have an : a+1=n := by dsimp [a]; omega
  constructor
  · intro width
    by_contra! none
    have rows (i : Fin 2) : 2 ≤ ((a+i.val).primeFactors.filter (fun p => 2≤p)).card := by
      have m2 : 2≤a+i.val := by dsimp [a]; omega
      have np : ¬IsPrimePow (a+i.val) := by
        fin_cases i <;> simpa [a,an] using (by first | exact none.1 | exact none.2)
      have card := Finset.one_lt_card_iff_nontrivial.mpr
        ((Nat.not_isPrimePow_iff_nontrivial_of_two_le m2).mp np)
      have eq := Finset.filter_true_of_mem (s:=(a+i.val).primeFactors)
        (p:=(fun p => 2≤p)) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      rw [eq]
      omega
    have fail := d_ge_of_large_factors (e:=1) ap rows
    rw [an,width] at fail
    omega
  · intro power
    have enough : d n≤1 := by
      by_contra! bad
      obtain ⟨b,_,block⟩ := (bad_iff (a:=a) (e:=1) ap).mp (by simpa [an] using bad)
      have row (i : Fin 2) (pm : IsPrimePow (a+i.val)) : False := by
        have fails₀ := block i (0 : Fin 2)
        have fails₁ := block i (1 : Fin 2)
        simpa using (power_row pm b).elim (fun x => fails₀ (by simpa using x))
          (fun x => fails₁ (by simpa using x))
      rcases power with p|p
      · exact row 0 (by simpa [a] using p)
      · exact row 1 (by simpa [an] using p)
    exact Nat.le_antisymm enough (one_le_d (by omega))

/-- Splitting a row's prime factors at a real cutoff. -/
private theorem split_omega {m n : ℕ} (mp : 0 < m) (mn : m≤n) {x : ℝ} (xp : 1<x) :
    (m.primeFactors.card:ℝ) ≤ x+log n/log x := by
  classical
  let S : Finset ℕ := m.primeFactors.filter (fun p : ℕ => (p:ℝ)≤x)
  let B : Finset ℕ := m.primeFactors.filter (fun p : ℕ => x<(p:ℝ))
  have small : S ⊆ Icc 1 ⌊x⌋₊ := by
    intro p hp
    obtain ⟨pf,px⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors pf).one_le,Nat.le_floor px⟩
  have Sc : (S.card:ℝ)≤x := by
    have bound : S.card≤⌊x⌋₊ := by simpa using card_le_card small
    exact (by exact_mod_cast bound : (S.card:ℝ)≤⌊x⌋₊).trans (Nat.floor_le (by linarith))
  have dv : (∏ p ∈ B,p) ∣ m :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset (fun p : ℕ => x<(p:ℝ)) m.primeFactors)).trans
      m.prod_primeFactors_dvd
  have positive : 0 < ∏ p ∈ B,p := prod_pos (fun _ hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos)
  have rlog : (B.card:ℝ)*log x ≤ log n := by
    calc
      _ = ∑ _p ∈ B,log x := by simp
      _ ≤ ∑ p ∈ B,log (p:ℝ) := sum_le_sum (fun p hp => log_le_log (by linarith) (mem_filter.mp hp).2.le)
      _ = log ((∏ p ∈ B,p:ℕ):ℝ) := by
        push_cast
        rw [Real.log_prod]
        exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero
      _ ≤ _ := log_le_log (by exact_mod_cast positive) (by exact_mod_cast (Nat.le_of_dvd mp dv).trans mn)
  have Bc := (le_div_iff₀ (log_pos xp)).mpr rlog
  have split := Finset.card_filter_add_card_filter_not (s:=m.primeFactors) (p:=(fun p => (p:ℝ)≤x))
  simp only [not_le] at split
  have sum : (S.card:ℝ)+(B.card:ℝ)=m.primeFactors.card := by exact_mod_cast split
  linarith

private theorem log_ratio : Tendsto (fun x : ℝ => log x/x) atTop (nhds 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private theorem uniform_omega {δ : ℝ} (δp : 0<δ) (δs : δ≤1/8) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m≤n →
      (m.primeFactors.card:ℝ)*L n ≤ (1+3*δ)*log n := by
  filter_upwards [L_atTop.eventually_ge_atTop (1/δ),L_atTop.eventually_ge_atTop 1,
    (log_ratio.comp L_atTop).eventually_lt_const (half_pos δp),eventually_ge_atTop 2]
    with n grow one negligible two
  have ln : 0<L n := by linarith
  have logn : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  let x := log n/(L n)^2
  have xp : 0<x := by dsimp [x]; positivity
  have lx : log x=L n-2*log (L n) := by
    dsimp only [x]
    rw [Real.log_div logn.ne' (by positivity),Real.log_pow]
    rfl
  change log (L n)/L n < δ/2 at negligible
  have bound := (div_lt_iff₀ ln).mp negligible
  have large : (1-δ)*L n≤log x := by rw [lx]; linarith
  have logx : 0<log x := lt_of_lt_of_le (mul_pos (by linarith) ln) large
  have xo : 1<x := by simpa [Real.exp_log xp] using Real.exp_lt_exp.mpr logx
  have f : 1≤(1+2*δ)*(1-δ) := by nlinarith [mul_nonneg δp.le (show 0≤1/2-δ by linarith)]
  have f₁ := mul_le_mul_of_nonneg_right f ln.le
  have f₂ := mul_le_mul_of_nonneg_left large (show 0≤1+2*δ by positivity)
  have factor : L n ≤ (1+2*δ)*log x := by linarith
  have term : log n/log x*L n ≤ (1+2*δ)*log n := by
    rw [div_mul_eq_mul_div,(div_le_iff₀ logx)]
    linarith [mul_le_mul_of_nonneg_left factor logn.le]
  have yterm : x*L n ≤ δ*log n := by
    have id : x*L n = log n/L n := by dsimp [x]; field_simp
    rw [id,div_le_iff₀ ln]
    have g := (div_le_iff₀ δp).mp grow
    linarith [mul_le_mul_of_nonneg_left g logn.le]
  intro m mp mn
  have full := mul_le_mul_of_nonneg_right (split_omega mp mn xo) ln.le
  linarith

/-- The uniform upper bound with leading constant one, expressed eventually
for every positive tolerance. -/
theorem pointwise_upper {ε : ℝ} (εp : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (d n:ℝ)*L n ≤ (1+ε)*log n := by
  let δ := min (1/8) (ε/8)
  have δp : 0<δ := lt_min (by norm_num) (by positivity)
  have δs : δ≤1/8 := min_le_left .. 
  have δε : 8*δ≤ε := by have := min_le_right (1/8) (ε/8); dsimp [δ]; linarith
  obtain ⟨H,rows⟩ := eventually_atTop.mp (large_prime_row δ δp)
  have logtop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have negligible := (log_ratio.comp logtop).eventually_lt_const (show (0:ℝ)<1/(H+1) by positivity)
  filter_upwards [uniform_omega δp δs,negligible,L_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 2] with n uniform below one two
  have ln : 0<L n := by linarith
  have logn : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  by_cases enough : H≤d n
  · have dn := d_le_pred (by omega : 0<n)
    have pos := one_le_d two
    let e := d n-1
    let a := n-e
    have ap : 0<a := by dsimp [a,e]; omega
    have eq : a+e=n := by dsimp [a,e]; omega
    have side : e+1=d n := by dsimp [e]; omega
    obtain ⟨b,_,square⟩ := (bad_iff (e:=e) ap).mp (by rw [eq]; omega)
    rw [side] at square
    obtain ⟨i,card⟩ := rows (d n) enough a b square
    have ix := i.isLt
    have row := uniform (a+i.val) (by omega) (by omega)
    have c := mul_le_mul_of_nonneg_right card ln.le
    have mult : 1+3*δ≤(1-δ)*(1+ε) := by
      have p := mul_le_mul_of_nonneg_left δε (show 0≤1-δ by linarith)
      nlinarith [mul_nonneg δp.le (show 0≤1/2-δ by linarith)]
    have limit := mul_le_mul_of_nonneg_right mult logn.le
    apply le_of_mul_le_mul_left (a:=1-δ) _ (by linarith)
    linarith
  · have dH : (d n:ℝ)≤H := by exact_mod_cast (le_of_lt (lt_of_not_ge enough))
    change L n/log n < 1/((H:ℝ)+1) at below
    have small := (div_lt_div_iff₀ logn (by positivity : 0<(H:ℝ)+1)).mp below
    have h := mul_le_mul_of_nonneg_right dH ln.le
    nlinarith [mul_nonneg εp.le logn.le]

end RavskyExtremes
