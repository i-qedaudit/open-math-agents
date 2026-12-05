import GapCheck

namespace PrimeRatios.Certificate

open OMA.S_oeis_a263399

private theorem endpoints_sound {k : ℤ} {m n h H : ℕ} (e : Hit k m n)
    (hh : (h:ℤ) = e.collision.h) (hH : (H:ℤ) = e.collision.H)
    (hc : endpoints (pr m) (pr n) k h H = true) : good (pr m) (pr n) k := by
  have hboth : pr m+(h:ℤ) = pr (m+1) := by rw [hh]; change pr m+(pr (m+1)-pr m)=_; ring
  have hboth' : pr n+(H:ℤ) = pr (n+1) := by rw [hH]; change pr n+(pr (n+1)-pr n)=_; ring
  have he := e.collision.cross
  change Cross (pr m) e.collision.h (pr n) e.collision.H k at he
  rw [← hh,← hH] at he
  have cond : 2 ≤ pr m ∧ pr m+(h:ℤ) ≤ pr n ∧ -2*pr m<k ∧ k≤2*pr m ∧
      (k+(pr m+h)^2)*(k+(pr n)^2)=(k+(pr n+H)^2)*(k+(pr m)^2) ∧
      adjacent (pr m) h = true ∧ adjacent (pr n) H = true :=
    ⟨pr_two_le _, hboth ▸ pr_mono (by omega) e.ordered,
     e.lower, e.upper, he, adjacent_pr e.first_pos hboth,
     adjacent_pr (by have := e.ordered; omega) hboth'⟩
  simpa only [endpoints, if_pos cond, decide_eq_true_eq] using hc

private theorem odd_good {k : ℤ} {m n : ℕ} (e : Hit k m n) (f : OddGaps e.collision)
    (hg : f.g=1) (hrow : row f.v.toNat=true) : good (pr m) (pr n) k := by
  let u := f.u.toNat
  let v := f.v.toNat
  let s := f.s.toNat
  have hu : (u:ℤ)=f.u := Int.toNat_of_nonneg f.hu.le
  have hv : (v:ℤ)=f.v := Int.toNat_of_nonneg f.hv.le
  have hs : (s:ℤ)=f.s := Int.toNat_of_nonneg f.s_pos.le
  have hupos := f.hu; have hvpos := f.hv; have hspos := f.s_pos
  have huv := f.order
  have hC : (v:ℤ)^2-(u:ℤ)^2=f.C := by rw [hu,hv]; rfl
  have hdn := f.d_ne e.nonzero
  have hds := f.strict_d
  rw [hg, one_mul] at hds
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hds
  have ht := f.d_bound
  obtain ⟨hlt,hgt⟩ := abs_lt.mp ht
  have hpair0 := List.all_eq_true.mp hrow u (List.mem_range.mpr (by omega))
  have hpair : pair u v=true := by simpa [show u≠0 by omega] using hpair0
  let i := (f.d+2*f.v).toNat
  have hi : (i:ℤ)=f.d+2*f.v := Int.toNat_of_nonneg (by omega)
  have htr0 := List.all_eq_true.mp hpair i (List.mem_range.mpr (by omega))
  have htr : triple u v f.d=true := by
    change triple u v ((i:ℤ)-2*v)=true at htr0
    simpa [hi,hv] using htr0
  have hay : ∀ a ∈ factors u v f.d, 0 < a := by
    intro a ha
    simp only [factors,hC,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact Int.natAbs_pos.mpr hdn
    · exact Int.natAbs_pos.mpr (by omega)
    · exact Int.natAbs_pos.mpr (by omega)
  have hdiv := f.divides
  have he : f.g^2*f.C^2-f.d^2=(f.C-f.d)*(f.C+f.d) := by rw [hg]; ring
  rw [he] at hdiv
  have hdiv' := Int.natAbs_dvd_natAbs.mpr hdiv
  have hu' : f.u.natAbs=u := by exact_mod_cast (Int.natAbs_of_nonneg hupos.le).trans hu.symm
  have hv' : f.v.natAbs=v := by exact_mod_cast (Int.natAbs_of_nonneg hvpos.le).trans hv.symm
  have hs' : f.s.natAbs=s := by exact_mod_cast (Int.natAbs_of_nonneg hspos.le).trans hs.symm
  have hprod : s ∣ (factors u v f.d).prod := by
    simpa only [factors,hC,List.prod_cons,List.prod_nil,mul_one,Int.natAbs_mul,
      hu',hv',hs',Nat.mul_assoc] using hdiv'
  have hts : test u v f.d s = true := by
    simp only [triple,hC,if_pos (And.intro hdn hds)] at htr
    simpa using allProducts_sound (test u v f.d) (factors u v f.d) hay hprod htr
  have ha : (f.v*f.d+f.u*f.s)/f.C=f.a := by
    rw [← f.linear_a, Int.mul_ediv_cancel_left _ f.C_pos.ne']
  have hb : (f.u*f.d+f.v*f.s)/f.C=f.b := by
    rw [← f.linear_b, Int.mul_ediv_cancel_left _ f.C_pos.ne']
  have heq := f.shift_eq
  rw [hg, one_pow, one_mul] at heq
  have hk : (-f.d*(f.a*f.b-f.u*f.v))/f.s=k := by
    rw [← heq, Int.mul_ediv_cancel _ f.s_pos.ne']; rfl
  have hpa : f.a-f.u=pr m := by simp [OddGaps.a,hg, Hit.collision]
  have hqb : f.b-f.v=pr n := by simp [OddGaps.b,hg, Hit.collision]
  have hax : f.a*f.C=f.v*f.d+f.u*f.s := (mul_comm _ _).trans f.linear_a
  have hbx : f.b*f.C=f.u*f.d+f.v*f.s := (mul_comm _ _).trans f.linear_b
  change k*f.s= -f.d*(f.a*f.b-f.u*f.v) at heq
  have hcc : f.v^2-f.u^2=f.C := rfl
  simp only [test,hu,hv,hs,hcc,ha,hb,hk] at hts
  rw [if_pos ⟨hax,hbx,heq⟩,hpa,hqb] at hts
  refine endpoints_sound (h := 2*u) (H := 2*v) e ?_ ?_ hts
  · push_cast; rw [hu,f.first,hg]; ring
  · push_cast; rw [hv,f.second,hg]; ring

private theorem first_good {k : ℤ} {m n G : ℕ} (e : Hit k m n) (hp : pr m = 2)
    (hG : e.collision.H ≤ 2*G) (checked : firstTwo G=true) : good (pr m) (pr n) k := by
  have hm : m=1 := by
    have h1 : pr 1=2 := by
      change (Nat.nth Nat.Prime 0 : ℤ)=2
      exact_mod_cast Nat.nth_prime_zero_eq_two
    by_contra! h
    have hm' : 1 < m := by have := e.first_pos; omega
    have hh := pr_lt (by decide : 0<1) hm'
    omega
  have hh : (1:ℤ)=e.collision.h := by
    change 1=pr (m+1)-pr m
    rw [hm]
    change (1:ℤ)=(Nat.nth Nat.Prime 1 : ℤ)-(Nat.nth Nat.Prime 0 : ℤ)
    rw [Nat.nth_prime_one_eq_three,Nat.nth_prime_zero_eq_two]; decide
  let H := e.collision.H.toNat
  let q := (pr n).toNat
  have hH : (H:ℤ)=e.collision.H := Int.toNat_of_nonneg e.collision.hH.le
  have hq : (q:ℤ)=pr n := Int.toNat_of_nonneg ((show (0:ℤ)≤2 by decide).trans (pr_two_le _))
  have hdet := (abs_lt.mp e.collision.det_bound).1
  change -(2*e.collision.H) < e.collision.H*pr m-e.collision.h*pr n at hdet
  rw [hp, ← hh, one_mul] at hdet
  have hqbound : q < 4*H := by omega
  let j := (k+3).toNat
  have hl := e.lower; have hu := e.upper
  rw [hp] at hl hu
  have hj : (j:ℤ)=k+3 := Int.toNat_of_nonneg (by omega)
  have rowH := List.all_eq_true.mp checked H (List.mem_range.mpr (by omega))
  have rowq := List.all_eq_true.mp rowH q (List.mem_range.mpr hqbound)
  have hc := List.all_eq_true.mp rowq j (List.mem_range.mpr (by omega))
  change endpoints 2 q ((j:ℤ)-3) 1 H=true at hc
  apply endpoints_sound e hh hH
  simpa [hp,hq,hj] using hc

private theorem indices_of_good {m n : ℕ} {k : ℤ} (_e : Hit k m n)
    (h : good (pr m) (pr n) k) : k= -9 ∧ m=5 ∧ n=11 := by
  obtain ⟨hp,hq,hk⟩ := h
  have h5 : primeAt 4=11 := Nat.nth_prime_four_eq_eleven
  have h11 : primeAt 10=31 := by
    have hc : Nat.count Nat.Prime 31 = 10 := by decide
    rw [← hc]; exact Nat.nth_count (by decide)
  have ha : primeAt (m-1)=primeAt 4 := by
    rw [h5]; rw [pr_at] at hp; exact_mod_cast hp
  have hb : primeAt (n-1)=primeAt 10 := by
    rw [h11]; rw [pr_at] at hq; exact_mod_cast hq
  have hma := primeAt_strictMono.injective ha
  have hmb := primeAt_strictMono.injective hb
  exact ⟨hk,by omega,by omega⟩

/-- A proof for any closed collection of rows checks the conjecture for
every pair of indices whose later gap is at most twice the row bound. -/
theorem checked_gaps (G : ℕ) (firstChecked : firstTwo G=true)
    (rows : ∀ v ≤ G, row v=true) {m n : ℕ} {k : ℤ} (e : Hit k m n)
    (hG : pr (n+1)-pr n ≤ 2*G) : k= -9 ∧ m=5 ∧ n=11 := by
  apply indices_of_good e
  by_cases hp : 2 < pr m
  · let f := e.halves hp
    have hg : f.g=1 := rfl
    have hf : 2*f.v = pr (n+1)-pr n := by
      have hx := f.second
      rw [hg] at hx
      change pr (n+1)-pr n = 2*1*f.v at hx
      omega
    exact odd_good e f hg (rows _ (by have := f.hv; omega))
  · exact first_good e (by have := pr_two_le m; omega) hG firstChecked

end PrimeRatios.Certificate
