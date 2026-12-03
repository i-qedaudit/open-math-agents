import LovlerRows

/-!
# Natural density of the rows of the Lovler array

In row i, an even entry 2m forces m to have no nontrivial divisor congruent
to 1 modulo i. For odd entries the relevant number is i k + 1, where the
entry is 2k + 1. A repetition among prefix products modulo i shows that, in
both cases, this number cannot have i+1 nontrivial factors coprime to i.
The elementary sieve below shows that integers with this restriction have
natural density zero. The final theorem obtains arbitrarily long gaps.
-/

open OMA.S_oeis_a327263
open scoped BigOperators Topology

namespace LovlerRows

/-- The number has a divisor that is a product of r nontrivial factors coprime to i. -/
private def HasFactors (i r n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length=r ∧ (∀ a ∈ l, 1 < a ∧ a.Coprime i) ∧ l.prod ∣ n

private theorem factors_cons {i r p n : ℕ} (hp : 1 < p) (cop : p.Coprime i)
    (h : HasFactors i r n) : HasFactors i (r+1) (p*n) := by
  obtain ⟨l,len,all,dvd⟩ := h
  refine ⟨p::l, by simp [len], ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact ⟨hp,cop⟩
    · exact all a h
  · simpa only [List.prod_cons] using Nat.mul_dvd_mul_left p dvd

/-- Among the first i prefix products of a list, together with the empty
prefix, two agree modulo i. The final list entry keeps the complementary
factor strictly greater than one. -/
private theorem factor_one_mod {i n : ℕ} (hi : 0 < i) (hn : 0 < n)
    (h : HasFactors i (i+1) n) :
    ∃ d e : ℕ, 1 < d ∧ 1 < e ∧ d ≡ 1 [MOD i] ∧ n=d*e := by
  obtain ⟨l,len,all,c,hc⟩ := h
  let residue (u : Fin (i+1)) : Fin i := ⟨(l.take u.val).prod % i, Nat.mod_lt _ (by omega)⟩
  have collide := Fintype.exists_ne_map_eq_of_card_lt residue (by simp)
  obtain ⟨u,v,ne,eq⟩ := collide
  have ordered : ∃ u v : Fin (i+1), u < v ∧ residue u=residue v := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨u,v,h,eq⟩
    · exact ⟨v,u,h,eq.symm⟩
  obtain ⟨u,v,ltuv,same⟩ := ordered
  have step : (u:ℕ) < v.val := ltuv
  have vle := v.isLt
  let front := l.take u.val
  let middle := (l.drop u.val).take (v.val-u.val)
  let back := l.drop v.val
  have cut : l.take v.val=front++middle := by
    simpa only [show u.val+(v.val-u.val)=v.val by omega] using
      (List.take_add (l:=l) (i:=u.val) (j:=v.val-u.val))
  have hfront : i.Coprime front.prod := Nat.coprime_list_prod_right_iff.mpr
    fun a ha => (all a (List.mem_of_mem_take ha)).2.symm
  have modEq : front.prod ≡ front.prod*middle.prod [MOD i] := by
    have h := congrArg Fin.val same
    change front.prod % i=(l.take v.val).prod%i at h
    rwa [cut,List.prod_append] at h
  have rm : middle.prod ≡ 1 [MOD i] := by
    have h : 1 ≡ middle.prod [MOD i] := Nat.ModEq.cancel_left_of_coprime hfront
      (by simpa only [mul_one] using modEq)
    exact h.symm
  have big {s : List ℕ} (all' : ∀ a ∈ s, 1 < a) (hl : 0 < s.length) : 1 < s.prod := by
    cases s with
    | nil => simp at hl
    | cons a t =>
      have pa := all' a (by simp)
      have pt := List.prod_pos (s:=t) (fun b hb => (all' b (by simp [hb])).trans' (by decide))
      simpa only [List.prod_cons,mul_one] using
        lt_of_lt_of_le pa (by simpa only [mul_one] using Nat.mul_le_mul_left a (show 1≤t.prod by omega))
  have hm : 1 < middle.prod := big (s:=middle)
    (fun a ha => (all a (List.mem_of_mem_drop (List.mem_of_mem_take ha))).1)
    (by simp only [middle,List.length_take,List.length_drop,len]; omega)
  have hb : 1 < back.prod := big (s:=back) (fun a ha => (all a (List.mem_of_mem_drop ha)).1)
    (by simp only [back,List.length_drop,len]; omega)
  have pf : 0 < front.prod := List.prod_pos (fun a ha => (all a (List.mem_of_mem_take ha)).1.trans' (by decide))
  have pc : 0 < c := by by_contra! z; simp [show c=0 by omega] at hc; omega
  have decomp : l.prod=front.prod*middle.prod*back.prod := by
    have h := congrArg List.prod (List.take_append_drop v.val l)
    simpa only [cut,List.prod_append] using h.symm
  refine ⟨middle.prod,front.prod*back.prod*c,hm,?_,rm,?_⟩
  · have first : back.prod ≤ front.prod*back.prod := by
      simpa only [one_mul] using Nat.mul_le_mul_right back.prod (show 1 ≤ front.prod by omega)
    have second : front.prod*back.prod ≤ front.prod*back.prod*c := by
      simpa only [mul_one] using Nat.mul_le_mul_left (front.prod*back.prod) (show 1 ≤ c from pc)
    omega
  · rw [hc,decomp]; ring

private theorem residue_form {i d : ℕ} (hi : 0 < i) (hd : 1 < d) (rem : d ≡ 1 [MOD i]) :
    ∃ a : ℕ, 0 < a ∧ d=i*a+1 := by
  rcases eq_or_lt_of_le (show 1 ≤ i from hi) with h | h
  · have atOne : i=1 := by omega
    exact ⟨d-1,by omega,by simp [atOne]; omega⟩
  have e := Nat.mod_add_div d i
  change d%i=1%i at rem
  rw [Nat.mod_eq_of_lt h] at rem
  rw [rem] at e
  refine ⟨d/i,?_,by omega⟩
  by_contra z
  rw [Nat.eq_zero_of_not_pos z,mul_zero] at e
  omega

private theorem missing_factors_even {i m : ℕ} (hi : 0 < i) (h : Row i (2*m)) :
    ¬ HasFactors i (i+1) m := by
  intro f
  have pos := h.1
  obtain ⟨d,e,hd,_,r,eq⟩ := factor_one_mod hi (by omega) f
  obtain ⟨a,ha,atD⟩ := residue_form hi hd r
  exact ((even_criterion (by omega)).mp h).2 a ha ⟨e,by rw [←atD,eq]⟩

private theorem missing_factors_odd {i k : ℕ} (hi : 0 < i) (h : Row i (2*k+1)) :
    ¬ HasFactors i (i+1) (i*k+1) := by
  intro f
  have pos := h.1
  obtain ⟨d,e,hd,he,r,eq⟩ := factor_one_mod hi (by omega) f
  have nmod : i*k+1 ≡ 1 [MOD i] := by simp [Nat.ModEq,Nat.add_mod]
  have emod : e ≡ 1 [MOD i] := by
    have de : d*e ≡ e [MOD i] := by simpa only [one_mul] using r.mul_right e
    rw [eq] at nmod
    exact de.symm.trans nmod
  obtain ⟨a,pa,aeq⟩ := residue_form hi hd r
  obtain ⟨b,pb,beq⟩ := residue_form hi he emod
  exact (odd_criterion (by omega) (by omega)).mp h ⟨a,b,pa,pb,by rwa [←aeq,←beq]⟩

/-- A finite product of primes coprime to b can have arbitrarily small
totient ratio. This only uses divergence of the ordinary prime reciprocals. -/
private theorem small_totient (b : ℕ) (hb : 0 < b) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, 0 < Q ∧ Q.Coprime b ∧ (Q.totient : ℝ) ≤ ε * Q := by
  classical
  let f (p : ℕ) : ℝ := if p.Prime ∧ b < p then 1/p else 0
  have ns : ¬ Summable f := by
    intro h
    apply not_summable_one_div_on_primes
    apply (summable_congr_cofinite ?_).mp h
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_gt_atTop b] with p hp
    by_cases pp : p.Prime <;> simp [f,hp,pp]
  obtain ⟨t,ht⟩ : ∃ t : Finset ℕ, -Real.log ε < ∑ p ∈ t, f p := by
    by_contra! bound
    apply ns (summable_of_sum_le ?_ bound)
    intro p
    dsimp only [f]
    split_ifs <;> positivity
  let s := t.filter (fun p : ℕ => p.Prime ∧ b < p)
  have props {p : ℕ} (hp : p ∈ s) : p.Prime ∧ b < p := (Finset.mem_filter.mp hp).2
  have large : -Real.log ε < ∑ p ∈ s, (p : ℝ)⁻¹ := by
    simpa only [s,Finset.sum_filter,f,one_div] using ht
  let Q := ∏ p ∈ s, p
  have pf : Q.primeFactors=s := Nat.primeFactors_prod (fun p hp => (props hp).1)
  have formula : (Q.totient : ℝ) = Q * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    have eq := Nat.totient_eq_mul_prod_factors Q
    rw [pf] at eq
    have castEq := congrArg (fun x : ℚ => (x : ℝ)) eq
    push_cast at castEq
    exact castEq
  have bound : ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ≤ ε := calc
    _ ≤ ∏ p ∈ s, Real.exp (-(p : ℝ)⁻¹) := by
      apply Finset.prod_le_prod
      · intro p hp
        have pos : (1:ℝ) ≤ p := by exact_mod_cast (props hp).1.one_lt.le
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀ pos)
      · intro p _
        linarith [Real.add_one_le_exp (-(p:ℝ)⁻¹)]
    _ = Real.exp (-(∑ p ∈ s, (p : ℝ)⁻¹)) := by rw [←Real.exp_sum,Finset.sum_neg_distrib]
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
    _ = ε := Real.exp_log he
  refine ⟨Q,Finset.prod_pos (fun p hp => (props hp).1.pos),?_,?_⟩
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply (props hp).1.coprime_iff_not_dvd.mpr
    exact fun dv => (props hp).2.not_ge (Nat.le_of_dvd hb dv)
  · rw [formula,mul_comm ε]
    exact mul_le_mul_of_nonneg_left bound (by positivity)

private noncomputable def fewFactors (i r N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun n => ¬HasFactors i r n)

private theorem mem_fewFactors {i r N n : ℕ} :
    n ∈ fewFactors i r N ↔ n < N ∧ ¬HasFactors i r n := by
  classical
  simp [fewFactors]

/-- Sieve first by the primes of Q. Any number that survives the
r+1-factor test and is divisible by one of these primes has a quotient
that survives the r-factor test. -/
private theorem count_step {i Q : ℕ} (hQ : 0 < Q) (cop : Q.Coprime i) (r N : ℕ) :
    (fewFactors i (r+1) N).card ≤
    Q.totient*(N/Q+1) + Q.primeFactors.card*(fewFactors i r N).card := by
  classical
  let units := (Finset.range N).filter Q.Coprime
  let multiples (p : ℕ) := (fewFactors i r N).image (p*·)
  have contain : fewFactors i (r+1) N ⊆ units ∪ Q.primeFactors.biUnion multiples := by
    intro n hn
    obtain ⟨lt,hn⟩ := mem_fewFactors.mp hn
    by_cases c : Q.Coprime n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,c⟩)
    · obtain ⟨p,prime,pdvd⟩ := Nat.exists_prime_and_dvd c
      have pQ := pdvd.trans (Nat.gcd_dvd_left Q n)
      have pn := pdvd.trans (Nat.gcd_dvd_right Q n)
      obtain ⟨k,eq⟩ := pn
      have pos := prime.pos
      have kl : k ≤ n := by
        rw [eq]
        simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ p from pos)
      have fail : ¬ HasFactors i r k := by
        intro fk
        exact hn (eq ▸ factors_cons prime.one_lt (cop.coprime_dvd_left pQ) fk)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,prime.mem_primeFactors pQ hQ.ne',
        Finset.mem_image.mpr ⟨k,mem_fewFactors.mpr ⟨lt_of_le_of_lt kl lt,fail⟩,eq.symm⟩⟩)
  have unitBound : units.card ≤ Q.totient*(N/Q+1) := by
    simpa only [units,Nat.Ico_zero_eq_range,zero_add] using Nat.Ico_filter_coprime_le (a:=Q) 0 N hQ.ne'
  have multBound : (Q.primeFactors.biUnion multiples).card ≤
      Q.primeFactors.card * (fewFactors i r N).card := calc
    _ ≤ ∑ p ∈ Q.primeFactors, (multiples p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Q.primeFactors, (fewFactors i r N).card :=
      Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = _ := by simp
  exact (Finset.card_le_card contain).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add unitBound multBound))

private theorem sparse_affine (i : ℕ) (hi : 0 < i) (r : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ((fewFactors i r N).card : ℝ) ≤ ε*N+C := by
  induction r generalizing ε with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro N
    have empty : fewFactors i 0 N = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact (mem_fewFactors.mp hn).2 ⟨[],rfl,by simp,by simp⟩
    rw [empty]
    simp only [Finset.card_empty,Nat.cast_zero,add_zero]
    positivity
  | succ r ih =>
    obtain ⟨Q,hQ,cop,small⟩ := small_totient i hi (ε/2) (by positivity)
    let w : ℝ := Q.primeFactors.card
    have hw : 0 ≤ w := by dsimp [w]; positivity
    let δ := ε/(2*(w+1))
    have hd : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨C,hC,bound⟩ := ih δ hd
    refine ⟨Q.totient + w*C, by positivity,?_⟩
    intro N
    have step : ((fewFactors i (r+1) N).card : ℝ) ≤
        Q.totient*((N/Q : ℕ)+1 : ℝ)+w*(fewFactors i r N).card := by
      dsimp only [w]
      exact_mod_cast count_step hQ cop r N
    have quotient : ((N/Q : ℕ) : ℝ) ≤ (N:ℝ)/Q := Nat.cast_div_le
    have qpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
    have totPart : (Q.totient:ℝ)*((N/Q : ℕ) : ℝ) ≤ (ε/2)*N := calc
      _ ≤ ((ε/2)*Q)*((N:ℝ)/Q) :=
        mul_le_mul small quotient (by positivity) (by positivity)
      _ = _ := by field_simp
    have coeff : w*δ ≤ ε/2 := by
      have eq : (w+1)*δ=ε/2 := by dsimp [δ]; field_simp
      linarith
    have factorPart := mul_le_mul_of_nonneg_left (bound N) hw
    have last := mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    nlinarith

/-- The entries of row i in the half-open interval [0,N). -/
noncomputable def entriesBelow (i N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (Row i)

private theorem mem_entriesBelow {i N n : ℕ} :
    n ∈ entriesBelow i N ↔ n < N ∧ Row i n := by
  classical
  simp [entriesBelow]

private theorem row_count_bound (i : ℕ) (hi : 0 < i) (N : ℕ) :
    (entriesBelow i N).card ≤ (fewFactors i (i+1) N).card +
      (fewFactors i (i+1) (i*N+1)).card := by
  classical
  let S := entriesBelow i N
  let E := S.filter (fun n => n%2=0)
  let O := S.filter (fun n => ¬ n%2=0)
  have ev : E.card ≤ (fewFactors i (i+1) N).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n/2)
    · intro n hn
      obtain ⟨hs,hp⟩ := Finset.mem_filter.mp (show n ∈ E from hn)
      obtain ⟨lt,row⟩ := mem_entriesBelow.mp hs
      have eq : n=2*(n/2) := by omega
      change n/2 ∈ fewFactors i (i+1) N
      exact mem_fewFactors.mpr ⟨by omega,missing_factors_even hi (eq ▸ row)⟩
    · intro a ha b hb eq
      have ap := (Finset.mem_filter.mp (show a ∈ E from ha)).2
      have bp := (Finset.mem_filter.mp (show b ∈ E from hb)).2
      change a/2=b/2 at eq
      omega
  have od : O.card ≤ (fewFactors i (i+1) (i*N+1)).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => i*(n/2)+1)
    · intro n hn
      obtain ⟨hs,hp⟩ := Finset.mem_filter.mp (show n ∈ O from hn)
      obtain ⟨lt,row⟩ := mem_entriesBelow.mp hs
      have eq : n=2*(n/2)+1 := by omega
      have bound : i*(n/2) < i*N := Nat.mul_lt_mul_of_pos_left (by omega) hi
      change i*(n/2)+1 ∈ fewFactors i (i+1) (i*N+1)
      exact mem_fewFactors.mpr ⟨by omega, missing_factors_odd hi (eq ▸ row)⟩
    · intro a ha b hb eq
      have ap := (Finset.mem_filter.mp (show a ∈ O from ha)).2
      have bp := (Finset.mem_filter.mp (show b ∈ O from hb)).2
      change i*(a/2)+1=i*(b/2)+1 at eq
      have halves := Nat.eq_of_mul_eq_mul_left hi (Nat.add_right_cancel eq)
      omega
  have partition : E.card+O.card=S.card := Finset.card_filter_add_card_filter_not _
  rw [← show S.card=(entriesBelow i N).card from rfl,←partition]
  exact Nat.add_le_add ev od

private theorem row_affine (i : ℕ) (hi : 0 < i) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ((entriesBelow i N).card : ℝ) ≤ ε*N+C := by
  let δ := ε/((i:ℝ)+1)
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,bound⟩ := sparse_affine i hi (i+1) δ hd
  refine ⟨2*C+δ,by positivity,?_⟩
  intro N
  have count : ((entriesBelow i N).card : ℝ) ≤
      (fewFactors i (i+1) N).card + ((fewFactors i (i+1) (i*N+1)).card : ℝ) := by
    exact_mod_cast row_count_bound i hi N
  have b := bound (i*N+1)
  push_cast at b
  have slope : δ*((i:ℝ)+1)=ε := by dsimp [δ]; field_simp
  have total := congrArg (fun x : ℝ => x*N) slope
  nlinarith [bound N]

/-- Every positive-indexed row of Lovler's array A327263 has natural density zero. -/
theorem row_natural_density_zero (i : ℕ) (hi : 0 < i) :
    Filter.Tendsto (fun N : ℕ => ((entriesBelow i N).card : ℝ)/N)
      Filter.atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨C,_,bound⟩ := row_affine i hi (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (2*C/ε)
  filter_upwards [Filter.eventually_gt_atTop K] with N hN
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have greater : 2*C/ε < (N:ℝ) := hK.trans (by exact_mod_cast hN)
  have hc := (div_lt_iff₀ he).mp greater
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ np]
  linarith [bound N]

/-- Beyond any starting point, every fixed row has a gap of any prescribed length. -/
theorem arbitrarily_long_gaps (i : ℕ) (hi : 0 < i) (B L : ℕ) :
    ∃ s > B, ∀ j < L, ¬ Row i (s+j) := by
  classical
  by_contra! every
  have select (t : ℕ) : ∃ x, B+1+t*L ≤ x ∧ x < B+1+(t+1)*L ∧ Row i x := by
    obtain ⟨j,lj,row⟩ := every (B+1+t*L) (by omega)
    exact ⟨B+1+t*L+j, by omega, by rw [Nat.add_mul,one_mul]; omega, row⟩
  choose pick hp using select
  have mono : StrictMono pick := by
    intro a b lt
    have le : (a+1)*L ≤ b*L := Nat.mul_le_mul_right L lt
    exact (hp a).2.1.trans_le ((Nat.add_le_add_left le (B+1)).trans (hp b).1)
  have count (M : ℕ) : M ≤ (entriesBelow i (B+1+M*L)).card := by
    nth_rw 1 [← Finset.card_range M]
    apply Finset.card_le_card_of_injOn pick
    · intro t h
      have mt := Finset.mem_range.mp h
      have le := Nat.mul_le_mul_right L (show t+1 ≤ M from mt)
      exact mem_entriesBelow.mpr ⟨(hp t).2.1.trans_le (by omega),(hp t).2.2⟩
    · exact mono.injective.injOn
  let δ := 1/(2*((L:ℝ)+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,_,bound⟩ := row_affine i hi δ hd
  obtain ⟨M,hM⟩ := exists_nat_gt (2*(δ*((B:ℝ)+1)+C))
  have prod : δ*((L:ℝ)+1)=1/2 := by dsimp [δ]; field_simp
  have slope : δ*(L:ℝ)≤1/2 := by linarith
  have multiplied := mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg M : (0:ℝ) ≤ M)
  have low : (M:ℝ) ≤ (entriesBelow i (B+1+M*L)).card := by exact_mod_cast count M
  have high := bound (B+1+M*L)
  push_cast at high
  nlinarith

end LovlerRows
