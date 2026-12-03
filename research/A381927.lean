import OMAStatements.S_oeis_a381927

/-!
# Divisor records in OEIS A381927

Credit: @i-qedaudit
Source: https://oeis.org/A381927

The second conjecture in Felix Huber's entry concerns strict increase of the
least integer attaining each divisor-count threshold. The two exact counts
below supply the witnesses in the accompanying exhaustive minimality proof.
-/

namespace A381927Records

open OMA.S_oeis_a381927

def tau (n : ℕ) : ℕ := n.divisors.card
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

def factorTau (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (n.factorization p + 1)
def factorSigma (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i)

theorem tau_eq (n : ℕ) (h : n ≠ 0) : tau n = factorTau n := Nat.card_divisors h

theorem sigma_eq (n : ℕ) (h : n ≠ 0) : sigma n = factorSigma n := by
  rw [sigma, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul h]
  simp [factorSigma]

theorem divisor_le_sigma (d : ℕ) (h : d ≠ 0) : d ≤ sigma d := by
  exact Finset.single_le_sum (f := id) (fun x _ => Nat.zero_le x) (Nat.mem_divisors_self _ h)

theorem count_least_sufficient {k t : ℕ} (hk : 0 < k) (ht : tau k = t)
    (ds : Finset ℕ)
    (cert : ∀ d ∈ ds, 0 < d ∧ d ∣ k ∧ factorSigma d = t) : ds.card ≤ cnt k := by
  apply Finset.card_le_card
  intro d hd
  obtain ⟨pos,dvd,eq⟩ := cert d hd
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd,hk.ne'⟩,
    (sigma_eq d pos.ne').trans (eq.trans ht.symm)⟩

def firstWitnesses : List ℕ :=
  [2730, 2820, 2976, 3036, 3220, 3666, 4030, 4186, 4305, 4324, 4485,
    5005, 5781, 6355, 6601, 6721]
def secondWitnesses : List ℕ :=
  [5640, 6072, 6090, 6210, 6270, 6426, 6440, 8178, 8648, 8930, 9338,
    9614, 10005, 10353, 10557, 10659, 11165, 11305, 14993, 15181]

theorem witness_from_list {k t : ℕ} (hk : 0 < k) (ht : factorTau k = t)
    (ds : List ℕ) (h : ds.all (fun d => decide (0 < d ∧ d ∣ k ∧ factorSigma d = t)) = true) :
    ds.toFinset.card ≤ cnt k := by
  apply count_least_sufficient hk ((tau_eq k hk.ne').trans ht)
  intro d hd
  exact of_decide_eq_true (List.all_eq_true.mp h d (List.mem_toFinset.mp hd))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem first_witness : 16 ≤ cnt 19804679294400 := by
  have h := witness_from_list (k := 19804679294400) (t := 8064)
    (by decide) (by decide +kernel) firstWitnesses (by decide +kernel)
  exact (show 16 ≤ firstWitnesses.toFinset.card by decide +kernel).trans h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem second_witness : 20 ≤ cnt 353663292074400 := by
  have h := witness_from_list (k := 353663292074400) (t := 17280)
    (by decide) (by decide +kernel) secondWitnesses (by decide +kernel)
  exact (show 20 ≤ secondWitnesses.toFinset.card by decide +kernel).trans h

/-- All candidates for sigma(d) = t divide k and satisfy 1 ≤ d ≤ t. -/
def smallHits (k t : ℕ) : List ℕ :=
  (List.range (t + 1)).filter fun d => decide (0 < d ∧ d ∣ k ∧ factorSigma d = t)

theorem count_eq_hits {k t : ℕ} (hk : 0 < k) (ht : tau k = t) :
    cnt k = (smallHits k t).toFinset.card := by
  unfold cnt
  apply congrArg Finset.card
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, List.mem_toFinset, smallHits,
    List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨dvd,_⟩,eq⟩
    have pos : 0 < d := Nat.pos_of_dvd_of_pos dvd hk
    have sEq : sigma d = t := eq.trans ht
    have le := (divisor_le_sigma d pos.ne').trans_eq sEq
    exact ⟨by omega, pos, dvd, (sigma_eq d pos.ne').symm.trans sEq⟩
  · rintro ⟨_,pos,dvd,eq⟩
    exact ⟨⟨dvd,hk.ne'⟩,(sigma_eq d pos.ne').trans (eq.trans ht.symm)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_exact : cnt 19804679294400 = 16 := by
  rw [count_eq_hits (t := 8064) (by decide) ((tau_eq _ (by decide)).trans (by decide +kernel))]
  have h : smallHits 19804679294400 8064 = firstWitnesses := by decide +kernel
  rw [h]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem second_exact : cnt 353663292074400 = 20 := by
  rw [count_eq_hits (t := 17280) (by decide) ((tau_eq _ (by decide)).trans (by decide +kernel))]
  have h : smallHits 353663292074400 17280 = secondWitnesses := by decide +kernel
  rw [h]
  decide +kernel

/-- The threshold sequence in Huber's second conjecture, with offset one. -/
noncomputable def term (h : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ h ≤ cnt k}

theorem term_eq_of_least {h k : ℕ} (positive : 0 < k) (attains : h ≤ cnt k)
    (below : ∀ m, 0 < m → m < k → cnt m < h) : term h = k := by
  let S : Set ℕ := {m | 0 < m ∧ h ≤ cnt m}
  have hit : k ∈ S := ⟨positive,attains⟩
  apply le_antisymm (Nat.sInf_le hit) (le_csInf ⟨k,hit⟩ ?_)
  intro m hm
  by_contra! smaller
  exact (below m hm.1 smaller).not_ge hm.2

/-- If the first threshold is missed everywhere before k and the next
threshold is reached at k, both terms are equal. -/
theorem repeated_at {h k : ℕ} (hk : 0 < k) (hit : h+1 ≤ cnt k)
    (below : ∀ m, 0 < m → m < k → cnt m < h) : term h = k ∧ term (h+1) = k :=
  ⟨term_eq_of_least hk (by omega) below,
    term_eq_of_least hk hit fun m hm hmk => (below m hm hmk).trans (Nat.lt_succ_self h)⟩

open Finset

private def weight (p : ℕ) : ℕ :=
  if p = 2 then 41 else if p = 3 then 10 else if p = 5 then 4 else
  if p = 7 then 3 else if p = 11 then 2 else if p = 13 then 2 else 1

private def exceptional : Finset ℕ := {2, 3, 5, 7, 11, 13}

private theorem weight_pos (p : ℕ) : 1 ≤ weight p := by
  unfold weight
  split_ifs <;> decide

private theorem weight_out {p : ℕ} (hp : p ∉ exceptional) : weight p = 1 := by
  simp [exceptional] at hp
  simp [weight, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]

private theorem fourth_step {e : ℕ} (h : 5 ≤ e) : (e+2)^4 ≤ 2*(e+1)^4 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  zify
  nlinarith [sq_nonneg (j:ℤ), show 0 ≤ (j:ℤ)^3 by positivity, show 0 ≤ (j:ℤ)^4 by positivity]

private theorem fourth_base (p e : ℕ) (hp : p.Prime) (he : e ≤ 5) :
    (e+1)^4 ≤ weight p * p^e := by
  by_cases h : 16 ≤ p
  · have htwo : e+1 ≤ 2^e := by interval_cases e <;> decide
    calc
      (e+1)^4 ≤ (2^e)^4 := Nat.pow_le_pow_left htwo _
      _ = 16^e := by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
      _ ≤ p^e := Nat.pow_le_pow_left h _
      _ ≤ weight p * p^e := Nat.le_mul_of_pos_left _ (weight_pos p)
  · interval_cases p <;> first
    | exact False.elim ((by decide : ¬ Nat.Prime _) hp)
    | (interval_cases e <;> decide +kernel)

private theorem fourth_pp (p e : ℕ) (hp : p.Prime) : (e+1)^4 ≤ weight p * p^e := by
  induction e with
  | zero => simpa using weight_pos p
  | succ e ih =>
    by_cases early : e < 5
    · exact fourth_base p (e+1) hp (by omega)
    · calc
        (e+1+1)^4 ≤ 2*(e+1)^4 := fourth_step (by omega)
        _ ≤ p*(weight p * p^e) := Nat.mul_le_mul hp.two_le ih
        _ = weight p*p^(e+1) := by ring

private theorem weight_prod (s : Finset ℕ) : (∏ p ∈ s, weight p) ≤ 19680 := by
  classical
  have hr : (∏ p ∈ s ∩ exceptional, weight p) = ∏ p ∈ s, weight p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hps hn
    apply weight_out
    exact fun hx => hn (Finset.mem_inter.mpr ⟨hps,hx⟩)
  rw [←hr]
  have h := Finset.prod_le_prod_of_subset_of_one_le' (f := weight)
    (show s ∩ exceptional ⊆ exceptional from Finset.inter_subset_right)
    (fun p _ _ => weight_pos p)
  exact h.trans (by decide +kernel : (∏ p ∈ exceptional, weight p) ≤ 19680)

theorem tau_fourth_le {n : ℕ} (hn : n ≠ 0) : (tau n)^4 ≤ 19680*n := by
  rw [tau_eq n hn, factorTau, ← Finset.prod_pow]
  have h := Finset.prod_le_prod' (s := n.primeFactors) (fun p hp =>
    fourth_pp p (n.factorization p) (Nat.prime_of_mem_primeFactors hp))
  refine h.trans ?_
  rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
  exact Nat.mul_le_mul_right _ (weight_prod _)


/-- Every prime divisor of m is at least p. -/
def Rough (p m : ℕ) : Prop := ∀ q, q.Prime → q ∣ m → p ≤ q

def Gap (p b : ℕ) : Prop := ∀ x : Fin b, (x : ℕ).Prime → p < x → False

def GoodSteps : List ℕ → Prop
  | [] => True
  | p :: ps => p.Prime ∧ Gap p (ps.headD 0) ∧ GoodSteps ps

private theorem split_tau {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    tau m = (m.factorization p + 1) * tau (ordCompl[p] m) := by
  have cp := (Nat.coprime_ordCompl hp hm).pow_left (m.factorization p)
  have pp : (p ^ m.factorization p).divisors.card = m.factorization p + 1 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  have mul := cp.card_divisors_mul
  rw [Nat.ordProj_mul_ordCompl_eq_self, pp] at mul
  exact mul

private theorem rough_rest {p b q m u : ℕ} (hq : p ≤ q)
    (minimum : Rough q m) (ud : u ∣ m) (nd : ¬ q ∣ u) (gap : Gap p b) : Rough b u := by
  intro z prime dz
  by_contra! short
  have bound := minimum z prime (dz.trans ud)
  have ne : z ≠ q := fun eq => nd (eq ▸ dz)
  exact gap ⟨z,short⟩ prime (by dsimp; omega)

private theorem fold_min_le {x cap : ℕ} {xs : List ℕ} (hx : x ∈ xs) :
    xs.foldr min cap ≤ x := by
  induction xs with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | tail
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih tail)

/-- A capped lower bound on the least cofactor with r divisors and no
prime factor below the first member of ps. An exhausted list gives 1. -/
def cofactorBound (cap : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 1
  | p :: ps, r => if r = 1 then 1 else
    ((r.divisors.sort.filter (fun f => decide (2 ≤ f))).map
      (fun f => p ^ (f-1) * cofactorBound cap ps (r / f))).foldr min cap

theorem cofactorBound_le (cap : ℕ) (ps : List ℕ) (m : ℕ) (hm : 0 < m)
    (valid : GoodSteps ps) (rough : Rough (ps.headD 0) m) :
    cofactorBound cap ps (tau m) ≤ m := by
  induction ps generalizing m with
  | nil => exact hm
  | cons p ps ih =>
    rcases valid with ⟨_,gap,tailGood⟩
    by_cases one : tau m = 1
    · rw [cofactorBound, if_pos one]
      omega
    have mn : m ≠ 1 := by rintro rfl; simp [tau] at one
    let q := m.minFac
    let e := m.factorization q
    let u := ordCompl[q] m
    have hp : q.Prime := Nat.minFac_prime mn
    have dq : q ∣ m := Nat.minFac_dvd m
    have eqP : q^e*u = m := Nat.ordProj_mul_ordCompl_eq_self _ _
    have eqT : tau m = (e+1)*tau u := split_tau hp hm.ne'
    have ue : 0 < u := Nat.ordCompl_pos q hm.ne'
    have ee : 0 < e := hp.factorization_pos_of_dvd hm.ne' dq
    have floorQ : p ≤ q := rough q hp dq
    have least : Rough q m := fun z hz zd => Nat.minFac_le_of_dvd hz.two_le zd
    have ud : u ∣ m := eqP ▸ dvd_mul_left _ _
    have ru := rough_rest floorQ least ud (Nat.not_dvd_ordCompl hp hm.ne') gap
    have qdiv : tau m / (e+1) = tau u := by rw [eqT, Nat.mul_div_cancel_left _ (by omega)]
    have td : e+1 ∣ tau m := ⟨_,eqT⟩
    have tauPos : tau m ≠ 0 := by
      change m.divisors.card ≠ 0
      exact Finset.card_ne_zero.mpr ⟨m,Nat.mem_divisors_self _ hm.ne'⟩
    have mem : e+1 ∈ ((tau m).divisors.sort.filter (fun f => decide (2 ≤ f))) := by
      exact List.mem_filter.mpr ⟨(Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨td,tauPos⟩),
        decide_eq_true (by omega)⟩
    rw [cofactorBound, if_neg one]
    refine (fold_min_le (List.mem_map_of_mem mem)).trans ?_
    rw [qdiv]
    simpa only [Nat.add_sub_cancel] using
      (Nat.mul_le_mul (Nat.pow_le_pow_left floorQ e) (ih u ue tailGood ru)).trans_eq eqP

/-- Remove up to e copies of p from d. The remaining quotient is
the divisibility condition still to be tested in the cofactor. -/
def strip (p : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | e+1, d => if p ∣ d then strip p e (d/p) else d

theorem strip_dvd {p m d : ℕ} (hp : p.Prime) (e : ℕ) (hd : d ∣ p^e*m) :
    strip p e d ∣ m := by
  induction e generalizing d with
  | zero => simpa [strip] using hd
  | succ e ih =>
    by_cases has : p ∣ d
    · obtain ⟨v,rfl⟩ := has
      rw [strip, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos]
      apply ih
      apply (Nat.mul_dvd_mul_iff_left hp.pos).mp
      simpa only [pow_succ', Nat.mul_assoc] using hd
    · rw [strip, if_neg has]
      exact ((hp.coprime_iff_not_dvd.mpr has).symm.pow_right _).dvd_of_dvd_mul_left hd

def hits (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => if d ∣ m then hits m ds + 1 else hits m ds

theorem hits_le_length (m : ℕ) (ds : List ℕ) : hits m ds ≤ ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [hits,List.length_cons]; split <;> omega

def cut (p e budget r : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => let u := strip p e d
    if ¬p ∣ u ∧ u ≤ budget ∧ factorTau u ≤ r then u :: cut p e budget r ds
    else cut p e budget r ds

theorem hits_cut (ds : List ℕ) {p e m budget : ℕ} (hp : p.Prime) (hm : 0 < m)
    (small : m ≤ budget) (free : ¬p ∣ m) :
    hits (p^e*m) ds ≤ hits m (cut p e budget (tau m) ds) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    let u := strip p e d
    by_cases hit : d ∣ p^e*m
    · have hu : u ∣ m := strip_dvd hp e hit
      have pos := Nat.pos_of_dvd_of_pos hu hm
      have keep : ¬p ∣ u ∧ u ≤ budget ∧ factorTau u ≤ tau m := by
        refine ⟨fun h => free (h.trans hu), (Nat.le_of_dvd hm hu).trans small, ?_⟩
        rw [←tau_eq u pos.ne']
        exact Finset.card_le_card (Nat.divisors_subset_of_dvd hm.ne' hu)
      change ¬p ∣ strip p e d ∧ strip p e d ≤ budget ∧ factorTau (strip p e d) ≤ tau m at keep
      change strip p e d ∣ m at hu
      simpa only [hits, if_pos hit, cut, if_pos keep, if_pos hu] using Nat.succ_le_succ ih
    · simp only [hits, if_neg hit, cut]
      split
      · simp only [hits]; split <;> omega
      · exact ih

def reject (h : ℕ) (lower : List ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], r, budget, ds =>
    decide (ds.length < h ∨ budget < lower [] r ∨ r = 1 ∧ hits 1 ds < h)
  | p :: ps, r, budget, ds =>
    if ds.length < h ∨ budget < lower (p::ps) r then true
    else if r = 1 then decide (hits 1 ds < h)
    else r.divisors.sort.all fun f =>
      let a := p^(f-1)
      if budget < a then true else
        reject h lower ps (r/f) (budget/a) (cut p (f-1) (budget/a) (r/f) ds)

private lemma tau_one {m : ℕ} (h : tau m = 1) : m = 1 := by
  apply (ArithmeticFunction.sigma_eq_one_iff 0 m).mp
  rwa [ArithmeticFunction.sigma_zero_apply]

theorem reject_sound (h : ℕ) (lower : List ℕ → ℕ → ℕ)
    (sound : ∀ ps m, 0 < m → GoodSteps ps → Rough (ps.headD 0) m →
      lower ps (tau m) ≤ m)
    (ps : List ℕ) (m budget : ℕ) (ds : List ℕ)
    (hm : 0 < m) (small : m ≤ budget) (good : GoodSteps ps)
    (rough : Rough (ps.headD 0) m)
    (cert : reject h lower ps (tau m) budget ds = true) : hits m ds < h := by
  induction ps generalizing m ds budget with
  | nil =>
    replace cert := of_decide_eq_true cert
    rcases cert with len | excess | ⟨one,last⟩
    · exact (hits_le_length _ _).trans_lt len
    · have lb := sound [] m hm good rough
      omega
    · simpa only [tau_one one] using last
  | cons p ps ih =>
    rw [reject] at cert
    split at cert
    · rename_i pruned
      rcases pruned with len | excess
      · exact (hits_le_length _ _).trans_lt len
      · have lb := sound (p::ps) m hm good rough
        omega
    · split at cert
      · rename_i one
        have v := of_decide_eq_true cert
        simpa only [tau_one one] using v
      · obtain ⟨prime,gap,tailGood⟩ := good
        let e := m.factorization p
        let u := ordCompl[p] m
        have eqP : p^e*u = m := Nat.ordProj_mul_ordCompl_eq_self _ _
        have eqT : tau m = (e+1)*tau u := split_tau prime hm.ne'
        have ue : 0 < u := Nat.ordCompl_pos p hm.ne'
        have ue' : u ∣ m := eqP ▸ dvd_mul_left _ _
        have free : ¬p ∣ u := Nat.not_dvd_ordCompl prime hm.ne'
        have ru := rough_rest (le_refl p) rough ue' free gap
        have qdiv : tau m/(e+1) = tau u := by rw [eqT,Nat.mul_div_cancel_left _ (by omega)]
        have tp : tau m ≠ 0 := Finset.card_ne_zero.mpr ⟨m,Nat.mem_divisors_self _ hm.ne'⟩
        have fm : e+1 ∈ (tau m).divisors.sort := (Finset.mem_sort _).mpr
          (Nat.mem_divisors.mpr ⟨⟨_,eqT⟩,tp⟩)
        have sub := List.all_eq_true.mp cert _ fm
        have powpos : 0 < p^e := pow_pos prime.pos _
        have powle : p^e ≤ budget := (Nat.le_mul_of_pos_right _ ue).trans (eqP.le.trans small)
        have usmall : u ≤ budget/p^e := (Nat.le_div_iff_mul_le powpos).mpr
          (by simpa only [Nat.mul_comm] using eqP.le.trans small)
        simp only [Nat.add_sub_cancel, qdiv, if_neg (Nat.not_lt.mpr powle)] at sub
        have upper := ih u (budget/p^e) _ ue usmall tailGood ru sub
        exact eqP ▸ (hits_cut ds prime ue usmall free).trans_lt upper

end A381927Records
