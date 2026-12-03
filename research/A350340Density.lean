import PrimeNumberTheoremAnd.Consequences
import A350340

/-!
# Prime densities and compatible subsets for A350340

The external import is PrimeNumberTheoremAnd at
55270df807213fc3584523d09e0311d7dc073ff5, built against Mathlib 4.33.1.
-/

namespace A350340

open Filter Finset Real Asymptotics
open scoped Topology

noncomputable def classWeight (q a n : ℕ) : ℝ :=
  ∑ p ∈ (Iic n).filter Nat.Prime, if p % q = a then Real.log p else 0

noncomputable def primeWeight (s : Finset ℕ) : ℝ := ∑ p ∈ s, Real.log p

theorem classWeight_limit {q a : ℕ} (hq : 0 < q) (cop : a.Coprime q) (ha : a < q) :
    Tendsto (fun n : ℕ => classWeight q a n / n) atTop (𝓝 (1/(q.totient : ℝ))) := by
  have hp := (chebyshev_asymptotic_pnt hq cop ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have tpos : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have ratio := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    change (n : ℝ)/(q.totient : ℝ) ≠ 0
    positivity)).mp hp
  have step := ratio.div_const (q.totient : ℝ)
  apply step.congr'
  filter_upwards with n
  simp only [Pi.div_apply,Function.comp_apply,Nat.floor_natCast,classWeight,div_div_eq_mul_div]
  field_simp

noncomputable def residuePrimes (R : Finset ℕ) (q n : ℕ) : Finset ℕ :=
  n.primesLE.filter (fun p => p % q ∈ R)

theorem primesLE_eq_Iic (n : ℕ) : n.primesLE = (Iic n).filter Nat.Prime := by
  ext p; simp [Nat.mem_primesLE]

theorem residueWeight (R : Finset ℕ) (q n : ℕ) :
    primeWeight (residuePrimes R q n) = ∑ a ∈ R, classWeight q a n := by
  simp only [primeWeight, residuePrimes, primesLE_eq_Iic, Finset.sum_filter, classWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases pp : p.Prime
  · simp only [pp, if_true, Finset.sum_ite_eq]
  · simp [pp]

theorem residueWeight_limit {q : ℕ} (hq : 0 < q) (R : Finset ℕ)
    (classes : ∀ a ∈ R, a.Coprime q ∧ a < q) :
    Tendsto (fun n : ℕ => primeWeight (residuePrimes R q n) / n)
      atTop (𝓝 ((R.card : ℝ)/q.totient)) := by
  have hs := tendsto_finsetSum R (fun a ha => classWeight_limit hq (classes a ha).1 (classes a ha).2)
  simpa only [residueWeight, Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one_div] using hs

theorem allWeight_limit :
    Tendsto (fun n : ℕ => primeWeight n.primesLE / n) atTop (𝓝 1) := by
  have b := classWeight_limit (q := 1) (a := 0) (by decide) (by decide) (by decide)
  simpa [classWeight, primeWeight, primesLE_eq_Iic, Nat.mod_one] using b

theorem allCount_limit :
    Tendsto (fun n : ℕ => (n.primesLE.card : ℝ)*Real.log n/n) atTop (𝓝 1) := by
  have equiv := pi_alt'.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have ratio := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    change (n : ℝ)/Real.log n ≠ 0
    have one : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have := Real.log_pos one
    positivity)).mp equiv
  apply ratio.congr'
  filter_upwards with n
  simp [Pi.div_apply, Function.comp_apply, Nat.primesLE_card_eq_primeCounting,
    div_div_eq_mul_div]

theorem weight_gap {s : Finset ℕ} {n : ℕ} (hs : s ⊆ n.primesLE) :
    0 ≤ (s.card : ℝ)*Real.log n-primeWeight s ∧
    (s.card : ℝ)*Real.log n-primeWeight s ≤
      (n.primesLE.card : ℝ)*Real.log n-primeWeight n.primesLE := by
  have gap (t : Finset ℕ) :
      (t.card : ℝ)*Real.log n-primeWeight t = ∑ p ∈ t, (Real.log n-Real.log p) := by
    simp [primeWeight, Finset.sum_sub_distrib]
  have nonneg (p : ℕ) (hp : p ∈ n.primesLE) : 0 ≤ Real.log n - Real.log p := by
    have b := Nat.mem_primesLE.mp hp
    exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast b.2.pos) (by exact_mod_cast b.1))
  rw [gap,gap]
  exact ⟨Finset.sum_nonneg (fun p hp => nonneg p (hs hp)),
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => nonneg p hp)⟩

theorem count_limit_of_weight {s : ℕ → Finset ℕ} (hs : ∀ n, s n ⊆ n.primesLE) {d : ℝ}
    (hw : Tendsto (fun n : ℕ => primeWeight (s n)/n) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => ((s n).card : ℝ)*Real.log n/n) atTop (𝓝 d) := by
  have bound := allCount_limit.sub allWeight_limit
  have van : Tendsto (fun n : ℕ => ((s n).card : ℝ)*Real.log n/n-primeWeight (s n)/n)
      atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards with n
      rw [←sub_div]; exact div_nonneg (weight_gap (hs n)).1 (by positivity)
    · filter_upwards with n
      apply (show _ ≤ ((n.primesLE.card : ℝ)*Real.log n/n-primeWeight n.primesLE/n) from ?_)
      rw [←sub_div,←sub_div]; exact div_le_div_of_nonneg_right (weight_gap (hs n)).2 (by positivity)
    · simpa only [sub_self] using bound
  simpa only [sub_add_cancel, zero_add] using van.add hw

theorem residueCount_limit {q : ℕ} (hq : 0 < q) (R : Finset ℕ)
    (classes : ∀ a ∈ R, a.Coprime q ∧ a < q) :
    Tendsto (fun n : ℕ => ((residuePrimes R q n).card : ℝ)*Real.log n/n)
      atTop (𝓝 ((R.card : ℝ)/q.totient)) :=
  count_limit_of_weight (fun _ => Finset.filter_subset _ _) (residueWeight_limit hq R classes)

/-! ## Primes compatible with a prescribed prime -/

open Filter Finset Real
open scoped Topology

theorem permitted_residue {p q : ℕ} (hp : p.Prime) (big : 5 ≤ p)
    (hq : q.Prime) (ne : p ≠ q) :
    ¬p ∣ q^2-1 ↔ q % p ∈ Icc 2 (p-2) := by
  have nonzero : q % p ≠ 0 := fun h =>
    ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h))
  have size := Nat.mod_lt q hp.pos
  have one : p ∣ q-1 ↔ q % p = 1 := by
    rw [←Nat.modEq_iff_dvd' hq.one_le]
    change 1 % p = q % p ↔ _
    rw [Nat.mod_eq_of_lt hp.one_lt,eq_comm]
  have last : p ∣ q+1 ↔ q % p = p-1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt]
    by_cases edge : q % p + 1 = p
    · rw [edge,Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (show q%p+1 < p by omega)]; omega
  rw [prime_dvd_sq_sub_one hp hq.pos,one,last,mem_Icc]
  omega

noncomputable def partners (p n : ℕ) : Finset ℕ :=
  n.primesLE.filter (fun q => q ≠ p ∧ ¬p ∣ q^2-1 ∧ ¬q ∣ p^2-1)

theorem partners_limits {p : ℕ} (hp : p.Prime) (big : 5 ≤ p) :
    Tendsto (fun n : ℕ => ((partners p n).card : ℝ)*Real.log n/n) atTop
      (𝓝 (((p-3 : ℕ) : ℝ)/(p-1 : ℕ))) := by
  let R := Icc 2 (p-2)
  have cr (a : ℕ) (ha : a ∈ R) : a.Coprime p ∧ a < p := by
    have bounds := mem_Icc.mp ha
    refine ⟨Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr ?_),by omega⟩
    intro divides
    have := Nat.le_of_dvd (by omega : 0 < a) divides
    omega
  have card : R.card = p-3 := by simp only [R,Nat.card_Icc]; omega
  have ap := residueCount_limit hp.pos R cr
  rw [card,Nat.totient_prime hp] at ap
  have sets (n : ℕ) : partners p n ⊆ residuePrimes R p n ∧
      residuePrimes R p n ⊆ partners p n ∪ Iic (p^2) := by
    constructor
    · intro q hq
      have info := Finset.mem_filter.mp hq
      have pq := (Nat.mem_primesLE.mp info.1).2
      exact Finset.mem_filter.mpr ⟨info.1,(permitted_residue hp big pq info.2.1.symm).mp info.2.2.1⟩
    · intro q hq
      have info := mem_filter.mp hq
      by_cases little : q ≤ p^2
      · exact mem_union_right _ (mem_Iic.mpr little)
      have lp : p < q := by nlinarith
      have pq := (Nat.mem_primesLE.mp info.1).2
      apply mem_union_left _
      refine mem_filter.mpr ⟨info.1,lp.ne', (permitted_residue hp big pq lp.ne).mpr info.2,?_⟩
      intro divides
      have square := Nat.pow_le_pow_left big 2
      have pos : 0 < p^2-1 := by norm_num at square; omega
      have := Nat.le_of_dvd pos divides
      omega
  have gap (n : ℕ) : 0 ≤ ((residuePrimes R p n).card : ℝ)-(partners p n).card ∧
      ((residuePrimes R p n).card : ℝ)-(partners p n).card ≤ (Iic (p^2)).card := by
    have h1 := card_le_card (sets n).1
    have h2 := (card_le_card (sets n).2).trans (card_union_le _ _)
    constructor <;> exact_mod_cast (by omega)
  have logRate : Tendsto (fun n : ℕ => Real.log n/(n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr'
    filter_upwards with n
    simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  have err : Tendsto (fun n : ℕ =>
      (((residuePrimes R p n).card : ℝ)-(partners p n).card)*(Real.log n/n)) atTop (𝓝 0) := by
    apply squeeze_zero'
    · exact Eventually.of_forall fun n => mul_nonneg (gap n).1
        (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _))
    · exact Eventually.of_forall fun n => mul_le_mul_of_nonneg_right (gap n).2
        (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _))
    · simpa only [mul_zero] using logRate.const_mul (((Iic (p^2)).card : ℕ) : ℝ)
  have result := ap.sub err
  rw [sub_zero] at result
  apply result.congr'
  filter_upwards with n
  ring

/-- The fraction of all primes that can accompany a fixed prime in a compatible product. -/
theorem partners_relative_density {p : ℕ} (hp : p.Prime) (big : 5 ≤ p) :
    Tendsto (fun n : ℕ => ((partners p n).card : ℝ) / n.primesLE.card) atTop
      (𝓝 (((p-3 : ℕ) : ℝ)/(p-1 : ℕ))) := by
  have h := (partners_limits hp big).div allCount_limit one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have one : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ln : Real.log n ≠ 0 := (Real.log_pos one).ne'
  have nn : (n : ℝ) ≠ 0 := by positivity
  change (((partners p n).card : ℝ)*Real.log n/n) / ((n.primesLE.card : ℝ)*Real.log n/n) = _
  rw [div_div_div_cancel_right₀ nn, mul_div_mul_right _ _ ln]

/-! ## Counting sieve residues and bounding the Euler product -/

open Filter Finset Real
open scoped Topology

/-- Natural representatives of the sieve classes, suitable for the fixed-modulus PNT. -/
noncomputable def sieveResidues (d k : ℕ) (h : ℤ) : Finset ℕ := by
  classical
  exact (range d).filter fun a => AdmissibleResidue k h (a : ZMod d)

theorem sieveResidues_mem {d k a : ℕ} {h : ℤ} :
    a ∈ sieveResidues d k h ↔ a < d ∧ AdmissibleResidue k h (a : ZMod d) := by
  classical
  simp [sieveResidues]

theorem sieveResidues_card {d : ℕ} (hd : 0 < d) (k : ℕ) (h : ℤ) :
    (sieveResidues d k h).card = sieveCard d k h := by
  let : NeZero d := ⟨hd.ne'⟩
  let e : {a // a ∈ sieveResidues d k h} ≃ {x : ZMod d // AdmissibleResidue k h x} :=
    { toFun := fun a => ⟨(a.val : ZMod d), (sieveResidues_mem.mp a.property).2⟩
      invFun := fun x => ⟨x.val.val, sieveResidues_mem.mpr
        ⟨x.val.val_lt, by simpa only [ZMod.natCast_zmod_val] using x.property⟩⟩
      left_inv := fun a => Subtype.ext (ZMod.val_natCast_of_lt (sieveResidues_mem.mp a.property).1)
      right_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.val) }
  simpa only [Nat.card_eq_finsetCard, sieveCard] using Nat.card_congr e

theorem sieveCount_limit {d : ℕ} (hd : 0 < d) (k : ℕ) (h : ℤ) :
    Tendsto (fun n : ℕ => ((residuePrimes (sieveResidues d k h) d n).card : ℝ)*
      Real.log n/n) atTop (𝓝 ((sieveCard d k h : ℝ)/d.totient)) := by
  rw [←sieveResidues_card hd]
  apply residueCount_limit hd
  intro a ha
  exact ⟨(ZMod.isUnit_iff_coprime a d).mp (sieveResidues_mem.mp ha).2.1,
    (sieveResidues_mem.mp ha).1⟩

theorem large_reciprocal_sum (B m : ℕ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ B ≤ p) ∧ (m : ℝ)/2 ≤ ∑ p ∈ S, (1 : ℝ)/p := by
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨S,hS,hsum⟩ := ih
    let K := max B (S.sup id + 1)
    let T := (4 ^ (K.primesBelow.card + 1)).succ.primesBelow \ K.primesBelow
    have tail := one_half_le_sum_primes_ge_one_div K
    have ht (p : ℕ) (hp : p ∈ T) : p.Prime ∧ K ≤ p := by
      obtain ⟨up,lo⟩ := mem_sdiff.mp hp
      have prime := (Nat.mem_primesBelow.mp up).2
      exact ⟨prime,by by_contra! small; exact lo (Nat.mem_primesBelow.mpr ⟨small,prime⟩)⟩
    have d : Disjoint S T := by
      apply disjoint_left.mpr
      intro p hs hp
      have below : p ≤ S.sup id := le_sup (f := id) hs
      have above := (ht p hp).2
      have := le_max_right B (S.sup id + 1)
      omega
    refine ⟨S ∪ T,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact hS p h
      · exact ⟨(ht p h).1,(le_max_left _ _).trans (ht p h).2⟩
    · rw [sum_union d, Nat.cast_succ]
      change 1 / 2 ≤ ∑ p ∈ T, (1 : ℝ) / p at tail
      linarith

theorem exists_small_sieve_product (B : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ B ≤ p) ∧
        (∏ p ∈ S, (((p-2 : ℕ) : ℝ)/(p-1 : ℕ))) < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (-2*Real.log ε)
  obtain ⟨S,sp,hs⟩ := large_reciprocal_sum B m
  refine ⟨S,sp,?_⟩
  have bound (p : ℕ) (h : p ∈ S) : (((p-2 : ℕ) : ℝ)/(p-1 : ℕ)) ≤ Real.exp (-(1/(p:ℝ))) := by
    have pp := (sp p h).1.two_le
    have pos : (0:ℝ) < p := by exact_mod_cast (sp p h).1.pos
    have one : (0:ℝ) < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (sp p h).1.one_lt)
    apply le_trans _ (Real.one_sub_le_exp_neg (1/(p:ℝ)))
    rw [Nat.cast_sub pp, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, Nat.cast_ofNat]
    apply (div_le_iff₀ one).mpr
    field_simp
    linarith
  calc
    _ ≤ ∏ p ∈ S, Real.exp (-(1/(p:ℝ))) :=
      prod_le_prod (fun i _ => by positivity) bound
    _ = Real.exp (-(∑ p ∈ S, (1:ℝ)/p)) := by rw [←Real.exp_sum, sum_neg_distrib]
    _ < ε := by
      rw [←Real.exp_log he]
      apply Real.exp_lt_exp.mpr
      linarith

/-! ## Applying the finite sieve to prime values -/

open Finset Filter Real
open scoped Topology

private theorem sieveCard_one (k : ℕ) (h : ℤ) : sieveCard 1 k h = 1 := by
  have unit (x : ZMod 1) : IsUnit x := (Subsingleton.elim x 1) ▸ isUnit_one
  let : Unique {x : ZMod 1 // AdmissibleResidue k h x} :=
    { default := ⟨0,unit _,unit _⟩, uniq := fun a => Subtype.ext (Subsingleton.elim _ _) }
  exact Nat.card_unique

theorem sieve_ratio {S : Finset ℕ} (k : ℕ) (h : ℤ)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ k ∧ (h : ZMod p) ≠ 0) :
    (sieveCard (∏ p ∈ S, p) k h : ℝ)/((∏ p ∈ S, p).totient : ℝ) =
      ∏ p ∈ S, (((p-2 : ℕ) : ℝ)/(p-1 : ℕ)) := by
  induction S using Finset.induction_on with
  | empty => simp [sieveCard_one]
  | insert p S fresh ih =>
    have hp := hs p (mem_insert_self p S)
    have sub (q : ℕ) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    have cop : p.Coprime (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes hp.1 (sub q hq).1).mpr (fun e => fresh (e ▸ hq)))
    rw [prod_insert fresh,prod_insert fresh,sieveCard_mul cop,Nat.totient_mul cop,
      Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm,sieveCard_prime hp.1 hp.2.1 h hp.2.2,
      Nat.totient_prime hp.1,ih sub]

theorem small_sieve_modulus {k : ℕ} (hk : 0 < k) {h : ℤ} (sign : h = 1 ∨ h = -1)
    {ε : ℝ} (he : 0 < ε) : ∃ d : ℕ, 0 < d ∧ (sieveCard d k h : ℝ)/d.totient < ε := by
  obtain ⟨S,sp,small⟩ := exists_small_sieve_product (k+1) he
  refine ⟨∏ p ∈ S, p,prod_pos (fun p hp => (sp p hp).1.pos),?_⟩
  rw [sieve_ratio]
  · exact small
  · intro p hp
    have pp := (sp p hp).1
    let : Fact p.Prime := ⟨pp⟩
    refine ⟨pp,?_,?_⟩
    · intro dv
      have := Nat.le_of_dvd hk dv
      have := (sp p hp).2
      omega
    · rcases sign with rfl | rfl <;> simp

noncomputable def primeValues (f : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  n.primesLE.filter (fun p => (f p).Prime)

private theorem log_over_nat : Tendsto (fun n : ℕ => Real.log n/(n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply, pow_one, one_mul, add_zero]

theorem sieve_prime_values {f : ℕ → ℕ} {k : ℕ} (hk : 0 < k) {h : ℤ} (sign : h = 1 ∨ h = -1)
    (linear : ∀ d : ℕ, ∀ᶠ p : ℕ in atTop, d < f p ∧
      (f p : ZMod d) = (k : ZMod d)*(p : ZMod d)+(h : ZMod d)) :
    Tendsto (fun n : ℕ => ((primeValues f n).card : ℝ)*Real.log n/n) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _))
  · intro b hb
    obtain ⟨d,hd,small⟩ := small_sieve_modulus hk sign hb
    let : NeZero d := ⟨hd.ne'⟩
    obtain ⟨B,hB⟩ := eventually_atTop.1 ((linear d).and (eventually_gt_atTop d))
    let R := sieveResidues d k h
    have cardinal (n : ℕ) : (primeValues f n).card ≤ (residuePrimes R d n).card + (Iic B).card := by
      apply (card_le_card (t := residuePrimes R d n ∪ Iic B) ?_).trans (card_union_le _ _)
      intro p hp
      by_cases low : p ≤ B
      · exact mem_union_right _ (mem_Iic.mpr low)
      have hBig := hB p (by omega)
      obtain ⟨H,pf⟩ := mem_filter.mp hp
      have pp := (Nat.mem_primesLE.mp H).2
      have cop {q : ℕ} (pr : q.Prime) (large : d < q) : q.Coprime d :=
        pr.coprime_iff_not_dvd.mpr (fun dv => (not_lt_of_ge (Nat.le_of_dvd hd dv)) large)
      apply mem_union_left _
      apply mem_filter.mpr
      refine ⟨H,sieveResidues_mem.mpr ⟨Nat.mod_lt p hd,?_⟩⟩
      rw [←ZMod.val_natCast d p, ZMod.natCast_zmod_val]
      exact ⟨(ZMod.isUnit_iff_coprime _ _).mpr (cop pp hBig.2),
        hBig.1.2 ▸ (ZMod.isUnit_iff_coprime _ _).mpr (cop pf hBig.1.1)⟩
    have upper : Tendsto (fun n : ℕ => ((residuePrimes R d n).card : ℝ)*Real.log n/n +
        ((Iic B).card : ℝ)*(Real.log n/n)) atTop (𝓝 ((sieveCard d k h : ℝ)/d.totient)) := by
      simpa only [mul_zero,add_zero] using (sieveCount_limit hd k h).add
        (log_over_nat.const_mul ((Iic B).card : ℝ))
    filter_upwards [upper.eventually_lt_const small] with n hn
    apply lt_of_le_of_lt _ hn
    have hcard : ((primeValues f n).card : ℝ) ≤
        ((residuePrimes R d n).card : ℝ) + ((Iic B).card : ℝ) := by exact_mod_cast cardinal n
    calc _ ≤ (((residuePrimes R d n).card : ℝ)+((Iic B).card : ℝ))*Real.log n/n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Real.log_natCast_nonneg n))
          (Nat.cast_nonneg _)
      _ = _ := by ring

/-! ## Prime pairs in linear patterns -/

open Filter Finset Real
open scoped Topology

theorem relative_zero_of_scaled {s : ℕ → Finset ℕ}
    (hs : Tendsto (fun n : ℕ => ((s n).card : ℝ)*Real.log n/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((s n).card : ℝ)/n.primesLE.card) atTop (𝓝 0) := by
  have h := hs.div allCount_limit one_ne_zero
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have one : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ln : Real.log n ≠ 0 := (Real.log_pos one).ne'
  have nn : (n:ℝ) ≠ 0 := by positivity
  change (((s n).card : ℝ)*Real.log n/n)/((n.primesLE.card : ℝ)*Real.log n/n) = _
  rw [div_div_div_cancel_right₀ nn, mul_div_mul_right _ _ ln]

/-- For fixed positive k, primes p with kp+1 prime and those with kp−1 prime
each have relative density zero among all primes. -/
theorem linear_prime_pairs {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((primeValues (fun p => k*p+1) n).card : ℝ)/n.primesLE.card)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((primeValues (fun p => k*p-1) n).card : ℝ)/n.primesLE.card)
      atTop (𝓝 0) := by
  have high (p : ℕ) : p ≤ k*p := by
    simpa only [one_mul] using Nat.mul_le_mul_right p (show 1 ≤ k by omega)
  constructor
  · apply relative_zero_of_scaled
    apply sieve_prime_values (h := 1) hk (Or.inl rfl)
    intro d
    filter_upwards [eventually_ge_atTop d] with p hp
    refine ⟨by have := high p; omega,?_⟩
    simp
  · apply relative_zero_of_scaled
    apply sieve_prime_values (h := -1) hk (Or.inr rfl)
    intro d
    filter_upwards [eventually_ge_atTop (d+2)] with p hp
    have h := high p
    refine ⟨by omega,?_⟩
    simp [Nat.cast_sub (by omega : 1 ≤ k*p),sub_eq_add_neg]

/-! ## Loss at the lower end of a proportional interval -/

open Finset Filter Real
open scoped Topology

theorem division_cutoff {n K : ℕ} (hk : 0 < K) : n+1 ≤ K*(n/K+1) := by
  have small := Nat.mod_lt n hk
  have eq := Nat.mod_add_div n K
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem low_prime_fraction {K : ℕ} (hk : 0 < K) :
    ∀ᶠ n : ℕ in atTop, (((n/K).primesLE.card : ℝ)/n.primesLE.card) ≤ 8/(K:ℝ) := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((allCount_limit.eventually_lt_const (by norm_num : (1:ℝ)<2)).and
    (allCount_limit.eventually_const_lt (by norm_num : (1/2:ℝ)<1)))
  filter_upwards [eventually_ge_atTop ((max B (K+2))*K)] with n hn
  let q := n/K
  have hi : max B (K+2) ≤ q := (Nat.le_div_iff_mul_le hk).mpr hn
  have qb : B ≤ q := (le_max_left _ _).trans hi
  have qk : K+2 ≤ q := (le_max_right _ _).trans hi
  have qn : q ≤ n := Nat.div_le_self n K
  have qpos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have nn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have posk : (0:ℝ)<K := by exact_mod_cast hk
  have poslog : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have low : (1/2:ℝ)*n ≤ (n.primesLE.card:ℝ)*Real.log n :=
    (le_div_iff₀ nn).mp (hB n (qb.trans qn)).2.le
  have up : (q.primesLE.card:ℝ)*Real.log q ≤ 2*q :=
    (div_le_iff₀ qpos).mp (hB q qb).1.le
  have nnq : (n:ℝ) ≤ (K:ℝ)*((q:ℝ)+1) := by
    exact_mod_cast (Nat.le_of_succ_le (division_cutoff (n := n) hk))
  have qkr : (K:ℝ)+2 ≤ q := by exact_mod_cast qk
  have sq : (n:ℝ) ≤ (q:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (q:ℝ)-K-1 by linarith) (show 0 ≤ (q:ℝ)+1 by positivity)]
  have logs : Real.log n ≤ 2*Real.log (q:ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log nn sq
  have floor : (K:ℝ)*q ≤ n := by
    exact_mod_cast (Nat.mul_comm K q ▸ Nat.div_mul_le_self n K : K*q ≤ n)
  have cn : (0:ℝ)<n.primesLE.card := by
    exact_mod_cast card_pos.mpr ⟨2,Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩⟩
  apply (div_le_div_iff₀ cn posk).mpr
  apply le_of_mul_le_mul_right (a := Real.log n) _ poslog
  calc
    (q.primesLE.card : ℝ)*K*Real.log n ≤ (q.primesLE.card:ℝ)*K*(2*Real.log q) := by gcongr
    _ = (2*(K:ℝ))*((q.primesLE.card:ℝ)*Real.log q) := by ring
    _ ≤ (2*(K:ℝ))*(2*q) := by gcongr
    _ = 4*((K:ℝ)*q) := by ring
    _ ≤ 4*n := by gcongr
    _ ≤ 8*((n.primesLE.card:ℝ)*Real.log n) := by linarith
    _ = 8*(n.primesLE.card:ℝ)*Real.log n := by ring

noncomputable def pairHits (k n : ℕ) : Finset ℕ :=
  n.primesLE.filter (fun p => (k*p-1).Prime ∨ (k*p+1).Prime)

theorem pairHits_relative_zero {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((pairHits k n).card : ℝ)/n.primesLE.card) atTop (𝓝 0) := by
  obtain ⟨pos,neg⟩ := linear_prime_pairs hk
  apply squeeze_zero'
  · exact Eventually.of_forall fun n => by positivity
  · apply Eventually.of_forall
    intro n
    have sub : pairHits k n ⊆ primeValues (fun p => k*p+1) n ∪ primeValues (fun p => k*p-1) n := by
      intro p hp
      obtain ⟨pp,h|h⟩ := mem_filter.mp hp
      · exact mem_union_right _ (mem_filter.mpr ⟨pp,h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨pp,h⟩)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    change _ ≤ ((primeValues (fun p => k*p+1) n).card : ℝ)/n.primesLE.card +
      ((primeValues (fun p => k*p-1) n).card : ℝ)/n.primesLE.card
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (Nat.cast_nonneg _)
  · simpa only [add_zero] using pos.add neg

theorem bounded_pair_error (K : ℕ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Icc 1 K, ((pairHits k n).card:ℝ)/n.primesLE.card) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum (Icc 1 K) (fun k hk => pairHits_relative_zero (mem_Icc.mp hk).1)

/-! ## Maximum sizes of compatible prime subsets -/

open Finset Filter Real
open scoped Topology

/-- Maximum cardinality of a compatible subset of a finite collection of primes. -/
noncomputable def maxSize (s : Finset ℕ) : ℕ := by
  classical
  exact (s.powerset.filter Compatible).sup Finset.card

theorem maxSize_le (s : Finset ℕ) : maxSize s ≤ s.card := by
  classical
  exact Finset.sup_le (fun t ht => card_le_card (mem_powerset.mp (mem_filter.mp ht).1))

theorem card_le_maxSize {t s : Finset ℕ} (hs : t ⊆ s) (hc : Compatible t) :
    t.card ≤ maxSize s := by
  classical
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hs,hc⟩)

theorem maxSize_loss_bound {s : Finset ℕ} {n K : ℕ} (hs : s ⊆ n.primesLE) (hk : 0 < K) :
    ((s.card : ℝ) - maxSize s)/n.primesLE.card ≤
      (((n/K).primesLE.card : ℝ)/n.primesLE.card) +
      ∑ k ∈ Icc 1 K, ((pairHits k n).card : ℝ)/n.primesLE.card := by
  classical
  let L := n/K+1
  have cp : Compatible (retained s L K) := retained_compatible
    (fun p hp => (Nat.mem_primesLE.mp (hs hp)).2) (by
      intro q hq
      have b := (Nat.mem_primesLE.mp (hs hq)).1
      exact (Nat.succ_le_succ b).trans (division_cutoff hk))
  have h1 := card_le_maxSize (t := retained s L K) (fun p hp => (mem_retained.mp hp).1) cp
  have h2 : (s.filter (· < L)).card ≤ (n/K).primesLE.card := by
    apply card_le_card
    intro p hp
    obtain ⟨mem,low⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.lt_succ_iff.mp low,(Nat.mem_primesLE.mp (hs mem)).2⟩
  have h3 : (∑ k ∈ Icc 1 K, (s.filter (fun p => (k*p-1).Prime ∨ (k*p+1).Prime)).card) ≤
      ∑ k ∈ Icc 1 K, (pairHits k n).card := by
    apply Finset.sum_le_sum
    intro k _
    exact card_le_card (fun p hp => mem_filter.mpr ⟨hs (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have final := (retained_count s L K).trans (Nat.add_le_add (Nat.add_le_add h1 h2) h3)
  have bound : (s.card : ℝ) ≤ (maxSize s:ℝ)+((n/K).primesLE.card:ℝ)+
      ∑ k ∈ Icc 1 K, ((pairHits k n).card:ℝ) := by exact_mod_cast final
  rw [←Finset.sum_div,←add_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- Any subset of the primes up to n can be made compatible by deleting
o(π(n)) of its members, uniformly in the chosen subsets. -/
theorem compatible_loss (s : ℕ → Finset ℕ) (hs : ∀ n, s n ⊆ n.primesLE) :
    Tendsto (fun n => (((s n).card : ℝ)-maxSize (s n))/n.primesLE.card) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (div_nonneg (sub_nonneg.mpr
      (by exact_mod_cast maxSize_le (s n))) (Nat.cast_nonneg _))
  · intro b hb
    obtain ⟨K,big⟩ := exists_nat_gt (max (16/b) 1)
    have kr : (0:ℝ)<K := lt_trans zero_lt_one ((le_max_right _ _).trans_lt big)
    have bk := (div_lt_iff₀ hb).mp ((le_max_left (16/b) 1).trans_lt big)
    have rate : 8/(K:ℝ) < b/2 := (div_lt_iff₀ kr).mpr (by nlinarith)
    have kpos : 0<K := by exact_mod_cast kr
    filter_upwards [low_prime_fraction kpos, (bounded_pair_error K).eventually_lt_const (half_pos hb)]
      with n low pairs
    exact (maxSize_loss_bound (hs n) kpos).trans_lt (by linarith)

/-- In a set of primes of positive relative density, the maximum compatible
subset of each prefix contains a proportion tending to one. -/
theorem compatible_fraction (s : ℕ → Finset ℕ) (hs : ∀ n, s n ⊆ n.primesLE) {δ : ℝ}
    (positive : 0 < δ) (density : Tendsto (fun n => ((s n).card : ℝ)/n.primesLE.card) atTop (𝓝 δ)) :
    Tendsto (fun n => ((maxSize (s n):ℝ)/(s n).card)) atTop (𝓝 1) := by
  have loss := (compatible_loss s hs).div density positive.ne'
  have limit := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).sub loss
  rw [zero_div,sub_zero] at limit
  apply limit.congr'
  filter_upwards [density.eventually_const_lt positive] with n hn
  change 0 < ((s n).card : ℝ)/n.primesLE.card at hn
  have cn : (n.primesLE.card : ℝ) ≠ 0 := by
    intro z
    rw [z,div_zero] at hn
    exact (lt_irrefl 0) hn
  have sn : ((s n).card : ℝ) ≠ 0 := by
    intro z
    rw [z,zero_div] at hn
    exact (lt_irrefl 0) hn
  change 1-((((s n).card : ℝ)-maxSize (s n))/n.primesLE.card)/(((s n).card:ℝ)/n.primesLE.card) = _
  rw [div_div_div_cancel_right₀ cn]
  field_simp
  ring

end A350340
