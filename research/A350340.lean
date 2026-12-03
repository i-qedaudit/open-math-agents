import OMAStatements.S_oeis_a350340

/-!
# Compatible prime sets for A350340

The finite sets below use the prime-factor condition in the OEIS entry for
Corneth and Song's conjecture. On a proportional interval, the deletion
estimate bounds the loss by counts for finitely many linear expressions.

Source: https://oeis.org/A350340
Credit: @i-qedaudit
-/

namespace A350340

open Finset
open OMA.S_oeis_a350340

def Compatible (s : Finset ℕ) : Prop :=
  (∀ p ∈ s, Nat.Prime p) ∧ ∀ p ∈ s, ∀ q ∈ s, ¬p ∣ q^2 - 1

theorem Compatible.subset {s t : Finset ℕ} (h : Compatible s) (ht : t ⊆ s) :
    Compatible t :=
  ⟨fun p hp => h.1 p (ht hp), fun p hp q hq => h.2 p (ht hp) q (ht hq)⟩

theorem Compatible.good {s : Finset ℕ} (h : Compatible s) :
    Good s.card (∏ p ∈ s, p) := by
  have sf : Squarefree (∏ p ∈ s, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
      (fun p hp => (h.1 p hp).squarefree)
    change IsRelPrime p q
    rw [←Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (h.1 p hp) (h.1 q hq)).mpr ne
  exact ⟨sf, by rw [Nat.primeFactors_prod h.1], by simpa only [Nat.primeFactors_prod h.1] using h.2⟩

theorem good_iff {n k : ℕ} : Good n k ↔
    ∃ s : Finset ℕ, Compatible s ∧ s.card = n ∧ (∏ p ∈ s, p) = k := by
  constructor
  · intro h
    exact ⟨k.primeFactors, ⟨fun p hp => (Nat.mem_primeFactors.mp hp).1, h.2.2⟩,
      h.2.1, Nat.prod_primeFactors_of_squarefree h.1⟩
  · rintro ⟨s,hs,rfl,rfl⟩
    exact hs.good

theorem prime_dvd_sq_sub_one {p q : ℕ} (hp : p.Prime) (hq : 0 < q) :
    p ∣ q^2 - 1 ↔ p ∣ q - 1 ∨ p ∣ q + 1 := by
  have fac : q^2 - 1 = (q-1)*(q+1) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    have e : (r+1)^2 = r*(r+1+1)+1 := by ring
    omega
  rw [fac, hp.dvd_mul]

/-- Small possible quotients in a conflicting pair of primes. -/
def pairAt (k p : ℕ) : Prop := (k*p-1).Prime ∨ (k*p+1).Prime

/-- Delete from the upper interval the primes that have a potential conflict
with one of the allowed quotients. -/
noncomputable def retained (s : Finset ℕ) (L K : ℕ) : Finset ℕ := by
  classical
  exact s.filter (fun p => L ≤ p ∧ ∀ k ∈ Icc 1 K, ¬pairAt k p)

@[simp] theorem mem_retained {p L K : ℕ} {s : Finset ℕ} :
    p ∈ retained s L K ↔ p ∈ s ∧ L ≤ p ∧ ∀ k ∈ Icc 1 K, ¬pairAt k p := by
  classical
  simp only [retained, mem_filter]

theorem conflict_gives_quotient {p q L K : ℕ} (hp : p.Prime) (hq : q.Prime)
    (large : L ≤ p) (small : q+1 ≤ K*L) (conflict : p ∣ q^2-1) :
    ∃ k ∈ Icc 1 K, pairAt k p := by
  have maxVal := small.trans (Nat.mul_le_mul_left K large)
  rcases (prime_dvd_sq_sub_one hp hq.pos).mp conflict with a | b
  · obtain ⟨k,hk⟩ := a
    have pos := hq.two_le
    have le : p * k ≤ p * K := by rw [←hk, Nat.mul_comm p K]; omega
    have kbound := Nat.le_of_mul_le_mul_left le hp.pos
    have nonzero : k ≠ 0 := by rintro rfl; simp at hk; omega
    refine ⟨k,mem_Icc.mpr ⟨Nat.pos_of_ne_zero nonzero,kbound⟩, Or.inr ?_⟩
    convert hq using 1
    rw [Nat.mul_comm, ←hk]; omega
  · obtain ⟨k,hk⟩ := b
    have le : p * k ≤ p * K := by rw [←hk, Nat.mul_comm p K]; omega
    have kbound := Nat.le_of_mul_le_mul_left le hp.pos
    have nonzero : k ≠ 0 := by rintro rfl; simp at hk
    refine ⟨k,mem_Icc.mpr ⟨Nat.pos_of_ne_zero nonzero,kbound⟩, Or.inl ?_⟩
    convert hq using 1
    rw [Nat.mul_comm, ←hk]; omega

theorem retained_compatible {s : Finset ℕ} {L K : ℕ} (prime : ∀ p ∈ s, p.Prime)
    (small : ∀ q ∈ s, q+1 ≤ K*L) : Compatible (retained s L K) := by
  classical
  refine ⟨fun p hp => prime p (mem_retained.mp hp).1, ?_⟩
  intro p hp q hq c
  have ps := (mem_retained.mp hp).1
  have qs := (mem_retained.mp hq).1
  have keep := (mem_retained.mp hp).2
  obtain ⟨k,hk,hit⟩ := conflict_gives_quotient (prime p ps) (prime q qs) keep.1 (small q qs) c
  exact keep.2 k hk hit

theorem retained_count (s : Finset ℕ) (L K : ℕ) :
    s.card ≤ (retained s L K).card + (s.filter (· < L)).card +
      ∑ k ∈ Icc 1 K, (s.filter (fun p => (k*p-1).Prime ∨ (k*p+1).Prime)).card := by
  classical
  let E := fun k : ℕ => s.filter (fun p => (k*p-1).Prime ∨ (k*p+1).Prime)
  let small := s.filter (· < L)
  have cover : s ⊆ ((retained s L K ∪ small) ∪ (Icc 1 K).biUnion E) := by
    intro p hp
    by_cases lo : p < L
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,lo⟩) |> mem_union_left _
    by_cases exc : ∃ k ∈ Icc 1 K, pairAt k p
    · obtain ⟨k,hk,h⟩ := exc
      exact mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hp,h⟩⟩)
    · apply mem_union_left _ (mem_union_left _ ?_)
      exact mem_retained.mpr ⟨hp, Nat.le_of_not_gt lo, fun k hk h => exc ⟨k,hk,h⟩⟩
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_biUnion_le))

/-! ## Extension to every larger cardinality -/

open Finset OMA.S_oeis_a350340

theorem avoid_square {p q : ℕ} (qpos : 0 < q) (large : 5 ≤ p)
    (same : q ≡ 2 [MOD p]) : ¬p ∣ q^2-1 := by
  intro bad
  have qone : 1 ≡ q^2 [MOD p] := (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (pow_pos qpos 2))).mpr bad
  have small : 1 ≡ 4 [MOD p] := qone.trans (same.pow 2)
  change 1 % p = 4 % p at small
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at small
  contradiction

theorem extend_one {s : Finset ℕ} (hs : Compatible s) (large : ∀ p ∈ s, 5 ≤ p) (N : ℕ) :
    ∃ q, N < q ∧ 5 ≤ q ∧ q ∉ s ∧ Compatible (insert q s) := by
  let m := ∏ p ∈ s, p
  have pos : 0 < m := Finset.prod_pos (fun p hp => (hs.1 p hp).pos)
  have cop : Nat.Coprime 2 m := Nat.coprime_prod_right_iff.mpr fun p hp =>
    (Nat.coprime_primes Nat.prime_two (hs.1 p hp)).mpr (by have := large p hp; omega)
  obtain ⟨q,big,qp,cong⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max N (max 5 (m^2))) pos.ne' cop
  have gr : q > N ∧ 5 ≤ q ∧ m^2 < q := by omega
  have member_bound (p : ℕ) (hp : p ∈ s) : p ≤ m :=
    Nat.le_of_dvd pos (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp)
  have pp_le (p : ℕ) (hp : p ∈ s) : p^2 ≤ m^2 := Nat.pow_le_pow_left (member_bound p hp) _
  have fresh : q ∉ s := by
    intro h
    have sq := pp_le q h
    have := qp.two_le
    nlinarith
  refine ⟨q,gr.1,gr.2.1,fresh,?_,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact qp
    · exact hs.1 p h
  · intro p hpi r hri
    rcases mem_insert.mp hpi with ep | pin
    · subst p
      rcases mem_insert.mp hri with er | rin
      · subst r
        intro dv
        have hmod : 1 ≡ q^2 [MOD q] := (Nat.modEq_iff_dvd'
          (Nat.succ_le_of_lt (pow_pos qp.pos 2))).mpr dv
        have z : q^2 % q = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
        change 1 % q = q^2 % q at hmod
        rw [Nat.mod_eq_of_lt qp.one_lt, z] at hmod
        contradiction
      · intro dv
        have hpow := pp_le r rin
        have hfour := Nat.pow_le_pow_left (hs.1 r rin).two_le 2
        have actual : 0 < r^2-1 := by norm_num at hfour; omega
        have := Nat.le_of_dvd actual dv
        omega
    · rcases mem_insert.mp hri with er | rin
      · subst r
        exact avoid_square qp.pos (large p pin)
          (cong.of_dvd (Finset.dvd_prod_of_mem (fun p : ℕ => p) pin))
      · exact hs.2 p pin r rin

theorem extend_by {s : Finset ℕ} (hs : Compatible s) (large : ∀ p ∈ s, 5 ≤ p) (r : ℕ) :
    ∃ t : Finset ℕ, s ⊆ t ∧ Compatible t ∧ (∀ p ∈ t, 5 ≤ p) ∧ t.card = s.card+r := by
  induction r with
  | zero => exact ⟨s,Subset.rfl,hs,large,by simp⟩
  | succ r ih =>
    obtain ⟨t,st,ht,lt,ct⟩ := ih
    obtain ⟨q,_,lq,nq,hq⟩ := extend_one ht lt 0
    refine ⟨insert q t,st.trans (subset_insert _ _),hq,?_,?_⟩
    · intro p hp
      exact (mem_insert.mp hp).elim (fun e => e ▸ lq) (lt p)
    · rw [card_insert_of_notMem nq,ct]; omega

theorem a_good (n : ℕ) : Good n (a n) := by
  have empty : Compatible (∅ : Finset ℕ) := by simp [Compatible]
  obtain ⟨t,_,ht,_,ct⟩ := extend_by empty (by simp) n
  have h : t.card = n := by simpa using ct
  exact Nat.sInf_mem (s := {k : ℕ | Good n k}) ⟨_, h ▸ ht.good⟩

/-! ## The initial values -/

open Finset OMA.S_oeis_a350340

theorem a_zero : a 0 = 1 := by
  have g := a_good 0
  have empty := Finset.card_eq_zero.mp g.2.1
  simpa only [empty, Finset.prod_empty] using (Nat.prod_primeFactors_of_squarefree g.1).symm

theorem a_one : a 1 = 2 := by
  have two : Good 1 2 := by
    refine ⟨Nat.squarefree_two, ?_, ?_⟩ <;> simp [Nat.prime_two.primeFactors]
  have upper : a 1 ≤ 2 := Nat.sInf_le (s := {k : ℕ | Good 1 k}) two
  apply Nat.le_antisymm upper
  have g := a_good 1
  have pos := Nat.pos_of_ne_zero g.1.ne_zero
  by_contra! small
  have eq : a 1 = 1 := by omega
  have c := g.2.1
  simp [eq] at c

/-! ## Minimum products subject to prescribed factors -/

open Finset OMA.S_oeis_a350340 Filter
open scoped Topology

/-- The minimum for the source condition with the extra prescribed factors. -/
noncomputable def forced (s : Finset ℕ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | Good n k ∧ s ⊆ k.primeFactors}

theorem forced_spec {s : Finset ℕ} (hs : Compatible s) (large : ∀ p ∈ s, 5 ≤ p)
    {n : ℕ} (size : s.card ≤ n) :
    Good n (forced s n) ∧ s ⊆ (forced s n).primeFactors := by
  obtain ⟨t,ht,ct,_,card⟩ := extend_by hs large (n-s.card)
  have exactCard : t.card=n := by omega
  apply Nat.sInf_mem (s := {k : ℕ | Good n k ∧ s ⊆ k.primeFactors})
  exact ⟨_,exactCard ▸ ct.good,by simpa only [Nat.primeFactors_prod ct.1] using ht⟩

theorem forced_le {s : Finset ℕ} {k n : ℕ} (hk : Good n k) (h : s ⊆ k.primeFactors) :
    forced s n ≤ k :=
  Nat.sInf_le (s := {k : ℕ | Good n k ∧ s ⊆ k.primeFactors}) ⟨hk,h⟩

private theorem small_prime_conflict {p q : ℕ} (hp : p.Prime) (small : p ≤ 3)
    (hq : q.Prime) (ne : p ≠ q) : p ∣ q^2-1 := by
  have nd : ¬p ∣ q := fun d => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d)
  have mod_nonzero : q % p ≠ 0 := fun e => nd (Nat.dvd_of_mod_eq_zero e)
  have a := hp.two_le
  have b := Nat.mod_lt q hp.pos
  apply (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (pow_pos hq.pos 2))).mp
  change 1 % p = q^2 % p
  rw [Nat.pow_mod]
  interval_cases p <;> interval_cases z : q % _ <;> norm_num at *

theorem five_le_of_compatible {s : Finset ℕ} (h : Compatible s) (sz : 2 ≤ s.card)
    {p : ℕ} (hp : p ∈ s) : 5 ≤ p := by
  obtain ⟨q,hq,ne⟩ := Finset.exists_mem_ne sz p
  have four : p ≠ 4 := by
    intro eq
    have := h.1 p hp
    rw [eq] at this
    norm_num at this
  by_contra! small
  exact h.2 p hp q hq (small_prime_conflict (h.1 p hp) (by omega) (h.1 q hq) ne.symm)

/-- An eventual strict cost for forcing each prime is sufficient for escape
of the minimum's least prime factor. -/
theorem leastFactor_tendsto_of_forced_cost
    (cost : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ᶠ n : ℕ in atTop, a n < forced {p} n) :
    Tendsto (fun n => (a n).minFac) atTop atTop := by
  have excluded (p : ℕ) : ∀ᶠ n : ℕ in atTop, p ∉ (a n).primeFactors := by
    by_cases pp : p.Prime
    · by_cases big : 5 ≤ p
      · filter_upwards [cost p pp big] with n hn
        intro divides
        exact (Nat.not_le_of_gt hn) (forced_le (a_good n) (by simpa only [singleton_subset_iff]))
      · filter_upwards [eventually_ge_atTop 2] with n hn
        intro h
        have g := a_good n
        have setGood : Compatible (a n).primeFactors :=
          ⟨fun q hq => (Nat.mem_primeFactors.mp hq).1,g.2.2⟩
        exact big (five_le_of_compatible setGood (by simpa only [g.2.1] using hn) h)
    · exact Eventually.of_forall (fun _ h => pp (Nat.mem_primeFactors.mp h).1)
  apply tendsto_atTop.2
  intro b
  have finite := (Finset.eventually_all (Finset.range b)).2 (fun p _ => excluded p)
  filter_upwards [finite,eventually_ge_atTop 2] with n ex hn
  have g := a_good n
  have ne : a n ≠ 1 := by
    intro e
    have := g.2.1
    simp only [e,Nat.primeFactors_one,Finset.card_empty] at this
    omega
  by_contra! short
  apply ex _ (Finset.mem_range.mpr short)
  exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ne, Nat.minFac_dvd _, g.1.ne_zero⟩

/-! ## Integer lower bounds for finite certificates -/

open Finset

/-- A vertex fixed to zero, a vertex fixed to one, and a free vertex give the
three respective contributions to an integer lower bound. -/
theorem vertex_lower (r : ℤ) (chosen on off : Prop) [Decidable chosen] [Decidable on]
    [Decidable off] (required : on → chosen) (forbidden : off → ¬chosen) :
    (if off then 0 else if on then r else min 0 r) ≤ (if chosen then r else 0) := by
  by_cases no : off
  · simp [no,forbidden no]
  by_cases yes : on
  · simp [no,yes,required yes]
  by_cases used : chosen <;> simp [no,yes,used]

/-- The integer dual bound used in the finite certificates. An outside vertex
costs at least the threshold price. Each clique contains at most one selected
vertex. A nonzero demand price is permitted when the selected set pays it. -/
theorem integer_dual_bound (V T groups demand : Finset ℕ) (clique : ℕ → Finset ℕ)
    (cost lower y : ℕ → ℤ) (t v outside : ℤ) (n z : ℕ)
    (inside : T ⊆ V) (size : n = T.card+z) (price : t ≤ outside)
    (nonneg : ∀ j ∈ groups, 0 ≤ y j)
    (exclusive : ∀ j ∈ groups, (T ∩ clique j).card ≤ 1)
    (paid : v ≤ ∑ i ∈ T, if i ∈ demand then v else 0)
    (at_vertex : ∀ i ∈ V, lower i ≤ if i ∈ T then
      cost i-t+(∑ j ∈ groups, if i ∈ clique j then y j else 0)-
      (if i ∈ demand then v else 0) else 0) :
    (n : ℤ)*t + v - (∑ j ∈ groups, y j) + (∑ i ∈ V, lower i) ≤
      (∑ i ∈ T, cost i) + (z : ℤ)*outside := by
  have charge (j) (hj : j ∈ groups) :
      (∑ i ∈ T, if i ∈ clique j then y j else 0) ≤ y j := by
    rw [←Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]
    have count : ((T ∩ clique j).card : ℤ) ≤ 1 := by exact_mod_cast exclusive j hj
    simpa only [one_mul] using mul_le_mul_of_nonneg_right count (nonneg j hj)
  have totalCharge : (∑ i ∈ T, ∑ j ∈ groups, if i ∈ clique j then y j else 0)
      ≤ ∑ j ∈ groups, y j := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum charge
  have total := Finset.sum_le_sum at_vertex
  rw [←Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr inside] at total
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at total
  have sz : (n:ℤ) = (T.card:ℤ)+z := by exact_mod_cast size
  have outsideCost := mul_le_mul_of_nonneg_left price (Nat.cast_nonneg z : (0:ℤ) ≤ z)
  rw [sz,add_mul]
  linarith

/-! ## The finite sieve for simultaneous primality -/

open Finset

def AdmissibleResidue {R : Type*} [CommRing R] (k : ℕ) (h : ℤ) (x : R) : Prop :=
  IsUnit x ∧ IsUnit ((k : R)*x+(h : R))

noncomputable def sieveCard (m k : ℕ) (h : ℤ) : ℕ :=
  Nat.card {x : ZMod m // AdmissibleResidue k h x}

theorem sieveCard_mul {m n : ℕ} (cop : m.Coprime n) (k : ℕ) (h : ℤ) :
    sieveCard (m*n) k h = sieveCard m k h * sieveCard n k h := by
  let e := ZMod.chineseRemainder cop
  have unit (x : ZMod (m*n)) : IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := by
    rw [←Prod.isUnit_iff]
    exact ⟨fun hx => hx.map e.toMonoidHom, fun hx => by simpa using hx.map e.symm.toMonoidHom⟩
  have agree (x : ZMod (m*n)) : AdmissibleResidue k h x ↔
      AdmissibleResidue k h (e x).1 ∧ AdmissibleResidue k h (e x).2 := by
    unfold AdmissibleResidue
    rw [unit x, unit ((k : ZMod (m*n))*x+h)]
    simp only [map_add,map_mul,map_natCast,map_intCast,Prod.fst_add,Prod.snd_add,
      Prod.fst_mul,Prod.snd_mul,Prod.fst_natCast,Prod.snd_natCast,Prod.fst_intCast,Prod.snd_intCast]
    tauto
  let eqv := (e.toEquiv.subtypeEquiv (fun x => agree x)).trans Equiv.subtypeProdEquivProd
  have counts := Nat.card_congr eqv
  simpa only [sieveCard,Nat.card_prod] using counts

theorem sieveCard_prime {p k : ℕ} (prime : p.Prime) (hk : ¬p ∣ k)
    (h : ℤ) (nonzero : (h : ZMod p) ≠ 0) : sieveCard p k h = p-2 := by
  let : Fact p.Prime := ⟨prime⟩
  let : NeZero p := ⟨prime.ne_zero⟩
  classical
  have kp : (k : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  let bad : ZMod p := -(h : ZMod p)/(k : ZMod p)
  have different : bad ≠ 0 := div_ne_zero (neg_ne_zero.mpr nonzero) kp
  have zero (x : ZMod p) :
      (k : ZMod p)*x+(h : ZMod p) = 0 ↔ x = bad := by
    rw [eq_div_iff kp, mul_comm x (k : ZMod p)]
    constructor <;> intro eq <;> linear_combination eq
  let B : Finset (ZMod p) := {0,bad}
  have card : B.card=2 := by simp [B,Ne.symm different]
  have iff_bad (x : ZMod p) : AdmissibleResidue k h x ↔ x ∉ B := by
    simp [AdmissibleResidue, isUnit_iff_ne_zero, zero, B]
  let eqv := Equiv.subtypeEquivRight iff_bad
  calc
    sieveCard p k h = Nat.card {x : ZMod p // x ∉ B} := Nat.card_congr eqv
    _ = Fintype.card {x : ZMod p // x ∉ B} := Nat.card_eq_fintype_card
    _ = p-2 := by simp [Fintype.card_subtype_compl, ZMod.card,card]

end A350340
