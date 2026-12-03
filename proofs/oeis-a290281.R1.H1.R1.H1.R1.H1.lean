import OMAReductions.R_oeis_a290281_R1_H1_R1_H1_R1
import Mathlib

/-!
Ratios bound the first four primes. Korselt then restricts the largest prime minus
one to a divisor of the prefix minus one. The kernel checks that finite divisor list.
The ordered factor extraction follows the four-prime argument in PR #136310.
-/
namespace FiveCarmichael
open Finset

private lemma scaled {a x : ℕ} (h : a ≤ x) : (a-1)*x ≤ a*(x-1) := by
  rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one,Nat.mul_comm a x]
  omega

private lemma base_bound {a b c s t A B C S T : ℕ} (ha : A ≤ a) (hb : B ≤ b)
    (hc : C ≤ c) (hs : S ≤ s) (ht : T ≤ t) (hp : 0 < A*B*C*S*T)
    (h : A*B*C*S*T ≤ 2*((A-1)*(B-1)*(C-1)*(S-1)*(T-1))) :
    a*b*c*s*t ≤ 2*((a-1)*(b-1)*(c-1)*(s-1)*(t-1)) := by
  have sc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (scaled ha) (scaled hb)) (scaled hc)) (scaled hs)) (scaled ht)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (2*((A-1)*(B-1)*(C-1)*(S-1)*(T-1)))*(a*b*c*s*t) := Nat.mul_le_mul_right _ h
    _ ≤ _ := by linear_combination 2*sc

private theorem allowed_third {c : ℕ} (hc : c.Prime) (hbig : 5 < c) (hsmall : c < 47)
    (h3 : ¬3 ∣ c-1) (h5 : ¬5 ∣ c-1) : c=17 ∨ c=23 ∨ c=29 := by
  have H : ∀ x : Fin 47, x.val.Prime → 5 < x.val → ¬3 ∣ x.val-1 → ¬5 ∣ x.val-1 →
      x.val=17 ∨ x.val=23 ∨ x.val=29 := by decide
  exact H ⟨c,hsmall⟩ hc hbig h3 h5

private theorem shape {a b c s t : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (ps : s.Prime) (pt : t.Prime)
    (ab : a < b) (bc : b < c) (cs : c < s) (st : s < t)
    (nab : ¬a ∣ b-1) (nac : ¬a ∣ c-1) (nbc : ¬b ∣ c-1)
    (big : 2*((a-1)*(b-1)*(c-1)*(s-1)*(t-1)) < a*b*c*s*t) :
    a=3 ∧ b=5 ∧ (c=17 ∨ c=23 ∨ c=29) ∧ s<512 := by
  have a2 := pa.two_le
  have ane : a≠2 := by rintro rfl; exact nab (pb.even_sub_one (by omega)).two_dvd
  have oddgap {x y : ℕ} (hx : Odd x) (hy : Odd y) (lt : x<y) : x+2≤y := by
    obtain ⟨i,hi⟩ := hx; obtain ⟨j,hj⟩ := hy; omega
  have oa := pa.odd_of_ne_two ane
  have ob := pb.odd_of_ne_two (by omega)
  have oc := pc.odd_of_ne_two (by omega)
  have os := ps.odd_of_ne_two (by omega)
  have ot := pt.odd_of_ne_two (by omega)
  have gap1 := oddgap oa ob ab
  have gap2 := oddgap ob oc bc
  have gap3 := oddgap oc os cs
  have gap4 := oddgap os ot st
  have aa : a=3 := by
    by_contra H
    have a4 : a ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ pa)
    exact big.not_ge (base_bound (A:=5) (B:=7) (C:=9) (S:=11) (T:=13)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide))
  subst a
  have bb : b=5 := by
    by_contra H
    have low1 : ∀ y : Fin 11, y.val.Prime → 3 < y.val → y.val ≠ 5 → 3 ∣ y.val-1 := by decide
    have B : 11 ≤ b := by by_contra! lt; exact nab (low1 ⟨b,lt⟩ pb ab H)
    have low2 : ∀ y : Fin 17, y.val.Prime → 11 < y.val → 3 ∣ y.val-1 := by decide
    have C : 17 ≤ c := by by_contra! lt; exact nac (low2 ⟨c,lt⟩ pc (show 11 < c by omega))
    exact big.not_ge (base_bound (A:=3) (B:=11) (C:=17) (S:=18) (T:=19)
      le_rfl B C (by omega) (by omega) (by decide) (by decide))
  subst b
  have rc : c < 47 := by
    by_contra! z
    exact big.not_ge (base_bound (A:=3) (B:=5) (C:=47) (S:=47) (T:=47)
      le_rfl le_rfl z (by omega) (by omega) (by decide) (by decide))
  have C := allowed_third pc bc rc nac nbc
  refine ⟨rfl,rfl,C,?_⟩
  by_contra! z
  exact big.not_ge (base_bound (A:=3) (B:=5) (C:=17) (S:=512) (T:=512)
    le_rfl le_rfl (by omega) z (by omega) (by decide) (by decide))

private def finiteCheck (r s e : ℕ) : Prop := s < e+1 → 4 ∣ 15*r*s*(e+1)-1 →
    r-1 ∣ 15*r*s*(e+1)-1 → s-1 ∣ 15*r*s*(e+1)-1 → 3 ∣ e+1

private instance (r s e : ℕ) : Decidable (finiteCheck r s e) := by unfold finiteCheck; infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem finite_test (r : ℕ) (rr : r=17 ∨ r=23 ∨ r=29) (s : Fin 512)
    (rs : r < s.val) (sp : s.val.Prime) (h3 : ¬3 ∣ s.val-1) (h5 : ¬5 ∣ s.val-1) (hr : ¬r ∣ s.val-1)
    {e : ℕ} (ep : 0 < e) (ed : e ∣ 15*r*s.val-1) : finiteCheck r s.val e := by
  let valid (r s : ℕ) := decide (r<s ∧ s.Prime ∧ ¬3 ∣ s-1 ∧ ¬5 ∣ s-1 ∧ ¬r ∣ s-1)
  have table : (List.range 512).all (fun s => !valid r s ||
      (15*r*s-1).primeFactorsList.sublists.all (fun L => decide (finiteCheck r s L.prod))) = true := by
    rcases rr with rfl|rfl|rfl <;> decide +kernel
  have hvalid : valid r s.val = true := decide_eq_true ⟨rs,sp,h3,h5,hr⟩
  have line := List.all_eq_true.mp table s.val (List.mem_range.mpr s.isLt)
  simp only [hvalid,Bool.not_true,Bool.false_or] at line
  have pos : 15*r*s.val-1 ≠ 0 := by rcases rr with rfl|rfl|rfl <;> omega
  have mem := List.mem_sublists.mpr (Nat.primeFactorsList_sublist_of_dvd ed pos)
  have out := of_decide_eq_true (List.all_eq_true.mp line _ mem)
  rwa [Nat.prod_primeFactorsList ep.ne'] at out

private theorem complete {c s t : ℕ} (C : c=17 ∨ c=23 ∨ c=29) (cs : c<s) (st : s<t)
    (sb : s<512) (ps : s.Prime) (pt : t.Prime) (ns3 : ¬3 ∣ s-1) (ns5 : ¬5 ∣ s-1)
    (nsc : ¬c ∣ s-1) (td : t-1 ∣ 15*c*s-1) (d4 : 4 ∣ 15*c*s*t-1)
    (dc : c-1 ∣ 15*c*s*t-1) (ds : s-1 ∣ 15*c*s*t-1) : False := by
  have test := finite_test c C ⟨s,sb⟩ cs ps ns3 ns5 nsc (Nat.sub_pos_of_lt pt.one_lt) td
  unfold finiteCheck at test
  rw [Nat.sub_add_cancel pt.one_lt.le] at test
  rcases (Nat.dvd_prime pt).mp (test st d4 dc ds) with one|eq <;> omega

private theorem no_pred {x q : ℕ} (hx : 0 < x) (hq : q.Prime) (qd : q ∣ x) : ¬q ∣ x-1 := by
  intro h
  have div := Nat.dvd_sub qd h
  rw [show x-(x-1)=1 by omega] at div
  exact hq.not_dvd_one div

/-- Every five-prime squarefree Korselt number is less than twice its totient, in cofactor form. -/
theorem five_bound {m t : ℕ} (sf : Squarefree m) (mc : m.primeFactors.card=4) (pt : t.Prime)
    (last : ∀ q ∈ m.primeFactors, q<t) (td : t-1 ∣ m-1)
    (korselt : m.primeFactors.lcm (fun q => q-1) ∣ m*t-1) : m*t ≤ 2*m.totient*(t-1) := by
  have mn := sf.ne_zero
  have nodup := sf.nodup_primeFactorsList
  have len : m.primeFactorsList.length=4 := by
    rwa [←List.toFinset_card_of_nodup nodup,Nat.toFinset_factors]
  obtain ⟨a,b,c,s,ls⟩ := List.length_eq_four.mp len
  have inside {x : ℕ} (hx : x ∈ [a,b,c,s]) : x ∈ m.primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (ls.symm ▸ hx)
  have prime {x : ℕ} (hx : x ∈ [a,b,c,s]) := Nat.prime_of_mem_primeFactors (inside hx)
  have dv {x : ℕ} (hx : x ∈ [a,b,c,s]) : x-1 ∣ m*t-1 :=
    Finset.lcm_dvd_iff.mp korselt x (inside hx)
  have nd {x y : ℕ} (hx : x ∈ [a,b,c,s]) (hy : y ∈ [a,b,c,s]) : ¬ x ∣ y-1 := by
    intro z
    exact no_pred (Nat.mul_pos mn.bot_lt pt.pos) (prime hx)
      ((Nat.dvd_of_mem_primeFactors (inside hx)).trans (dvd_mul_right m t)) (z.trans (dv hy))
  have sorted : m.primeFactorsList.Pairwise (·<·) :=
    (List.pairwise_and_iff.mpr ⟨(Nat.primeFactorsList_sorted m).pairwise,List.nodup_iff_pairwise_ne.mp nodup⟩).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  rw [ls] at sorted
  obtain ⟨A,tail⟩ := List.pairwise_cons.mp sorted
  obtain ⟨B,tail⟩ := List.pairwise_cons.mp tail
  obtain ⟨C,_⟩ := List.pairwise_cons.mp tail
  have orders : a<b ∧ b<c ∧ c<s := ⟨A b (by simp),B c (by simp),C s (by simp)⟩
  have prod : m=a*b*c*s := by simpa [ls,mul_assoc] using (Nat.prod_primeFactorsList mn).symm
  have phi : m.totient=(a-1)*(b-1)*(c-1)*(s-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree sf,
      Nat.div_self mn.bot_lt,one_mul,←Nat.toFinset_factors,List.prod_toFinset _ nodup,ls]
    simp [mul_assoc]
  have st := last s (inside (by simp))
  by_contra! bad
  have size : 2*((a-1)*(b-1)*(c-1)*(s-1)*(t-1)) < a*b*c*s*t := by
    rw [←phi,←prod]; simpa only [mul_assoc] using bad
  obtain ⟨rfl,rfl,C,S⟩ := shape (prime (by simp)) (prime (by simp)) (prime (by simp)) (prime (by simp)) pt
    orders.1 orders.2.1 orders.2.2 st (nd (by simp) (by simp)) (nd (by simp) (by simp))
    (nd (by simp) (by simp)) size
  change m=15*c*s at prod
  apply complete C orders.2.2 st S (prime (by simp)) pt (nd (by simp) (by simp)) (nd (by simp) (by simp)) (nd (by simp) (by simp))
  · simpa only [←prod] using td
  · simpa only [←prod] using (dv (x:=5) (by simp))
  · simpa only [←prod] using (dv (x:=c) (by simp))
  · simpa only [←prod] using (dv (x:=s) (by simp))
end FiveCarmichael

theorem OMA.solution : OMA.R_oeis_a290281_R1_H1_R1_H1_R1.H1 := by
  intro m p sf count hp last divides korselt
  exact FiveCarmichael.five_bound sf count hp last divides korselt
