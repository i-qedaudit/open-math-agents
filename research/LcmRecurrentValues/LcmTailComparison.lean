import LcmExponentClasses
import LcmRecurrenceValues

namespace LcmValues

open Filter

/-- The arithmetic condition for every sufficiently late p-hit of the first trajectory
to also be a p-hit of the second. -/
def primeCondition (K u J v p : ℕ) : Prop :=
  p ∣ K → p ∣ J ∧ (J+p).factorization p ∣ (K+p).factorization p ∧
    u.factorization p ≡ v.factorization p [MOD (J+p).factorization p]

theorem prime_tail {K u J v p : ℕ} (hu : 0 < u) (hv : 0 < v) (hp : p.Prime) :
    tailImpl (fun n => p ∣ quot K u n) (fun n => p ∣ quot J v n) ↔ primeCondition K u J v p := by
  constructor
  · intro inc onK
    obtain ⟨B,hB⟩ := eventually_atTop.mp inc
    have onJ : p ∣ J := by
      by_contra off
      obtain ⟨C,hC⟩ := eventually_atTop.mp (eventually_free hv hp off)
      obtain ⟨n,hn,big⟩ := Set.infinite_iff_exists_gt.mp (prime_repeats hu hp onK) (B+C)
      exact hC n (by omega) (hB n (by omega) (hn.2 ▸ dvd_rfl))
    have ep : tailImpl (exponentClass (u.factorization p) ((K+p).factorization p))
        (exponentClass (v.factorization p) ((J+p).factorization p)) := by
      apply eventually_atTop.mpr
      refine ⟨B+1,?_⟩
      intro e he src
      have large : e < p^e := Nat.lt_pow_self hp.one_lt
      exact (on_power_iff hv hp onJ (by omega : 0 < e)).mp (hB _ (by omega)
        ((on_power_iff hu hp onK (by omega : 0 < e)).mpr src))
    have hh : 0 < (K+p).factorization p := (hp.dvd_iff_one_le_factorization
      (by have := hp.pos; omega)).mp (dvd_add onK dvd_rfl)
    exact ⟨onJ,(exponent_tail hh).mp ep⟩
  · intro arith
    by_cases onK : p ∣ K
    · obtain ⟨onJ,step,res⟩ := arith onK
      have hh : 0 < (K+p).factorization p := (hp.dvd_iff_one_le_factorization
        (by have := hp.pos; omega)).mp (dvd_add onK dvd_rfl)
      obtain ⟨B,hB⟩ := eventually_atTop.mp ((exponent_tail hh).mpr ⟨step,res⟩)
      apply eventually_atTop.mpr
      refine ⟨p^B+2,?_⟩
      intro n hn hit
      obtain ⟨j,eq⟩ := (forced_iff hu hp onK (by omega : 2 ≤ n)).mp hit
      let e := preExponent K u p j+1
      have nPow : n = p^e := eq
      have le : B ≤ e := by
        by_contra! bad
        have := pow_le_pow_right₀ hp.one_le bad.le
        omega
      rw [nPow]
      apply (on_power_iff hv hp onJ (by dsimp [e]; omega)).mpr
      exact hB e le ⟨j,rfl⟩
    · filter_upwards [eventually_free hu hp onK] with n hn using fun yes => (hn yes).elim

/-- Eventual inclusion of every fixed divisibility test is determined prime by prime. -/
theorem divisor_tail {K u J v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (∀ d : ℕ, tailImpl (fun n => d ∣ quot K u n) (fun n => d ∣ quot J v n)) ↔
      ∀ p : ℕ, p.Prime → primeCondition K u J v p := by
  constructor
  · intro all p hp
    exact (prime_tail hu hv hp).mp (all p)
  · intro ok d
    by_cases pp : d.Prime
    · exact (prime_tail hu hv pp).mpr (ok d pp)
    by_cases one : d = 1
    · subst d
      exact Eventually.of_forall fun _ _ => one_dvd _
    by_contra h
    have freq := (not_tail_iff _ _).mp h
    have src : {n : ℕ | 2 ≤ n ∧ d ∣ quot K u n}.Infinite :=
      freq.mono (fun _ hn => ⟨hn.1,hn.2.1⟩)
    exact ((recurrent_divisors K hu d).mp src).elim one (fun h => pp h.1)

/-- Two trajectories eventually agree on divisibility by each fixed integer precisely under
the specified equality of prime supports, exponent periods and initial residues. -/
theorem same_divisibility {K u J v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (∀ d : ℕ, ∀ᶠ n : ℕ in atTop, (d ∣ quot K u n ↔ d ∣ quot J v n)) ↔
      ∀ p : ℕ, p.Prime → (p ∣ K ↔ p ∣ J) ∧
        (p ∣ K → (K+p).factorization p = (J+p).factorization p ∧
          u.factorization p ≡ v.factorization p [MOD (K+p).factorization p]) := by
  constructor
  · intro all p hp
    have l := (prime_tail hu hv hp).mp ((all p).mono (fun _ eq => eq.mp))
    have r := (prime_tail hv hu hp).mp ((all p).mono (fun _ eq => eq.mpr))
    refine ⟨⟨fun h => (l h).1, fun h => (r h).1⟩,?_⟩
    intro onK
    obtain ⟨onJ,dJ,res⟩ := l onK
    have h := Nat.dvd_antisymm (r onJ).2.1 dJ
    exact ⟨h,h ▸ res⟩
  · intro eq
    have left : ∀ p : ℕ, p.Prime → primeCondition K u J v p := by
      intro p hp onK
      obtain ⟨both,conds⟩ := eq p hp
      obtain ⟨same,res⟩ := conds onK
      exact ⟨both.mp onK,same ▸ dvd_rfl,same ▸ res⟩
    have right : ∀ p : ℕ, p.Prime → primeCondition J v K u p := by
      intro p hp onJ
      obtain ⟨both,conds⟩ := eq p hp
      have onK := both.mpr onJ
      obtain ⟨same,res⟩ := conds onK
      exact ⟨onK,same ▸ dvd_rfl,res.symm⟩
    intro d
    filter_upwards [(divisor_tail hu hv).mpr left d,(divisor_tail hv hu).mpr right d] with n toJ toK
    exact ⟨toJ,toK⟩

end LcmValues
