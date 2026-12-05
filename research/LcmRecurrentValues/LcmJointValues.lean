import LcmTailComparison

namespace LcmValues

open Filter

/-- Both specified quotients occur at the same input infinitely often. -/
def joint (K u J v a b : ℕ) : Prop :=
  {n : ℕ | 2 ≤ n ∧ quot K u n = a ∧ quot J v n = b}.Infinite

private theorem joint_swap {K u J v a b : ℕ} (h : joint K u J v a b) : joint J v K u b a :=
  h.mono (fun _ hn => ⟨hn.1,hn.2.2,hn.2.1⟩)

private theorem prime_power_unit {K u p e : ℕ} (hp : p.Prime) (free : ¬p ∣ quot K u (p^e)) :
    quot K u (p^e) = 1 := by
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp (quot_dvd K u (p^e))
  cases k with
  | zero => simpa using hk
  | succ k =>
    exfalso
    apply free
    rw [hk,pow_succ]
    exact dvd_mul_left _ _

private theorem eventually_exclude_other {K u p r : ℕ} (hu : 0 < u) (hp : p.Prime)
    (hr : r.Prime) (diff : r ≠ p) : ∀ᶠ n : ℕ in atTop, r ∣ n → ¬p ∣ quot K u n := by
  by_cases onK : p ∣ K
  · filter_upwards [eventually_ge_atTop 2] with n hn
    intro rn hit
    obtain ⟨j,hj⟩ := (forced_iff hu hp onK hn).mp hit
    rw [hj] at rn
    exact diff ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow rn))
  · filter_upwards [eventually_free hu hp onK] with n hn using fun _ => hn

/-- On integers with exactly two prescribed prime factors in their support, the quotient is
eventually one, with arbitrary exponents in the input. -/
theorem smooth_unit (K : ℕ) {u p r : ℕ} (hu : 0 < u) (hp : p.Prime) (hr : r.Prime) (diff : p ≠ r) :
    ∀ᶠ n : ℕ in atTop, p ∣ n → r ∣ n →
      (∀ s : ℕ, s.Prime → s ∣ n → s = p ∨ s = r) → quot K u n = 1 := by
  filter_upwards [eventually_exclude_other (K:=K) hu hp hr diff.symm,
    eventually_exclude_other (K:=K) hu hr hp diff] with n excludeP excludeR
  intro pn rn support
  by_contra bad
  let s := (quot K u n).minFac
  have ps : s.Prime := Nat.minFac_prime bad
  have ds : s ∣ quot K u n := Nat.minFac_dvd _
  rcases support s ps (ds.trans (quot_dvd K u n)) with he|he
  · exact excludeP rn (he ▸ ds)
  · exact excludeR pn (he ▸ ds)

theorem joint_units {K u J v : ℕ} (hu : 0 < u) (hv : 0 < v) : joint K u J v 1 1 := by
  obtain ⟨C,hC⟩ := eventually_atTop.mp (smooth_unit K hu Nat.prime_two Nat.prime_three (by decide))
  obtain ⟨D,hD⟩ := eventually_atTop.mp (smooth_unit J hv Nat.prime_two Nat.prime_three (by decide))
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  let e := B+C+D+1
  let n := 6^e
  have le : e < n := Nat.lt_pow_self (by decide : 1 < 6)
  have d6 : 6 ∣ n := dvd_pow_self _ (by dsimp [e]; omega)
  have d2 := (by decide : 2 ∣ 6).trans d6
  have d3 := (by decide : 3 ∣ 6).trans d6
  have support (s : ℕ) (ps : s.Prime) (ds : s ∣ n) : s=2 ∨ s=3 := by
    have d : s ∣ 2*3 := ps.dvd_of_dvd_pow ds
    exact (ps.dvd_mul.mp d).imp ((Nat.prime_dvd_prime_iff_eq ps Nat.prime_two).mp)
      ((Nat.prime_dvd_prime_iff_eq ps Nat.prime_three).mp)
  have hi : B+C+D+1 < n := le
  exact ⟨n,⟨by omega,hC _ (by omega) d2 d3 support,hD _ (by omega) d2 d3 support⟩,by omega⟩

theorem joint_prime_unit {K u J v p : ℕ} (hu : 0 < u) (hv : 0 < v) (hp : p.Prime) :
    joint K u J v p 1 ↔ ¬primeCondition K u J v p := by
  rw [←prime_tail hu hv hp,not_tail_iff]
  constructor
  · intro h
    apply h.mono
    intro n hn
    exact ⟨hn.1,hn.2.1 ▸ dvd_rfl,by rw [hn.2.2]; exact hp.not_dvd_one⟩
  · intro h
    have left : {n : ℕ | 2 ≤ n ∧ p ∣ quot K u n}.Infinite := h.mono (fun _ hn => ⟨hn.1,hn.2.1⟩)
    have onK := (((recurrent_divisors K hu p).mp left).resolve_left hp.ne_one).2
    apply h.mono
    intro n hn
    obtain ⟨j,eq⟩ := (forced_iff hu hp onK hn.1).mp hn.2.1
    have free := hn.2.2
    rw [eq] at free
    exact ⟨hn.1,eq ▸ forced_input hu hp onK j,eq ▸ prime_power_unit hp free⟩

theorem joint_same_prime {K u J v p : ℕ} (hu : 0 < u) (hv : 0 < v) (hp : p.Prime) :
    joint K u J v p p ↔ p ∣ K ∧ p ∣ J ∧
      u.factorization p ≡ v.factorization p [MOD Nat.gcd ((K+p).factorization p) ((J+p).factorization p)] := by
  constructor
  · intro freq
    have l : {n : ℕ | 2 ≤ n ∧ quot K u n=p}.Infinite := freq.mono (fun _ hn => ⟨hn.1,hn.2.1⟩)
    have r : {n : ℕ | 2 ≤ n ∧ quot J v n=p}.Infinite := freq.mono (fun _ hn => ⟨hn.1,hn.2.2⟩)
    have onK := (((recurrent_values K hu p).mp l).resolve_left hp.ne_one).2
    have onJ := (((recurrent_values J hv p).mp r).resolve_left hp.ne_one).2
    obtain ⟨n,hn,_⟩ := Set.infinite_iff_exists_gt.mp freq 1
    obtain ⟨j,eq⟩ := (forced_iff hu hp onK hn.1).mp (hn.2.1 ▸ dvd_rfl)
    let e := preExponent K u p j+1
    have nd : p ∣ quot J v (p^e) := by rw [←eq,hn.2.2]
    have hit := (on_power_iff hv hp onJ (by dsimp [e]; omega)).mp nd
    have left := ((exponentClass_iff _ _ e).mp (show exponentClass (u.factorization p)
      ((K+p).factorization p) e from ⟨j,rfl⟩)).2.of_dvd (Nat.gcd_dvd_left _ ((J+p).factorization p))
    have right := ((exponentClass_iff _ _ e).mp hit).2.of_dvd (Nat.gcd_dvd_right ((K+p).factorization p) _)
    exact ⟨onK,onJ,Nat.ModEq.add_right_cancel' 1 (left.symm.trans right)⟩
  · rintro ⟨onK,onJ,comp⟩
    have h1 : 0 < (K+p).factorization p := (hp.dvd_iff_one_le_factorization
        (by have := hp.pos; omega)).mp (dvd_add onK dvd_rfl)
    have h2 : 0 < (J+p).factorization p := (hp.dvd_iff_one_le_factorization
        (by have := hp.pos; omega)).mp (dvd_add onJ dvd_rfl)
    apply Set.infinite_iff_exists_gt.mpr
    intro B
    obtain ⟨e,he,⟨i,ei⟩,⟨j,ej⟩⟩ := (exponent_compatible h1 h2).mpr comp (B+1)
    have big : e < p^e := Nat.lt_pow_self hp.one_lt
    exact ⟨p^e,⟨by omega,ei ▸ forced_input hu hp onK i,ej ▸ forced_input hv hp onJ j⟩,by omega⟩

private theorem equal_nonunits {K u J v a b : ℕ} (hu : 0 < u) (hv : 0 < v)
    (freq : joint K u J v a b) (ha : a ≠ 1) (hb : b ≠ 1) : a = b ∧ a.Prime := by
  have l : {n : ℕ | 2 ≤ n ∧ quot K u n=a}.Infinite := freq.mono (fun _ hn => ⟨hn.1,hn.2.1⟩)
  have r : {n : ℕ | 2 ≤ n ∧ quot J v n=b}.Infinite := freq.mono (fun _ hn => ⟨hn.1,hn.2.2⟩)
  obtain ⟨pa,onK⟩ := ((recurrent_values K hu a).mp l).resolve_left ha
  obtain ⟨pb,onJ⟩ := ((recurrent_values J hv b).mp r).resolve_left hb
  obtain ⟨n,hn,_⟩ := Set.infinite_iff_exists_gt.mp freq 1
  obtain ⟨i,eq⟩ := (forced_iff hu pa onK hn.1).mp (hn.2.1 ▸ dvd_rfl)
  obtain ⟨j,eq'⟩ := (forced_iff hv pb onJ hn.1).mp (hn.2.2 ▸ dvd_rfl)
  have an : a ∣ n := by rw [eq]; exact dvd_pow_self _ (by omega)
  rw [eq'] at an
  exact ⟨(Nat.prime_dvd_prime_iff_eq pa pb).mp (pa.dvd_of_dvd_pow an),pa⟩

/-- Complete classification at a shared input for two independent seeds and coefficients. -/
theorem recurrent_pairs {K u J v : ℕ} (hu : 0 < u) (hv : 0 < v) (a b : ℕ) :
    joint K u J v a b ↔ (a=1 ∧ b=1) ∨
      (a.Prime ∧ b=1 ∧ ¬primeCondition K u J v a) ∨
      (a=1 ∧ b.Prime ∧ ¬primeCondition J v K u b) ∨
      (a=b ∧ a.Prime ∧ a ∣ K ∧ a ∣ J ∧ u.factorization a ≡ v.factorization a
        [MOD Nat.gcd ((K+a).factorization a) ((J+a).factorization a)]) := by
  constructor
  · intro freq
    by_cases ha : a = 1
    · subst a
      by_cases hb : b = 1
      · exact Or.inl ⟨rfl,hb⟩
      have r : {n : ℕ | 2 ≤ n ∧ quot J v n=b}.Infinite := freq.mono (fun _ hn => ⟨hn.1,hn.2.2⟩)
      have pp := (((recurrent_values J hv b).mp r).resolve_left hb).1
      exact Or.inr (Or.inr (Or.inl ⟨rfl,pp,(joint_prime_unit hv hu pp).mp (joint_swap freq)⟩))
    by_cases hb : b = 1
    · subst b
      have l : {n : ℕ | 2 ≤ n ∧ quot K u n=a}.Infinite := freq.mono (fun _ hn => ⟨hn.1,hn.2.1⟩)
      have pp := (((recurrent_values K hu a).mp l).resolve_left ha).1
      exact Or.inr (Or.inl ⟨pp,rfl,(joint_prime_unit hu hv pp).mp freq⟩)
    obtain ⟨eq,pp⟩ := equal_nonunits hu hv freq ha hb
    subst b
    exact Or.inr (Or.inr (Or.inr ⟨rfl,pp,(joint_same_prime hu hv pp).mp freq⟩))
  · rintro (⟨rfl,rfl⟩ | ⟨pa,rfl,cond⟩ | ⟨rfl,pb,cond⟩ | ⟨rfl,pa,cond⟩)
    · exact joint_units hu hv
    · exact (joint_prime_unit hu hv pa).mpr cond
    · exact joint_swap ((joint_prime_unit hv hu pb).mpr cond)
    · exact (joint_same_prime hu hv pa).mpr cond

end LcmValues
