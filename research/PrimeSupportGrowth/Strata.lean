import PrimeRanks

/-! Finite binomial bounds for the actual counting function resolved by support size. -/
namespace PrimeSupportGrowth
open OMA.S_oeis_a396949

noncomputable def stratum (t m : ℕ) : Finset ℕ :=
  (members t).filter fun n => n.primeFactors.card = m

def candidates (t m : ℕ) : Finset (Finset ℕ) :=
  (affordable (Nat.primesBelow (t + 2)) t).filter fun s => s.card = m

theorem mem_candidates {s : Finset ℕ} {t m : ℕ} : s ∈ candidates t m ↔
    s ⊆ Nat.primesBelow (t + 2) ∧ cost s ≤ t ∧ s.card = m := by
  simp only [candidates, affordable, Finset.mem_filter, Finset.mem_powerset, and_assoc]

theorem support_mem_candidates {s : Finset ℕ} {t : ℕ} (hs : s ∈ supports t) :
    s ∈ candidates t s.card := by
  have hcost := support_cost_le hs
  refine mem_candidates.mpr ⟨?_, hcost, rfl⟩
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hs
  intro p hp
  have h : p - 1 ≤ cost n.primeFactors :=
    Finset.single_le_sum (f := fun q : ℕ => q - 1) (fun _ _ => Nat.zero_le _) hp
  exact Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_of_mem_primeFactors hp⟩

theorem stratum_eq_sum_fibers (t m : ℕ) :
    (stratum t m).card = ∑ s ∈ candidates t m, (fiber t s).card := by
  classical
  have hmap : (↑(stratum t m) : Set ℕ).MapsTo Nat.primeFactors (candidates t m) := by
    intro n hn
    obtain ⟨hn, hm⟩ := Finset.mem_filter.mp hn
    rw [← hm]
    exact support_mem_candidates (Finset.mem_image_of_mem _ hn)
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  ext n
  have hm := (mem_candidates.mp hs).2.2
  simp only [stratum, members, fiber, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨h, hn⟩, _⟩, e⟩
    exact ⟨h, hn, e⟩
  · rintro ⟨h, hn, e⟩
    exact ⟨⟨⟨h, hn⟩, e ▸ hm⟩, e⟩

theorem stratum_le_count (t m : ℕ) : (stratum t m).card ≤ count (2 ^ t) := by
  classical
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn, _⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn, hm⟩ := Finset.mem_filter.mp hn
  obtain ⟨hpos, ht⟩ := Finset.mem_Icc.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos, hm⟩

theorem uniform_upper_fiber (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {r d : ℕ}
    (hr : 2 ^ (d + 1) ≤ r) (hrm : r ≤ s.card) (hd : 0 < d) (t : ℕ) :
    (fiber t s).card ≤ (t + 1) ^ r * ((t - initialCost s.card) / d).choose (s.card - r) := by
  classical
  have small : (s ∩ Finset.range r).card ≤ r := by
    simpa using (Finset.card_le_card (Finset.inter_subset_right : s ∩ Finset.range r ⊆ _))
  have many : s.card - r ≤ (s \ Finset.range r).card := by
    rw [Finset.card_sdiff, Finset.inter_comm]
    exact Nat.sub_le_sub_left small _
  obtain ⟨v, hv, hvcard⟩ := Finset.exists_subset_card_eq many
  have hv' : v ⊆ s := fun _ hp => (Finset.mem_sdiff.mp (hv hp)).1
  have weight : ∀ p ∈ v, 2 ^ (d + 1) ≤ p := fun p hp =>
    hr.trans (le_of_not_gt fun h => (Finset.mem_sdiff.mp (hv hp)).2 (Finset.mem_range.mpr h))
  have hsmall : (s \ v).card = r := by rw [Finset.card_sdiff_of_subset hv', hvcard]; omega
  have bound := upper_fiber (t := t) hv' hd weight
  rw [hsmall, hvcard] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _
    (Nat.div_le_div_right (Nat.sub_le_sub_left (initialCost_min s hs) t))))

theorem stratum_upper {r d m : ℕ} (hr : 2 ^ (d + 1) ≤ r) (hrm : r ≤ m) (hd : 0 < d) (t : ℕ) :
    (stratum t m).card ≤ (candidates t m).card *
      ((t + 1) ^ r * ((t - initialCost m) / d).choose (m - r)) := by
  rw [stratum_eq_sum_fibers]
  calc
    _ ≤ ∑ _s ∈ candidates t m, ((t + 1) ^ r * ((t - initialCost m) / d).choose (m - r)) := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hp, _, hm⟩ := mem_candidates.mp hs
      subst m
      exact uniform_upper_fiber s (fun _ h => Nat.prime_of_mem_primesBelow (hp h)) hr hrm hd t
    _ = _ := by simp

theorem stratum_lower {m h d t : ℕ} (hm : 0 < m) (hh : h < initialCost m)
    (hw : Nat.nth Nat.Prime (m - 1) ≤ 2 ^ (d + 1)) (ht : initialCost m + d * h ≤ t) :
    h.choose (m - 1) ≤ (stratum t m).card := by
  classical
  let k := firstPrimes m
  let v := k.erase 2
  have h2 : 2 ∈ k := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, Nat.nth_prime_zero_eq_two⟩
  have hi : insert 2 v = k := Finset.insert_erase h2
  have hcard : v.card = m - 1 := (Finset.card_erase_of_mem h2).trans (by rw [card_firstPrimes])
  have hpr (p : ℕ) (hp : p ∈ v) : p.Prime := (mem_firstPrimes.mp (Finset.mem_of_mem_erase hp)).1
  have hmax (p : ℕ) (hp : p ∈ v) : p ≤ 2 ^ (d + 1) := by
    obtain ⟨i, his, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hp)
    have him := Finset.mem_range.mp his
    exact ((Nat.nth_monotone Nat.infinite_setOfPred_prime) (show i ≤ m - 1 by omega)).trans hw
  have bound := lower_fiber (s := v) hpr (Finset.notMem_erase _ _) (h := h) (t := t)
    (by rw [hi]; exact hh) hmax (by rw [hi]; exact ht)
  rw [hi, hcard] at bound
  apply bound.trans
  apply Finset.card_le_card
  intro n hn
  obtain ⟨⟨hn, ht⟩, hmem, he⟩ := mem_fiber.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, ht⟩, hmem⟩,
    by rw [he]; exact card_firstPrimes m⟩

/-- A support is determined by the primes removed from and added to an initial set. -/
theorem split_family_bound (family : Finset (Finset ℕ)) (k pool : Finset ℕ) (h extra : ℕ)
    (hdel : ∀ s ∈ family, (k \ s).card ≤ h)
    (hadd : ∀ s ∈ family, s \ k ⊆ pool ∧ cost (s \ k) ≤ extra) :
    family.card ≤ (k.powerset.filter fun z => z.card ≤ h).card * (affordable pool extra).card := by
  classical
  let missing := k.powerset.filter fun z => z.card ≤ h
  let encode (s : family) : ↥missing × ↥(affordable pool extra) :=
    (⟨k \ s.val, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, hdel _ s.property⟩⟩,
      ⟨s.val \ k, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hadd _ s.property).1,
        (hadd _ s.property).2⟩⟩)
  have inj : Function.Injective encode := by
    intro a b hab
    have left : k \ a.val = k \ b.val := congrArg (fun z => (z : ↥missing × ↥(affordable pool extra)).1.val) hab
    have right : a.val \ k = b.val \ k := congrArg (fun z => (z : ↥missing × ↥(affordable pool extra)).2.val) hab
    apply Subtype.ext
    ext p
    have hl := Finset.ext_iff.mp left p
    have hr := Finset.ext_iff.mp right p
    simp only [Finset.mem_sdiff] at hl hr
    tauto
  simpa [missing] using Fintype.card_le_of_injective encode inj

end PrimeSupportGrowth
