import SupportFamilies

/-! The exact cost penalty for omitting primes from the initial segment. -/
namespace PrimeSupportGrowth

noncomputable def firstPrimes (m : ℕ) : Finset ℕ :=
  (Finset.range m).image (Nat.nth Nat.Prime)

noncomputable def initialCost (m : ℕ) : ℕ := cost (firstPrimes m)

theorem card_firstPrimes (m : ℕ) : (firstPrimes m).card = m := by
  rw [firstPrimes, Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime)]
  simp

theorem mem_firstPrimes {q m : ℕ} :
    q ∈ firstPrimes m ↔ q.Prime ∧ q < Nat.nth Nat.Prime m := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact ⟨Nat.prime_nth_prime i, Nat.nth_strictMono Nat.infinite_setOfPred_prime (Finset.mem_range.mp hi)⟩
  · rintro ⟨hq, h⟩
    have eq := Nat.nth_count hq
    exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr
      ((Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (by rwa [eq])), eq⟩

theorem initialCost_min (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    initialCost s.card ≤ cost s := by
  let k := firstPrimes s.card
  let boundary := Nat.nth Nat.Prime s.card
  have hcard : k.card = s.card := card_firstPrimes _
  have heq : (k \ s).card = (s \ k).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, hcard, Finset.inter_comm]
  have lost : cost (k \ s) ≤ (k \ s).card * (boundary - 1) := by
    calc
      _ ≤ ∑ _p ∈ k \ s, (boundary - 1) := Finset.sum_le_sum fun _ hp =>
        Nat.sub_le_sub_right (mem_firstPrimes.mp (Finset.mem_sdiff.mp hp).1).2.le 1
      _ = _ := by simp
  have added : (s \ k).card * (boundary - 1) ≤ cost (s \ k) := by
    calc
      _ = ∑ _p ∈ s \ k, (boundary - 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp => by
        obtain ⟨hps, hpk⟩ := Finset.mem_sdiff.mp hp
        exact Nat.sub_le_sub_right (le_of_not_gt fun h => hpk (mem_firstPrimes.mpr ⟨hs p hps, h⟩)) 1
  rw [heq] at lost
  change cost k ≤ cost s
  have := cost_exchange s k
  omega

theorem initialCost_le_cutoff {s : Finset ℕ} {t : ℕ} (hs : s ∈ supports t) :
    initialCost s.card ≤ t := by
  apply (initialCost_min s _).trans (support_cost_le hs)
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hs
  exact fun _ hp => Nat.prime_of_mem_primeFactors hp

/-- If h primes of an m-element support lie beyond the first m primes, its excess
is at least the discrete second difference of the initial costs. -/
theorem exchange_penalty (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    let m := s.card
    let h := (s \ firstPrimes m).card
    initialCost (m + h) + initialCost (m - h) ≤ cost s + initialCost m := by
  dsimp only
  let k := firstPrimes s.card
  have hcard : k.card = s.card := card_firstPrimes _
  have hunion : (s ∪ k).card = s.card + (s \ k).card := by
    have := Finset.card_sdiff_add_card s k
    omega
  have hinter : (s ∩ k).card = s.card - (s \ k).card := by
    have := Finset.card_sdiff_add_card_inter s k
    omega
  have hu := initialCost_min (s ∪ k) (fun p hp =>
    (Finset.mem_union.mp hp).elim (hs p) (fun h => (mem_firstPrimes.mp h).1))
  have hi := initialCost_min (s ∩ k) (fun p hp => hs p (Finset.mem_inter.mp hp).1)
  rw [hunion] at hu
  rw [hinter] at hi
  calc
    _ ≤ cost (s ∪ k) + cost (s ∩ k) := Nat.add_le_add hu hi
    _ = cost s + initialCost s.card := Finset.sum_union_inter

end PrimeSupportGrowth
