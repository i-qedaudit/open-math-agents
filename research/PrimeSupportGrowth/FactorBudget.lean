import OMAStatements.S_oeis_a396949

/-! Finite dyadic inequalities for the OEIS A396949 membership predicate. -/
namespace PrimeSupportGrowth
open OMA.S_oeis_a396949

def cost (s : Finset ℕ) : ℕ := ∑ p ∈ s, (p - 1)

noncomputable def fiber (t : ℕ) (s : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (2 ^ t)).filter fun n => member n ∧ n.primeFactors = s

theorem mem_fiber {n t : ℕ} {s : Finset ℕ} :
    n ∈ fiber t s ↔ (0 < n ∧ n ≤ 2 ^ t) ∧ member n ∧ n.primeFactors = s := by
  classical
  simp only [fiber, Finset.mem_filter, Finset.mem_Icc]
  rfl

theorem fiber_le_count (t : ℕ) (s : Finset ℕ) : (fiber t s).card ≤ count (2 ^ t) := by
  classical
  apply Finset.card_le_card
  intro n hn
  obtain ⟨⟨hn, ht⟩, hm, _⟩ := mem_fiber.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn, hm⟩

theorem member_iff_budget (n : ℕ) :
    member n ↔ ∑ p ∈ n.primeFactors, n.factorization p = cost n.primeFactors := by
  have h : cost n.primeFactors + n.primeFactors.card = ∑ p ∈ n.primeFactors, p := calc
    _ = ∑ p ∈ n.primeFactors, ((p - 1) + 1) := by simp [cost, Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
  unfold member
  rw [Nat.support_factorization]
  omega

def assemble (s : Finset ℕ) (f : ℕ → ℕ) : ℕ := ∏ p ∈ s, p ^ f p

theorem factorization_assemble {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ) (q : ℕ) :
    (assemble s f).factorization q = if q ∈ s then f q else 0 := by
  classical
  unfold assemble
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (hs p hp).ne_zero)]
  calc
    _ = ∑ p ∈ s, (if p = q then f p else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hs p hp).factorization_pow]
      by_cases h : p = q <;> simp [h]
    _ = _ := by simp

theorem support_assemble {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ)
    (hf : ∀ p ∈ s, 0 < f p) : (assemble s f).primeFactors = s := by
  classical
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_assemble hs]
  by_cases h : q ∈ s
  · simp [h, (hf q h).ne']
  · simp [h]

private theorem weight_sum {s v : Finset ℕ} (hv : v ⊆ s) (d : ℕ) (f : ℕ → ℕ) :
    (∑ p ∈ s, (1 + if p ∈ v then d else 0) * f p) =
    (∑ p ∈ s, f p) + d * ∑ p ∈ v, f p := by
  classical
  simp only [add_mul, one_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  rw [Finset.mul_sum]
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨hv h, h⟩⟩

theorem dyadic_lower {n : ℕ} (hn : 0 < n) (hm : member n) {v : Finset ℕ}
    (hv : v ⊆ n.primeFactors) {d : ℕ} (hw : ∀ p ∈ v, 2 ^ (d + 1) ≤ p) :
    2 ^ (cost n.primeFactors + d * ∑ p ∈ v, n.factorization p) ≤ n := by
  classical
  rw [← (member_iff_budget n).mp hm, ← weight_sum hv, ← Finset.prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      rw [pow_mul]
      apply Nat.pow_le_pow_left
      by_cases h : p ∈ v
      · simpa [h, Nat.add_comm] using hw p h
      · simpa [h] using (Nat.prime_of_mem_primeFactors hp).two_le
    _ = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm

theorem dyadic_upper {s v : Finset ℕ} (hv : v ⊆ s) {d : ℕ}
    (hw : ∀ p ∈ v, p ≤ 2 ^ (d + 1)) (hsmall : ∀ p ∈ s, p ∉ v → p ≤ 2)
    (f : ℕ → ℕ) :
    assemble s f ≤ 2 ^ ((∑ p ∈ s, f p) + d * ∑ p ∈ v, f p) := by
  classical
  rw [← weight_sum hv, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  by_cases h : p ∈ v
  · simpa [h, Nat.add_comm] using hw p h
  · simpa [h] using hsmall p hp h

end PrimeSupportGrowth
