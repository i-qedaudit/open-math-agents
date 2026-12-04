import ZarembaMinimum

/-! Distinct penultimate coordinates give distinct slopes. One candidate wins from the square onward. -/
namespace ZarembaAffine
open BoomerangWalk BoomerangEuclid BoomerangMinimum ZarembaMinimum
open ZarembaContinuants

theorem slope_injective {p q j : ℕ} (pq : 0 < q) (qp : q < p) (pj : 0 < j) (jp : j < p)
    (same : BoomerangEuclid.slope p q = BoomerangEuclid.slope p j) : q = j := by
  have rem (i : ℕ) (hi : 0 < i) (ip : i < p) :
      BoomerangEuclid.slope p i % p = p - i := by
    simp only [BoomerangEuclid.slope, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add,
      Nat.mod_eq_of_lt (show p - i < p by omega)]
  have eq := congrArg (· % p) same
  rw [rem q pq qp, rem j pj jp] at eq
  omega

def SmallestSlope (p q : ℕ) : Prop :=
  0 < q ∧ q < p ∧ ∀ j, 0 < j → j < p → BoomerangEuclid.slope p q ≤ BoomerangEuclid.slope p j

theorem exists_smallest {p : ℕ} (prime : p.Prime) : ∃ q, SmallestSlope p q := by
  let values : Set ℕ := {s | ∃ q, 0 < q ∧ q < p ∧ BoomerangEuclid.slope p q = s}
  have nonempty : values.Nonempty := ⟨_, 1, by decide, prime.one_lt, rfl⟩
  obtain ⟨q, pq, qp, eq⟩ := (Nat.sInf_mem nonempty : sInf values ∈ values)
  refine ⟨q, pq, qp, fun j pj jp => ?_⟩
  rw [eq]
  exact Nat.sInf_le (s := values) ⟨j, pj, jp, rfl⟩

theorem unique_smallest {p q j : ℕ} (hq : SmallestSlope p q) (hj : SmallestSlope p j) : q = j :=
  slope_injective hq.1 hq.2.1 hj.1 hj.2.1
    ((hq.2.2 j hj.1 hj.2.1).antisymm (hj.2.2 q hq.1 hq.2.1))

theorem price_strict {p q j t : ℕ} (prime : p.Prime) (hq : SmallestSlope p q)
    (pj : 0 < j) (jp : j < p) (different : j ≠ q) (large : p ≤ t) :
    price p t q < price p t j := by
  have ne : BoomerangEuclid.slope p q ≠ BoomerangEuclid.slope p j :=
    fun eq => different (slope_injective hq.1 hq.2.1 pj jp eq).symm
  have sl := Nat.lt_of_le_of_ne (hq.2.2 j pj jp) ne
  have gap := Nat.mul_le_mul_right t (show BoomerangEuclid.slope p q + 1 ≤ BoomerangEuclid.slope p j from sl)
  rw [Nat.add_mul, Nat.one_mul] at gap
  have turns := BoomerangCensus.depth_le prime hq.1 hq.2.1
  have qt := hq.2.1.trans_le large
  unfold price
  omega

theorem affine_minimum {p q : ℕ} (prime : p.Prime) (exactness : Exact p) (hq : SmallestSlope p q) (k : ℕ) :
    a (p ^ (k + 2)) = BoomerangEuclid.slope p q * p ^ (k + 1) + (runs p q).length := by
  have minimum := exactness (k + 1)
  have large : p ≤ p ^ (k + 1) := by
    rw [pow_succ]
    simpa using Nat.mul_le_mul_right p (Nat.one_le_pow k p prime.pos)
  obtain ⟨j, pj, jp, eq⟩ := minimum.1
  have upper := minimum.2 (show price p (p ^ (k + 1)) q ∈ prices p (p ^ (k + 1))
    from ⟨q, hq.1, hq.2.1, rfl⟩)
  by_cases same : j = q
  · subst j; exact eq.symm
  · have shorter := price_strict prime hq pj jp same large
    omega

/-- The minimum formula, existence of a restricted minimizer, and stabilization of the optimal slope. -/
def Conclusion (p : ℕ) : Prop :=
  Exact p ∧
    (∀ k : ℕ, ∃ w, BoomerangPrimePowers.Restricted (p ^ (k + 1)) w ∧ w.head? = some true ∧
      run (p ^ (k + 1)) w = 1 ∧ w.length = a (p ^ (k + 1))) ∧
    ∃ q, SmallestSlope p q ∧ ∀ k : ℕ,
      a (p ^ (k + 2)) = BoomerangEuclid.slope p q * p ^ (k + 1) + (runs p q).length

theorem all_conclusions {p : ℕ} (prime : p.Prime) (exactness : Exact p) : Conclusion p := by
  obtain ⟨q, hq⟩ := exists_smallest prime
  exact ⟨exactness, restricted prime exactness, q, hq, affine_minimum prime exactness hq⟩

theorem five_digits {p : ℕ} (prime : p.Prime) (rep : Represented p) : Conclusion p :=
  all_conclusions prime (of_representation prime rep)

end ZarembaAffine
