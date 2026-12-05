import SupportCounts

/-! Exact accounting across prime supports and a finite product bound for their number. -/
namespace PrimeSupportGrowth
open OMA.S_oeis_a396949

noncomputable def members (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (2 ^ t)).filter member

noncomputable def supports (t : ℕ) : Finset (Finset ℕ) := (members t).image Nat.primeFactors

theorem count_eq_sum_fibers (t : ℕ) : count (2 ^ t) = ∑ s ∈ supports t, (fiber t s).card := by
  classical
  have eq : ((Finset.range (2 ^ t + 1)).filter fun n => 0 < n ∧ member n) = members t := by
    ext n
    simp only [members, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨h, hn, hm⟩
      exact ⟨⟨hn, by omega⟩, hm⟩
    · rintro ⟨⟨hn, h⟩, hm⟩
      exact ⟨by omega, hn, hm⟩
  rw [count, eq, Finset.card_eq_sum_card_image Nat.primeFactors (members t)]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  ext n
  simp only [members, fiber, Finset.mem_filter, and_assoc]

theorem support_cost_le {s : Finset ℕ} {t : ℕ} (hs : s ∈ supports t) : cost s ≤ t := by
  classical
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hn, hm⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn, ht⟩ := Finset.mem_Icc.mp hn
  have low := dyadic_lower (n := n) hn hm (v := ∅) (Finset.empty_subset _) (d := 0) (by simp)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((by simpa using low : 2 ^ cost n.primeFactors ≤ n).trans ht)

theorem cost_exchange (s k : Finset ℕ) : cost (s \ k) + cost k = cost s + cost (k \ s) := by
  classical
  unfold cost
  have hs := Finset.sum_union (f := fun p : ℕ => p - 1) (Finset.sdiff_disjoint (s := s) (t := k))
  have hk := Finset.sum_union (f := fun p : ℕ => p - 1) (Finset.sdiff_disjoint (s := k) (t := s))
  rw [← hk, Nat.add_comm (∑ p ∈ s, (p - 1)), ← hs]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem added_cost_le {s k : Finset ℕ} {t p : ℕ} (hs : cost s ≤ t)
    (hmin : cost k ≤ cost s) (hk : ∀ q ∈ k, q - 1 ≤ p) :
    cost (s \ k) ≤ t - cost k + (k \ s).card * p := by
  have lost : cost (k \ s) ≤ (k \ s).card * p := by
    calc
      _ ≤ ∑ _q ∈ k \ s, p := Finset.sum_le_sum fun q hq => hk q (Finset.mem_sdiff.mp hq).1
      _ = _ := by simp
  have := cost_exchange s k
  omega

def affordable (u : Finset ℕ) (t : ℕ) : Finset (Finset ℕ) :=
  u.powerset.filter fun s => cost s ≤ t

theorem support_product_bound (u : Finset ℕ) (t : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ((affordable u t).card : ℝ) ≤ Real.exp (a * t) *
      ∏ p ∈ u, (1 + Real.exp (-a * ((p - 1 : ℕ) : ℝ))) := by
  classical
  let w (s : Finset ℕ) := Real.exp (a * t) * ∏ p ∈ s, Real.exp (-a * ((p - 1 : ℕ) : ℝ))
  have hw (s : Finset ℕ) (hs : s ∈ affordable u t) : 1 ≤ w s := by
    have h : (cost s : ℝ) ≤ t := by exact_mod_cast (Finset.mem_filter.mp hs).2
    dsimp [w]
    rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
    apply Real.one_le_exp_iff.mpr
    have eq : (cost s : ℝ) = ∑ p ∈ s, ((p - 1 : ℕ) : ℝ) := by simp [cost]
    rw [← eq]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]
  calc
    _ = ∑ _s ∈ affordable u t, (1 : ℝ) := by simp
    _ ≤ ∑ s ∈ affordable u t, w s := Finset.sum_le_sum hw
    _ ≤ ∑ s ∈ u.powerset, w s := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun s _ _ => by dsimp [w]; positivity)
    _ = _ := by rw [Finset.prod_one_add, Finset.mul_sum]

end PrimeSupportGrowth
