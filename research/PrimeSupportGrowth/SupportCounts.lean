import FactorBudget
import ExponentProfiles

/-! Binomial upper and lower bounds for a fixed prime support at a dyadic cutoff. -/
namespace PrimeSupportGrowth
open OMA.S_oeis_a396949

private def completed {s : Finset ℕ} {h : ℕ} (v : Profile s h) (p : ℕ) : ℕ :=
  if hp : p ∈ s then v.1 ⟨p, hp⟩ else cost (insert 2 s) - ∑ i, v.1 i

private theorem sum_completed {s : Finset ℕ} {h : ℕ} (v : Profile s h) :
    ∑ q ∈ s, completed v q = ∑ i, v.1 i := by
  rw [← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun i _ => by simp [completed, i.property]

theorem lower_fiber {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (h2 : 2 ∉ s)
    {h d t : ℕ} (hh : h < cost (insert 2 s))
    (hw : ∀ p ∈ s, p ≤ 2 ^ (d + 1)) (ht : cost (insert 2 s) + d * h ≤ t) :
    h.choose s.card ≤ (fiber t (insert 2 s)).card := by
  classical
  let u := insert 2 s
  have hprime (p : ℕ) (hp : p ∈ u) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · decide
    · exact hs p hp
  have hpos (v : Profile s h) (p : ℕ) (hp : p ∈ u) : 0 < completed v p := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · have := v.2.2
      simp only [completed, dif_neg h2]
      omega
    · simpa [completed, hp] using v.2.1 ⟨p, hp⟩
  have sum_all (v : Profile s h) : ∑ p ∈ u, completed v p = cost u := by
    rw [show u = insert 2 s from rfl, Finset.sum_insert h2, sum_completed]
    simp only [completed, dif_neg h2]
    have := v.2.2
    omega
  have hmem (v : Profile s h) : assemble u (completed v) ∈ fiber t u := by
    let n := assemble u (completed v)
    have hn : 0 < n := Finset.prod_pos fun q hq => pow_pos (hprime q hq).pos _
    have hsup : n.primeFactors = u := support_assemble hprime _ (hpos v)
    have hm : member n := by
      rw [member_iff_budget, hsup, ← sum_all v]
      exact Finset.sum_congr rfl fun q hq => by
        simpa [n, hq] using factorization_assemble hprime (completed v) q
    have hbound := dyadic_upper (s := u) (Finset.subset_insert _ _) hw
      (fun q hq hqs => (Finset.mem_insert.mp hq).elim (fun heq => heq.le) (fun h => (hqs h).elim))
      (completed v)
    rw [sum_all, sum_completed] at hbound
    have he := Nat.add_le_add_left (Nat.mul_le_mul_left d v.2.2) (cost u)
    exact mem_fiber.mpr ⟨⟨hn, hbound.trans (Nat.pow_le_pow_right (by decide) (he.trans ht))⟩, hm, hsup⟩
  let encode (v : Profile s h) : ↥(fiber t u) := ⟨_, hmem v⟩
  have hinj : Function.Injective encode := by
    intro v w hvw
    apply Subtype.ext
    funext i
    have e := congrArg (fun z : ↥(fiber t u) => z.val.factorization (i : ℕ)) hvw
    change (assemble u (completed v)).factorization i = (assemble u (completed w)).factorization i at e
    rw [factorization_assemble hprime, factorization_assemble hprime] at e
    have hi : (i : ℕ) ∈ u := Finset.mem_insert_of_mem i.property
    simpa [hi, completed, i.property] using e
  simpa [card_profile] using Fintype.card_le_of_injective encode hinj

theorem upper_fiber {s v : Finset ℕ} (hv : v ⊆ s) {t d : ℕ} (hd : 0 < d)
    (hw : ∀ p ∈ v, 2 ^ (d + 1) ≤ p) : (fiber t s).card ≤
      (t + 1) ^ (s \ v).card * ((t - cost s) / d).choose v.card := by
  classical
  let small := s \ v
  let h := (t - cost s) / d
  have spec (a : ↥(fiber t s)) := mem_fiber.mp a.property
  have budget (a : ↥(fiber t s)) :
      cost s + d * ∑ p ∈ v, a.val.factorization p ≤ t := by
    obtain ⟨⟨ha, hbound⟩, hm, he⟩ := spec a
    have hvin : v ⊆ a.val.primeFactors := by rwa [he]
    have low := dyadic_lower ha hm hvin hw
    rw [he] at low
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (low.trans hbound)
  have single (a : ↥(fiber t s)) (p : ℕ) (hp : p ∈ s) : a.val.factorization p ≤ t := by
    obtain ⟨_, hm, he⟩ := spec a
    have e := (member_iff_budget _).mp hm
    rw [he] at e
    have le := Finset.single_le_sum (f := a.val.factorization) (fun _ _ => Nat.zero_le _) hp
    have b := budget a
    omega
  let low (a : ↥(fiber t s)) (p : small) : Fin (t + 1) :=
    ⟨a.val.factorization p, Nat.lt_succ_of_le (single a p (Finset.mem_sdiff.mp p.property).1)⟩
  let high (a : ↥(fiber t s)) : Profile v h :=
    ⟨fun p => a.val.factorization p, fun p =>
      (Nat.prime_of_mem_primeFactors (by rw [(spec a).2.2]; exact hv p.property)).factorization_pos_of_dvd
        (spec a).1.1.ne' (Nat.dvd_of_mem_primeFactors (by rw [(spec a).2.2]; exact hv p.property)), by
      rw [Finset.sum_coe_sort, Nat.le_div_iff_mul_le hd, Nat.mul_comm]
      have := budget a
      omega⟩
  let encode (a : ↥(fiber t s)) := (low a, high a)
  have hinj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (spec a).1.1.ne' (spec b).1.1.ne'
    intro q
    by_cases hq : q ∈ v
    · exact congrArg (fun z => (z : (small → Fin (t + 1)) × Profile v h).2.1 ⟨q, hq⟩) hab
    by_cases hs : q ∈ s
    · have hm : q ∈ small := Finset.mem_sdiff.mpr ⟨hs, hq⟩
      exact congrArg (fun z => ((z : (small → Fin (t + 1)) × Profile v h).1 ⟨q, hm⟩).val) hab
    have ha : q ∉ a.val.factorization.support := by simpa [(spec a).2.2] using hs
    have hb : q ∉ b.val.factorization.support := by simpa [(spec b).2.2] using hs
    rw [Finsupp.notMem_support_iff.mp ha, Finsupp.notMem_support_iff.mp hb]
  simpa [small, h, card_profile] using Fintype.card_le_of_injective encode hinj

end PrimeSupportGrowth
