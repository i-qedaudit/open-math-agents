import UpperBand

open Finset

namespace TotientGap

def previousPrime (q : ℕ) :=
  let P := (range q).filter Nat.Prime
  if h : P.Nonempty then P.max' h else 0

theorem previousPrime_spec {q : ℕ} (hq : 2 < q) :
    (previousPrime q).Prime ∧ previousPrime q < q ∧
      ∀ t, t.Prime → t < q → t ≤ previousPrime q := by
  let P := (range q).filter Nat.Prime
  have h : P.Nonempty := ⟨2, mem_filter.mpr ⟨mem_range.mpr hq,Nat.prime_two⟩⟩
  have he : previousPrime q = P.max' h := dif_pos h
  rw [he]
  have hm := mem_filter.mp (P.max'_mem h)
  exact ⟨hm.2,mem_range.mp hm.1, fun t ht hlt => P.le_max' t (mem_filter.mpr ⟨mem_range.mpr hlt,ht⟩)⟩

/-- The second largest exception is the product of q squared and the preceding prime. -/
theorem second_largest {q : ℕ} (hq : q.Prime) (hq₇ : 7 ≤ q) :
    IsGreatest (exceptions q ∩ Set.Iio (q^3)) (q^2 * previousPrime q) := by
  let p := previousPrime q
  obtain ⟨hp,hpq,hmax⟩ := previousPrime_spec (by omega : 2 < q)
  change Nat.Prime p at hp
  change p < q at hpq
  have hodd := hq.odd_of_ne_two (by omega)
  obtain ⟨t,ht,htlo,hthi⟩ := Nat.exists_prime_lt_and_le_two_mul (q/2) (by omega)
  have htq : t < q := by obtain ⟨j,hj⟩ := hodd; omega
  have htp : t ≤ p := hmax t ht htq
  have hhi : q*(q-1) < 2*(p*q) := by
    have hh : q-1 < 2*p := by omega
    have he := Nat.mul_lt_mul_of_pos_right hh hq.pos
    nlinarith
  have hy : q^2*p = q*(p*q) := by ring
  have hb := upper_product hq hp hq hq₇ hpq.le le_rfl hhi
  have hlo : q^2*p < q^3 := by
    have he := Nat.mul_lt_mul_of_pos_left hpq (by have := hq.pos; positivity : 0 < q^2)
    nlinarith
  refine ⟨⟨hy ▸ hb,hlo⟩,?_⟩
  intro n hn
  change n ≤ q^2*p
  by_contra! h
  have nh : q*(q*(q-1)) < 2*n := by
    have he := (Nat.mul_lt_mul_left hq.pos).2 hhi
    nlinarith
  obtain ⟨r,s,hr,_,hrs,hsq,he⟩ := upper_exception_factors hq hq₇ hn.1 nh
  have hnlt : n < q^3 := hn.2
  have hrq : r < q := by
    by_contra! h'
    obtain rfl : r = q := by omega
    obtain rfl : s = r := by omega
    nlinarith
  have hrp : r ≤ p := hmax r hr hrq
  have hpbound := Nat.mul_le_mul_left q (Nat.mul_le_mul hrp hsq)
  nlinarith

/-- A complete finite enumeration of the exceptional set for any prime q. -/
def exceptionPartners (q : ℕ) :=
  (insert (q^2) (Icc (q-1) (q*(q-1)))).filter fun m => ¬m.Prime ∧ Band q (q*m)

theorem exceptions_as_finset {q : ℕ} (hq : q.Prime) :
    exceptions q = ((exceptionPartners q).image (q*·) : Finset ℕ) := by
  ext n
  constructor
  · intro hn
    obtain ⟨m,he,hc,hlo,hhi⟩ := refined_exception hq hn
    apply mem_image.mpr
    refine ⟨m,mem_filter.mpr ⟨?_,hc,he ▸ hn.1⟩,he.symm⟩
    exact mem_insert.mpr (hhi.elim (fun h => Or.inr (mem_Icc.mpr ⟨hlo,h⟩)) Or.inl)
  · intro hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    have h := (mem_filter.mp hm).2
    refine ⟨h.2,?_⟩
    rintro ⟨r,hr,he⟩
    exact h.1 ((Nat.eq_of_mul_eq_mul_left hq.pos he).symm ▸ hr)

end TotientGap
