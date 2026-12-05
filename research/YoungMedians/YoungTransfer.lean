import Mathlib

/-! Algebraic ingredients for transferring polygon incidences between orders. -/

namespace YoungTransfer

open Finset

/-- Rational relations at a primitive root of prime order with augmentation zero
have zero coefficient in every residue class, even when all residues occur. -/
theorem prime_balance {K : Type*} [Field K] [CharZero K] {p : ℕ} {z : K}
    (hp : p.Prime) (hz : IsPrimitiveRoot z p) (c : Fin p → ℤ)
    (hs : ∑ i, c i = 0) (hv : ∑ i, (c i : K) * z ^ i.val = 0) (i : Fin p) :
    c i = 0 := by
  have h := (hz.sum_eq_zero_iff_forall_eq_int hp c).1 hv
  have he : (∑ j : Fin p, c j) = p * c i := by
    calc
      _ = ∑ _j : Fin p, c i := sum_congr rfl fun j _ => h j i
      _ = _ := by simp
  rw [he] at hs
  exact (mul_eq_zero.mp hs).resolve_left (by exact_mod_cast hp.ne_zero)

/-- A cancellation in every fiber persists under identification of those fibers. -/
theorem transport_sum {A B R : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [CommRing R] (g : A → B) (c : A → R) (weight : B → R)
    (hc : ∀ b, (∑ i : {a // g a = b}, c i) = 0) :
    ∑ a, c a * weight (g a) = 0 := by
  rw [← Fintype.sum_fiberwise g]
  apply sum_eq_zero
  intro b _
  calc
    (∑ i : {a // g a = b}, c i * weight (g i)) =
        ∑ i : {a // g a = b}, c i * weight b := by
          exact sum_congr rfl fun i _ => by rw [i.property]
    _ = 0 := by rw [← sum_mul, hc b, zero_mul]

/-- An auxiliary collection whose prime product exceeds all obstruction factors
has a member at which every selected minor stays nonzero. -/
theorem auxiliary_prime {ι : Type*} [Fintype ι] (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (b : ι → ℕ) (bound : ℕ)
    (hpos : ∀ i, 0 < b i) (hle : ∀ i, b i ≤ bound)
    (hprod : bound ^ Fintype.card ι < ∏ p ∈ s, p) :
    ∃ p ∈ s, ∀ i, ¬ p ∣ b i := by
  classical
  by_contra! h
  have hd : (∏ p ∈ s, p) ∣ (∏ i, b i) := by
    apply prod_primes_dvd
    · exact fun p hp => (hs p hp).prime
    · intro p hp
      obtain ⟨i, hi⟩ := h p hp
      exact hi.trans (dvd_prod_of_mem b (mem_univ i))
  have hbl : (∏ i, b i) ≤ bound ^ Fintype.card ι := by
    simpa using (prod_le_prod' (s := (univ : Finset ι)) (f := b)
      (g := fun _ => bound) (fun i _ => hle i))
  exact (not_lt_of_ge ((Nat.le_of_dvd (prod_pos fun i _ => hpos i) hd).trans hbl)) hprod

/-- An invertible determinant forces the square subsystem to have trivial kernel
over any commutative ring, including composite residue rings. -/
theorem trivial_kernel_of_det_unit {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (a : Matrix ι ι R) (h : IsUnit a.det) (v : ι → R)
    (hv : a.mulVec v = 0) : v = 0 := by
  have he := congrArg a.adjugate.mulVec hv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_zero] at he
  obtain ⟨u, hu⟩ := h
  rw [← hu] at he
  have hz := congrArg (fun w : ι → R => (↑u⁻¹ : R) • w) he
  simpa [smul_smul] using hz

/-- Counting the zeros of a nonzero linear form on a finite vector space. -/
theorem card_kernel_mul {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Fintype V] (f : V →ₗ[K] K) (hf : f ≠ 0) :
    Fintype.card V = Fintype.card K * Nat.card f.ker := by
  have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker.toAddSubgroup
  have he := Nat.card_congr (f.quotKerEquivOfSurjective
    (LinearMap.surjective_iff_ne_zero.mpr hf)).toEquiv
  change Nat.card V = Nat.card (V ⧸ f.ker) * Nat.card f.ker at hcard
  rw [he] at hcard
  simpa only [Nat.card_eq_fintype_card] using hcard

/-- Fewer than |K| proper linear hyperplanes cannot cover a finite K-vector space. -/
theorem avoid_hyperplanes {K V ι : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Fintype V] [Fintype ι] (forms : ι → V →ₗ[K] K)
    (hf : ∀ i, forms i ≠ 0) (hc : Fintype.card ι < Fintype.card K) :
    ∃ x : V, ∀ i, forms i x ≠ 0 := by
  classical
  let sets : ι → Finset V := fun i => univ.filter fun x => forms i x = 0
  have hcard (i : ι) : Fintype.card V = Fintype.card K * (sets i).card := by
    have h := card_kernel_mul (forms i) (hf i)
    have he : Nat.card (forms i).ker = (sets i).card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype (fun x => forms i x = 0)
    rwa [he] at h
  by_contra! h
  have he : univ.biUnion sets = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := h x
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hle := Finset.card_biUnion_le (s := univ) (t := sets)
  rw [he, card_univ] at hle
  have hm := Nat.mul_le_mul_left (Fintype.card K) hle
  rw [Finset.mul_sum] at hm
  simp_rw [← hcard] at hm
  simp only [sum_const, card_univ, nsmul_eq_mul] at hm
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hc Fintype.card_pos)) hm

/-- A single integer denominator certifies row-span containment over any residue
ring in which that denominator is a unit. -/
theorem row_certificate {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    (a : ι → κ → R) (g x : κ → R) (c : ι → R) (d : R) (hd : IsUnit d)
    (hc : ∀ j, d * g j = ∑ i, c i * a i j)
    (hx : ∀ i, ∑ j, a i j * x j = 0) : ∑ j, g j * x j = 0 := by
  have h : d * (∑ j, g j * x j) = 0 := by
    calc
      _ = ∑ j, (d * g j) * x j := by simp [Finset.mul_sum, mul_assoc]
      _ = ∑ j, ∑ i, c i * (a i j * x j) := by
        simp only [hc, Finset.sum_mul, mul_assoc]
      _ = ∑ i, ∑ j, c i * (a i j * x j) := Finset.sum_comm
      _ = 0 := by simp [← Finset.mul_sum, hx]
  exact hd.mul_right_eq_zero.mp h

end YoungTransfer
