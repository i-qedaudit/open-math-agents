import PrimeSource

/-!
# Counting primes preceding colliding ratios

Disjoint strings of natural numbers fit into the gaps after the larger primes.
-/

namespace PrimeRatios

open OMA.S_oeis_a263399

noncomputable def indices (lo hi : ℕ) (P : ℕ → Prop) : Finset ℕ := by
  classical exact (Finset.range hi).filter (fun i => lo ≤ primeAt i ∧ primeAt i < hi ∧ P i)

def occurs (i : ℕ) : Prop := ∃ k m, Hit k m (i+1)
def occurs_at (k : ℤ) (i : ℕ) : Prop := ∃ m, Hit k m (i+1)

/-- The index cut-off in `indices` includes every prime below `hi`. -/
theorem mem_indices {lo hi i : ℕ} {P : ℕ → Prop} :
    i ∈ indices lo hi P ↔ lo ≤ primeAt i ∧ primeAt i < hi ∧ P i := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    have hle : i+2 ≤ primeAt i := Nat.add_two_le_nth_prime i
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := h.2.1; omega), h⟩

theorem pack (S : Finset ℕ) (B X : ℕ)
    (h : ∀ i ∈ S, primeAt i < X ∧ primeAt i + B ≤ primeAt (i+1)) :
    S.card*B ≤ X+B := by
  let encode (ir : ℕ × ℕ) := primeAt ir.1 + ir.2
  have hto : Set.MapsTo encode (↑(S ×ˢ Finset.range B)) (↑(Finset.range (X+B))) := by
    rintro ⟨i,r⟩ hm
    obtain ⟨hi,hr⟩ := Finset.mem_product.mp hm
    have hri := Finset.mem_range.mp hr
    have hb := (h i hi).1
    apply Finset.mem_range.mpr
    change primeAt i+r < X+B
    omega
  have sep {i j r s : ℕ} (hij : i < j) (hi : i ∈ S) (hr : r < B) :
      primeAt i+r < primeAt j+s := by
    have hgap := (h i hi).2
    have hmono := primeAt_strictMono.monotone (show i+1 ≤ j by omega)
    omega
  have hinj : (↑(S ×ˢ Finset.range B) : Set (ℕ × ℕ)).InjOn encode := by
    rintro ⟨i,r⟩ hir ⟨j,s⟩ hjs he
    obtain ⟨hi,hr⟩ := Finset.mem_product.mp hir
    obtain ⟨hj,hs⟩ := Finset.mem_product.mp hjs
    change primeAt i+r = primeAt j+s at he
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ((sep hij hi (Finset.mem_range.mp hr)).ne he).elim
    · have hrs : r = s := by omega
      cases hrs; rfl
    · exact ((sep hji hj (Finset.mem_range.mp hs)).ne he.symm).elim
  simpa using Finset.card_le_card_of_injOn encode hto hinj

theorem shell (B : ℕ) :
    (indices (B^6) ((2*B)^6) occurs).card*B ≤ (2*B)^6+B := by
  apply pack
  intro i hi
  obtain ⟨hB,hX,k,m,e⟩ := mem_indices.mp hi
  refine ⟨hX, ?_⟩
  have hs := e.sixth_power
  simp only [pr_succ] at hs
  have hn : primeAt i < primeAt (i+1) := primeAt_strictMono (Nat.lt_succ_self i)
  change (primeAt i : ℤ) < ((primeAt (i+1) : ℤ) - primeAt i)^6 at hs
  have hl : (B : ℤ)^6 ≤ primeAt i := by exact_mod_cast hB
  by_contra! h
  have hgap : (primeAt (i+1) : ℤ)-primeAt i ≤ B := by omega
  have := pow_le_pow_left₀ (by omega : 0 ≤ (primeAt (i+1) : ℤ)-primeAt i) hgap 6
  omega

theorem fixed_shell (B : ℕ) (k : ℤ) :
    (indices ((k.natAbs+2)*B^2) ((k.natAbs+2)*(2*B)^2) (occurs_at k)).card*B ≤
      (k.natAbs+2)*(2*B)^2+B := by
  apply pack
  intro i hi
  obtain ⟨hB,hX,m,e⟩ := mem_indices.mp hi
  refine ⟨hX, ?_⟩
  have hs := e.fixed_shift
  simp only [pr_succ] at hs
  have hn : primeAt i < primeAt (i+1) := primeAt_strictMono (Nat.lt_succ_self i)
  by_contra! h
  have hgap : (primeAt (i+1) : ℤ)-primeAt i ≤ B := by omega
  have hpow := pow_le_pow_left₀ (by omega : 0 ≤ (primeAt (i+1) : ℤ)-primeAt i) hgap 2
  have habs : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs _
  have hl : ((k.natAbs : ℤ)+2)*(B : ℤ)^2 ≤ primeAt i := by exact_mod_cast hB
  rw [habs] at hl
  have hk : 0 ≤ |k|+2 := by positivity
  exact (not_le_of_gt hs) ((mul_le_mul_of_nonneg_left hpow hk).trans hl)

end PrimeRatios
