import research.PrimitiveThreeSquares.Content
import Mathlib

/-! Remove common square factors from unrestricted positive three-square representations. -/

namespace ThreeSquareContent
open OMA.S_oeis_a223734

def squareDivisors (n : ℕ) : Finset ℕ := n.divisors.filter fun d ↦ d^2 ∣ n

theorem mem_squareDivisors {n d : ℕ} (hn : 0 < n) :
    d ∈ squareDivisors n ↔ d^2 ∣ n := by
  simp only [squareDivisors,Finset.mem_filter,Nat.mem_divisors]
  exact ⟨And.right,fun h ↦ ⟨⟨(show d ∣ d^2 by simp [pow_two]).trans h,hn.ne'⟩,h⟩⟩

theorem raw_finite (n : ℕ) : (raw n).Finite := by
  apply ((Set.finite_le_nat n).prod ((Set.finite_le_nat n).prod (Set.finite_le_nat n))).subset
  intro t ht
  obtain ⟨⟨hx,hxy,hyz⟩,hw⟩ := ht
  have hz : 1 ≤ t.2.2 := by omega
  have hsq : t.2.2 ≤ t.2.2^2 := le_self_pow₀ hz (by decide)
  change t.1^2+t.2.1^2+t.2.2^2=n at hw
  change t.1 ≤ n ∧ t.2.1 ≤ n ∧ t.2.2 ≤ n
  exact ⟨by omega,by omega,by omega⟩

theorem layer_ncard {n d : ℕ} (hd : 0 < d) (dn : d^2 ∣ n) :
    (layer n d).ncard=(reps (n/d^2)).ncard := congrArg ENat.toNat (layer_size hd dn)

theorem disjoint_layers {n d e : ℕ} (hne : d ≠ e) : Disjoint (layer n d) (layer n e) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ hne (hx.2.symm.trans hy.2)

theorem union_layers {n : ℕ} (hn : 0<n) :
    (⋃ d ∈ (squareDivisors n : Set ℕ), layer n d)=raw n := by
  ext t
  simp only [Set.mem_iUnion,SetLike.mem_coe]
  constructor
  · rintro ⟨d,_,hd⟩
    exact hd.1
  · intro ht
    exact ⟨content t,(mem_squareDivisors hn).mpr (normalize ht).2.1,ht,rfl⟩

theorem total_by_square_divisors {n : ℕ} (hn : 0<n) :
    (raw n).ncard=∑ d ∈ squareDivisors n, (reps (n/d^2)).ncard := by
  classical
  have fin := (squareDivisors n).finite_toSet
  have fs : ∀ d ∈ (squareDivisors n : Set ℕ), (layer n d).Finite :=
    fun _ _ ↦ (raw_finite n).subset fun _ h ↦ h.1
  have dis : (squareDivisors n : Set ℕ).PairwiseDisjoint (layer n) :=
    fun _ _ _ _ h ↦ disjoint_layers h
  rw [←union_layers hn,fin.ncard_biUnion fs dis,finsum_mem_eq_finite_toFinset_sum _ fin]
  simp only [Finset.finite_toSet_toFinset]
  apply Finset.sum_congr rfl
  intro d hd
  have dn := (mem_squareDivisors hn).mp hd
  exact layer_ncard (Nat.pos_of_dvd_of_pos ((show d ∣ d^2 by simp [pow_two]).trans dn) hn) dn

theorem primitive_recursion {n : ℕ} (hn : 0<n) :
    (reps n).ncard = (raw n).ncard -
      ∑ d ∈ (squareDivisors n).erase 1, (reps (n/d^2)).ncard := by
  have one : 1 ∈ squareDivisors n := (mem_squareDivisors hn).mpr (by simp)
  have eq := Finset.sum_erase_add (squareDivisors n) (fun d ↦ (reps (n/d^2)).ncard) one
  rw [←total_by_square_divisors hn] at eq
  simp only [one_pow,Nat.div_one] at eq
  omega

theorem raw_eq_primitive_of_squarefree {n : ℕ} (sq : Squarefree n) : raw n=reps n := by
  ext t
  rw [mem_primitive]
  constructor
  · intro ht
    have cu : content t=1 := Nat.isUnit_iff.mp (sq (content t) (by
      simpa [pow_two] using (normalize ht).2.1))
    exact ⟨ht.1,ht.2,cu⟩
  · rintro ⟨h1,h2,_⟩
    exact ⟨h1,h2⟩

end ThreeSquareContent
