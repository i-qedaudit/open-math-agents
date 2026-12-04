import TripleFixedChamber

/-! An exact even-level count when the two bordering digit runs cover a shortfall. -/
namespace OddAdjacentRows
open LiftCore LiftBags DyadicFixedRank OddCutRows TripleFixedBand

private theorem row_order {m : ℤ} {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m) (c : ℕ) :
    (low m a c).Pairwise (· ≤ ·) ∧ (lag a c).Pairwise (· ≤ ·) := by
  have sm {j : ℤ} (h : j∈asc a) := small j ((Multiset.mem_sort _).mp h)
  exact ⟨List.pairwise_append.mpr ⟨asc_order a,List.pairwise_replicate_of_refl,
    fun _ h _ e => (List.eq_of_mem_replicate e) ▸ (sm h).2.le⟩,
    List.pairwise_append.mpr ⟨List.pairwise_replicate_of_refl,asc_order a,
    fun _ e _ h => by have := List.eq_of_mem_replicate e; have := sm h; omega⟩⟩

theorem even_short {m i : ℤ} {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m)
    (hi : 1 ≤ i ∧ i < m) (c : ℕ) (short : a.count i ≤ c)
    (left : c ≤ (lag a c).count (i-1)+a.count i)
    (right : c ≤ a.count i+(low m a c).count (i+1)) :
    (sums m a c).count (2*i)=c-a.count i := by
  obtain ⟨ol,os⟩ := row_order small c
  have rows := (row_band ol os (i+1) (i-1)).1
  have ur := count_at (low m a c) (i+1)
  have vr := count_at (lag a c) (i-1)
  have ar := count_at (asc a) i
  rw [← Multiset.coe_count i (asc a)] at ar
  change _+(bag (asc a)).count i=_ at ar
  rw [bag_asc] at ar
  have before : upto i (low m a c)=upto i (asc a) := by
    simp [low,upto,List.countP_replicate,not_le.mpr hi.2]
  have after : upto (i-1) (lag a c)=c+upto (i-1) (asc a) := by
    simp [lag,upto,List.countP_replicate]
    omega
  rw [show i+1-1=i by ring] at ur rows
  rw [show i+1+(i-1)=2*i by ring] at rows
  change (List.zipWith (· + ·) (low m a c) (lag a c)).count (2*i)=_
  omega

theorem even_exact {m i : ℤ} {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m)
    (hi : 1 ≤ i ∧ i < m) (c : ℕ)
    (left : c ≤ (lag a c).count (i-1)+a.count i)
    (right : c ≤ a.count i+(low m a c).count (i+1)) :
    (sums m a c).count (2*i)=(a.count i-c)+(c-a.count i) := by
  by_cases long : c ≤ a.count i
  · have eq := (DyadicFixedBands.even_band small c hi).1 long
    omega
  · have eq := even_short small hi c (by omega) left right
    omega

end OddAdjacentRows
