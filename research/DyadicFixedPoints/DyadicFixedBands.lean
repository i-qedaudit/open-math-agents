import DyadicFixedRank
import OddCutRows

/-! Multiplicities at individual levels of a pair of shifted increasing rows. -/
namespace DyadicFixedBands
open LiftCore LiftBags OddCutRows DyadicFixedRank

private theorem order_rows {m : ℤ} {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m) (c : ℕ) :
    (low m a c).Pairwise (· ≤ ·) ∧ (lag a c).Pairwise (· ≤ ·) := by
  have sm {j : ℤ} (h : j∈asc a) := small j ((Multiset.mem_sort _).mp h)
  exact ⟨List.pairwise_append.mpr ⟨asc_order a,List.pairwise_replicate_of_refl,
    fun _ h _ e => (List.eq_of_mem_replicate e) ▸ (sm h).2.le⟩,
    List.pairwise_append.mpr ⟨List.pairwise_replicate_of_refl,asc_order a,
    fun _ e _ h => by have := List.eq_of_mem_replicate e; have := sm h; omega⟩⟩

private theorem positions {m t : ℤ} (a : Bag) (c : ℕ) (ht : 0 ≤ t ∧ t < m) :
    upto t (low m a c)=upto t (asc a) ∧ upto t (lag a c)=c+upto t (asc a) := by
  simp [low,lag,upto,List.countP_replicate,not_le.mpr ht.2,ht.1]

theorem odd_bound {m : ℤ} {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m) (c : ℕ) {t : ℤ}
    (ht : 0 ≤ t ∧ t < m) : (sums m a c).count (2*t+1) ≤ c := by
  obtain ⟨ol,os⟩ := order_rows small c
  obtain ⟨pl,ps⟩ := positions a c ht
  have first := lower ol os t t
  have last := upper ol os t t
  rw [pl,ps,min_eq_left (by omega),← two_mul] at first
  rw [pl,ps,max_eq_right (by omega),← two_mul] at last
  change _ ≤ upto (2*t) (sums m a c) at first
  change upto (2*t+1) (sums m a c) ≤ _ at last
  have diff := count_at (sums m a c) (2*t+1)
  rw [show 2*t+1-1=2*t by ring] at diff
  omega

/-- A sufficiently long run contributes its length minus the shift at the even sum. -/
theorem even_band {m : ℤ} {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m) (c : ℕ) {i : ℤ}
    (hi : 1 ≤ i ∧ i < m) :
    (c ≤ a.count i → (sums m a c).count (2*i)=a.count i-c) ∧
    (a.count i ≤ c → (sums m a c).count (2*i) ≤ c-a.count i) := by
  let w := sums m a c
  let p := upto (i-1) (asc a)
  let k := a.count i
  obtain ⟨ol,os⟩ := order_rows small c
  obtain ⟨l0,s0⟩ := positions a c (t:=i-1) (m:=m) (by omega)
  obtain ⟨l1,s1⟩ := positions a c (t:=i) (m:=m) (by omega)
  have ct : (asc a).count i=k := by
    calc
      _ = (bag (asc a)).count i := (Multiset.coe_count i (asc a)).symm
      _ = k := by rw [bag_asc]
  have q : upto i (asc a)=p+k := by simpa only [p,k,ct] using (count_at (asc a) i).symm
  have g0 := upper ol os (i-1) (i-1)
  have g1 := lower ol os i i
  have h0 := lower ol os i (i-1)
  have h1 := upper ol os i (i-1)
  rw [l0,s0,max_eq_right (by omega),show i-1+(i-1)+1=2*i-1 by ring] at g0
  rw [l1,s1,q,min_eq_left (by omega),←two_mul] at g1
  rw [l1,s0,q,show i+(i-1)=2*i-1 by ring] at h0
  rw [l1,s0,q,show i+(i-1)+1=2*i by ring] at h1
  change upto (2*i-1) w ≤ c+p at g0
  change p+k ≤ upto (2*i) w at g1
  change min (p+k) (c+p) ≤ upto (2*i-1) w at h0
  change upto (2*i) w ≤ max (p+k) (c+p) at h1
  have diff := count_at w (2*i)
  change (c≤k → w.count (2*i)=k-c) ∧ (k≤c → w.count (2*i)≤c-k)
  omega

theorem even_cap {m : ℤ} {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m) {c : ℕ} {i : ℤ}
    (hi : 1 ≤ i ∧ i < m) (present : 0 < a.count i) (cap : a.count i ≤ 2*c) :
    (sums m a c).count (2*i) ≤ c ∧ ((sums m a c).count (2*i)=c → a.count i=2*c) := by
  obtain ⟨long,short⟩ := even_band small c hi
  by_cases h : c ≤ a.count i
  · have := long h
    omega
  · have := short (by omega)
    omega

end DyadicFixedBands
