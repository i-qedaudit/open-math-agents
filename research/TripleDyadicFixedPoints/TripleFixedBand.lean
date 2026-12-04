import DyadicFixedBands

/-! Level sets of sums of increasing rows and the equality case at an odd digit. -/
namespace TripleFixedBand
open LiftCore LiftBags OddCutRows DyadicFixedRank

/-- The two occurrences occupy half-open intervals in each row. If they miss one
another, the gap between them bounds the number of positions with the prescribed sum. -/
theorem row_band {u v : Word} (ou : u.Pairwise (· ≤ ·)) (ov : v.Pairwise (· ≤ ·)) (x y : ℤ) :
    let start := max (upto (x-1) u) (upto (y-1) v)
    let stop := min (upto x u) (upto y v)
    let count := (List.zipWith (· + ·) u v).count (x+y)
    (start ≤ stop → count=stop-start) ∧ (stop ≤ start → count ≤ start-stop) := by
  let w := List.zipWith (· + ·) u v
  have low := lower ou ov x y
  have high := upper ou ov (x-1) (y-1)
  have cross₁ := lower ou ov (x-1) y
  have cross₂ := lower ou ov x (y-1)
  have cross₃ := upper ou ov (x-1) y
  have cross₄ := upper ou ov x (y-1)
  rw [show x-1+(y-1)+1=x+y-1 by ring] at high
  rw [show x-1+y=x+y-1 by ring] at cross₁
  rw [show x+(y-1)=x+y-1 by ring] at cross₂
  rw [show x-1+y+1=x+y by ring] at cross₃
  rw [show x+(y-1)+1=x+y by ring] at cross₄
  have dx := count_at u x
  have dy := count_at v y
  have ds := count_at (List.zipWith (· + ·) u v) (x+y)
  dsimp only
  omega

private theorem ordered {m : ℤ} {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m) (c : ℕ) :
    (low m a c).Pairwise (· ≤ ·) ∧ (lag a c).Pairwise (· ≤ ·) := by
  have sm {j : ℤ} (h : j∈asc a) := small j ((Multiset.mem_sort _).mp h)
  exact ⟨List.pairwise_append.mpr ⟨asc_order a,List.pairwise_replicate_of_refl,
    fun _ h _ e => (List.eq_of_mem_replicate e) ▸ (sm h).2.le⟩,
    List.pairwise_append.mpr ⟨List.pairwise_replicate_of_refl,asc_order a,
    fun _ e _ h => by have := List.eq_of_mem_replicate e; have := sm h; omega⟩⟩

private theorem rank_step (a : Bag) (j : ℤ) :
    upto j (asc a)=upto (j-1) (asc a)+a.count j := by
  have eq := count_at (asc a) j
  rw [←Multiset.coe_count j (asc a)] at eq
  change _+(bag (asc a)).count j=_ at eq
  simpa only [bag_asc] using eq.symm

theorem odd_band {m t : ℤ} {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m)
    (ht : 1 ≤ t ∧ t+1 < m) (c : ℕ) :
    let h := min c (a.count t)+min c (a.count (t+1))
    let d := (sums m a c).count (2*t+1)
    (c ≤ h → d=h-c) ∧ (h ≤ c → d ≤ c-h) := by
  obtain ⟨ou,ov⟩ := ordered small c
  have rows := row_band ou ov (t+1) t
  have left (j : ℤ) (lim : j < m) : upto j (low m a c)=upto j (asc a) := by
    simp [low,upto,List.countP_replicate,not_le.mpr lim]
  have right (j : ℤ) (zero : 0 ≤ j) : upto j (lag a c)=c+upto j (asc a) := by
    simp [lag,upto,List.countP_replicate,zero]
  dsimp only at rows ⊢
  rw [show t+1-1=t by ring,left t (by omega),right (t-1) (by omega),left (t+1) ht.2,right t (by omega),
    show t+1+t=2*t+1 by ring] at rows
  have e₁ := rank_step a t
  have e₂ := rank_step a (t+1)
  rw [show t+1-1=t by ring] at e₂
  change (_ → (List.zipWith (· + ·) (low m a c) (lag a c)).count (2*t+1)=_) ∧
    (_ → (List.zipWith (· + ·) (low m a c) (lag a c)).count (2*t+1)≤_)
  omega

/-- For two represented neighboring labels the maximum odd count determines both
lengths, even when one or both could be shorter than the shift. -/
theorem saturated_iff {m t : ℤ} {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m)
    (ht : 1 ≤ t ∧ t+1 < m) (c : ℕ) (p : 0 < a.count t) (q : 0 < a.count (t+1)) :
    (sums m a c).count (2*t+1)=c ↔ c ≤ a.count t ∧ c ≤ a.count (t+1) := by
  have h := odd_band small ht c
  dsimp only at h
  omega

end TripleFixedBand
