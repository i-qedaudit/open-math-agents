import OddAdjacentRows
import OddFixedEdges

/-! Local counts of row sums when each two neighboring runs meet the shift length. -/
namespace OddAdjacentLevels
open LiftCore LiftBags OddCutRows TripleFixedBand OddFixedEdges OddAdjacentRows

def padded (m c : ℕ) (a : Bag) (i : ℕ) := if i=0 ∨ i=m then c else a.count (i:ℤ)

def covered (m c : ℕ) (a : Bag) := ∀ i : ℕ, i < m →
    c ≤ padded m c a i+padded m c a (i+1)

def level (c : ℕ) (k : ℕ → ℕ) (j : ℕ) :=
  let i := j/2
  if j%2=0 then (k i-c)+(c-k i) else min c (k i)+min c (k (i+1))-c

theorem pad_inner {m i : ℕ} (c : ℕ) (a : Bag) (lo : 0 < i) (hi : i < m) :
    padded m c a i=a.count (i:ℤ) := by simp [padded,lo.ne',hi.ne]

private theorem sorted_count (a : Bag) (j : ℤ) : (asc a).count j=a.count j := by
  rw [← Multiset.coe_count j (asc a)]
  exact congrArg (Multiset.count j) (bag_asc a)

private theorem lag_count {m : ℕ} {a : Bag} (sm : ∀ d∈a, 1 ≤ d ∧ d < (m:ℤ)) (c : ℕ)
    {i : ℕ} (hi : i < m) : (lag a c).count (i:ℤ)=padded m c a i := by
  by_cases z : i=0
  · subst i
    have no : a.count 0=0 := Multiset.count_eq_zero_of_notMem (fun h => by have := (sm 0 h).1; omega)
    simp [lag,padded,sorted_count,no]
  · simp [lag,padded,List.count_replicate,sorted_count,z,hi.ne,show (0:ℤ)≠(i:ℤ) by omega]

private theorem low_count {m : ℕ} {a : Bag} (sm : ∀ d∈a, 1 ≤ d ∧ d < (m:ℤ)) (c : ℕ)
    {i : ℕ} (lo : 0 < i) (hi : i ≤ m) : (low (m:ℤ) a c).count (i:ℤ)=padded m c a i := by
  by_cases eq : i=m
  · subst i
    have no : a.count (m:ℤ)=0 := Multiset.count_eq_zero_of_notMem (fun h => lt_irrefl _ (sm _ h).2)
    simp [low,padded,sorted_count,no]
  · simp [low,padded,List.count_replicate,sorted_count,lo.ne',eq,Ne.symm eq]

theorem even_level {m : ℕ} {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < (m:ℤ)) {c : ℕ}
    (cov : covered m c a) {i : ℕ} (lo : 0 < i) (hi : i < m) :
    (sums m a c).count (2*(i:ℤ))=(padded m c a i-c)+(c-padded m c a i) := by
  have left := cov (i-1) (by omega)
  rw [show i-1+1=i by omega] at left
  have right := cov i hi
  have l := lag_count small c (i:=i-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one] at l
  have r := low_count small c (i:=i+1) (by omega) (by omega)
  rw [Nat.cast_add_one] at r
  rw [pad_inner c a lo hi] at left right ⊢
  exact even_exact small (by omega) c (l ▸ left) (r ▸ right)

theorem odd_level {m : ℕ} (hm : 2 ≤ m) {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < (m:ℤ)) {c : ℕ}
    (cov : covered m c a) {i : ℕ} (hi : i < m) :
    (sums m a c).count (2*(i:ℤ)+1)=min c (padded m c a i)+min c (padded m c a (i+1))-c := by
  have edge := edges (m:=(m:ℤ)) (by omega) small c
  by_cases z : i=0
  · subst i
    simpa [padded,show 1≠m by omega] using edge.1
  · by_cases last : i+1=m
    · have endeq : 2*(i:ℤ)+1=2*(m:ℤ)-1 := by omega
      have prior : (m:ℤ)-1=(i:ℤ) := by omega
      rw [endeq,edge.2,prior,pad_inner c a (by omega) hi,last]
      simp [padded]
    · have pos : 0 < i := by omega
      have next : i+1 < m := by omega
      have b := cov i hi
      rw [pad_inner c a pos hi,pad_inner c a (by omega) next,Nat.cast_add_one] at b ⊢
      have h := (odd_band (t:=(i:ℤ)) small (by omega) c).1
      exact h (by omega)

theorem levels {m : ℕ} (hm : 2 ≤ m) {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < (m:ℤ)) {c : ℕ}
    (cov : covered m c a) {j : ℕ} (lo : 0 < j) (hi : j < 2*m) :
    (sums m a c).count (j:ℤ)=level c (padded m c a) j := by
  unfold level
  dsimp only
  by_cases parity : j%2=0
  · rw [if_pos parity,show (j:ℤ)=2*((j/2:ℕ):ℤ) by omega]
    exact even_level small cov (by omega) (by omega)
  · rw [if_neg parity,show (j:ℤ)=2*((j/2:ℕ):ℤ)+1 by omega]
    exact odd_level hm small cov (by omega)

end OddAdjacentLevels
