import OddAdjacentLevels

/-! A finite test for a symmetric core when consecutive lower multiplicities cover the shift. -/
namespace OddAdjacentFixed
open LiftCore LiftBags OddFixedPairs OddCutRows OddAdjacentLevels DyadicFixedCounts

theorem sum_bounds {m : ℤ} (hm : 1 ≤ m) {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m) (c : ℕ) :
    ∀ j∈sums m a c, 1 ≤ j ∧ j < 2*m := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hj
  have l := List.getElem_mem (List.lt_length_left_of_zipWith
    (show i < (List.zipWith (· + ·) (low m a c) (lag a c)).length from hi))
  have r := List.getElem_mem (List.lt_length_right_of_zipWith
    (show i < (List.zipWith (· + ·) (low m a c) (lag a c)).length from hi))
  have lo {j : ℤ} (h : j∈low m a c) : 1 ≤ j ∧ j ≤ m := by
    rcases List.mem_append.mp h with h|h
    · have := small j ((Multiset.mem_sort _).mp h)
      omega
    · rw [List.eq_of_mem_replicate h]
      exact ⟨hm,le_rfl⟩
  have sh {j : ℤ} (h : j∈lag a c) : 0 ≤ j ∧ j < m := by
    rcases List.mem_append.mp h with h|h
    · rw [List.eq_of_mem_replicate h]
      omega
    · have := small j ((Multiset.mem_sort _).mp h)
      omega
  have := lo l
  have := sh r
  simp only [sums,List.getElem_zipWith]
  omega

theorem core_iff {m : ℕ} (hm : 2 ≤ m) {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < (m:ℤ))
    {c : ℕ} (cov : covered m c a) :
    advance (2*(m:ℤ)) (halves m a (2*c) c)=halves m a (2*c) c ↔
    ∀ j : ℕ, 0 < j → j < 2*m → (halves m a (2*c) c).count (j:ℤ)=
      level c (padded m c a) j+level c (padded m c a) (2*m-j) := by
  let w := sums (m:ℤ) a c
  let B := 2*(m:ℤ)
  have counts (d : ℤ) : (advance B (halves m a (2*c) c)).count d=
      w.count d+w.count (B-d)+(c • ({B}:Bag)).count d := by
    dsimp only [B,w]
    rw [core_step (by omega) small c]
    simp only [Multiset.count_add,reflected,Multiset.coe_count]
  have inside (j : ℕ) (lo : 0 < j) (hi : j < 2*m) :
      (advance B (halves m a (2*c) c)).count (j:ℤ)=
      level c (padded m c a) j+level c (padded m c a) (2*m-j) := by
    have r := levels hm small cov (j:=2*m-j) (by omega) (by omega)
    rw [Nat.cast_sub hi.le,Nat.cast_mul,Nat.cast_ofNat] at r
    have neq : (j:ℤ)≠B := by dsimp [B]; omega
    rw [counts]
    simp only [w,levels hm small cov lo hi,r,B,Multiset.count_nsmul,Multiset.count_singleton,
      if_neg neq,mul_zero,add_zero]
  constructor
  · intro fixed j lo hi
    rw [← fixed]
    exact inside j lo hi
  · intro fold
    apply Multiset.ext.mpr
    intro d
    by_cases ok : 0 < d ∧ d < B
    · have lo : 0 < d.toNat := by omega
      have hi : d.toNat < 2*m := by dsimp [B] at ok; omega
      simpa only [Int.toNat_of_nonneg ok.1.le] using (inside _ lo hi).trans (fold _ lo hi).symm
    · have endpt (z : ℤ) (bad : ¬(0 < z ∧ z < B)) : w.count z=0 ∧ a.count z=0 := by
        constructor
        · apply List.count_eq_zero.mpr
          intro hz
          have h := sum_bounds (by omega) small c z hz
          exact bad ⟨by omega,h.2⟩
        · apply Multiset.count_eq_zero_of_notMem
          intro hz
          have h := small z hz
          apply bad
          dsimp [B]
          omega
      have opposite : ¬(0 < B-d ∧ B-d < B) := by omega
      have h := endpt d ok
      have g := endpt (B-d) opposite
      have nmid : d≠(m:ℤ) := by dsimp [B] at ok; omega
      rw [counts]
      simp only [halves,Multiset.count_add,reflected,h.1,g.1,h.2,g.2,Multiset.count_nsmul,
        Multiset.count_singleton,if_neg nmid,mul_zero,zero_add,add_zero,B]

end OddAdjacentFixed
