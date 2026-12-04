import XorReturns

/-! Zero reaches every new visit count first. The departure labels are A336033. -/
namespace XorDominance
open XorFlags XorWalk XorReturns Finset

theorem count_at_origin (n x : ℕ) : count n x ≤ count n 0 := by
  let k := count n 0
  have z := terminal k
  have hi : n ≤ stamp k := by
    by_contra! lt
    have h := count_mono 0 (show stamp k + 1 ≤ n by omega)
    change count (stamp k + 1) 0 ≤ k at h
    rw [count_succ, z.1, z.2, cap_zero] at h
    simp [mark] at h
  exact ((count_mono x hi).trans_eq (z.2 x)).trans (cap_le _ _)

theorem strict_first (k x : ℕ) (nx : x ≠ 0) :
    count (stamp k + 1) 0 = k + 1 ∧ count (stamp k + 1) x < k + 1 := by
  obtain ⟨z, c⟩ := terminal k
  simpa [count_succ, z, c, cap_zero, mark, Ne.symm nx] using Nat.lt_succ_of_le (cap_le k x)

def label (t : ℕ) := count t (value t)

theorem record (k : ℕ) : label (stamp k) = k ∧ ∀ t, t < stamp k → label t < k := by
  obtain ⟨z, c⟩ := terminal k
  refine ⟨by simp only [label, z, c, cap_zero], fun t lt => ?_⟩
  exact (current_free (good lt.le) lt).trans_le (cap_le k _)

def segment (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => segment u r ^^^ label (u + r)

theorem telescope (u r : ℕ) : segment u r = value u ^^^ value (u + r) := by
  induction r with
  | zero => simp [segment]
  | succ r ih => rw [segment, ih, ← Nat.add_assoc, next, Nat.xor_assoc]; rfl

theorem label_intervals (t : ℕ) : label t = ((range t).filter (fun u => segment u (t - u) = 0)).card := by
  have ht (u : ℕ) (hu : u ∈ range t) : segment u (t - u) = 0 ↔ value u = value t := by
    rw [telescope, show u + (t - u) = t by have := mem_range.mp hu; omega]
    exact ⟨fun h => by have e := congrArg (· ^^^ value t) h; simpa only [cancel, Nat.zero_xor] using e,
      fun h => by rw [h, Nat.xor_self]⟩
  rw [filter_congr ht]
  have all (n x : ℕ) : count n x = ((range n).filter (fun u => value u = x)).card := by
    induction n with
    | zero => simp [count, walk]
    | succ n ih =>
      rw [count_succ, ih, range_add_one, filter_insert]
      by_cases e : value n = x <;> simp [mark, e, Finset.mem_filter]
  exact all t (value t)

end XorDominance
