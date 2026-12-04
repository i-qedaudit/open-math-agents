import XorWalk

/-! Exact departure counts on every return to the origin. -/
namespace XorReturns
open XorFlags XorWalk Finset

/-- Total edge count in the finite graph with the prescribed capacities. -/
def stamp (k : ℕ) := ∑ x ∈ flag k k, cap k x

/-- Bounds, flow conservation and total departures for the initial t steps of the walk. -/
structure Good (k t : ℕ) : Prop where
  bound : ∀ x, count t x ≤ cap k x
  flow : ∀ x, count t x + mark (value t) x = mark 0 x + (used k (count t) x).card
  mass : ∑ x ∈ flag k k, count t x = t

theorem good_zero (k : ℕ) : Good k 0 := by
  refine ⟨fun _ => Nat.zero_le _, fun x => ?_, by simp [count, walk]⟩
  simp [used, count, walk, value]

theorem full_root {k t : ℕ} (g : Good k t) (full : count t (value t) = cap k (value t)) : value t = 0 := by
  by_contra ne
  have h := g.flow (value t)
  have le := card_le_card (used_subset (x := value t) g.bound)
  change _ ≤ cap k (value t) at le
  rw [show mark (value t) (value t) = 1 by simp [mark], show mark 0 (value t) = 0 by simp [mark, Ne.symm ne], zero_add, full] at h
  exact (Nat.not_succ_le_self _) (h.le.trans le)

/-- At an exhausted zero, induction up the last-edge paths accounts for every departure. -/
theorem fill_all {k t : ℕ} (g : Good k t) (zero : value t = 0) (stop : count t 0 = k) :
    ∀ x, count t x = cap k x := by
  have claim (n : ℕ) : ∀ x, k - cap k x = n → count t x = cap k x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x r
      by_cases xz : x = 0
      · simpa [xz, cap_zero] using stop
      have bd := g.bound x
      by_cases nil : cap k x = 0
      · omega
      let j := cap k x - 1
      let y := x ^^^ j
      have par : count t y = cap k y := by
        rcases parent xz (by omega : 0 < cap k x) with endpt|higher
        · change y = 0 at endpt
          rw [endpt, stop, cap_zero]
        · exact ih (k - cap k y) (by have := cap_le k y; change cap k x < cap k y at higher; omega) y rfl
      have fl := g.flow y
      rw [zero, par] at fl
      have eq : used k (count t) y = labels k y :=
        eq_of_subset_of_card_le (used_subset g.bound) (by change cap k y ≤ _; omega)
      have can : j < cap k x := by dsimp [j]; omega
      have lab : j ∈ labels k y := mem_labels.mpr (lt_cap.mp ((edge_reverse k x j).mpr can))
      rw [← eq, mem_used] at lab
      have inc := lab.2
      rw [show y ^^^ j = x by dsimp [y]; exact cancel _ _] at inc
      dsimp [j] at inc
      omega
  exact fun x => claim _ x rfl

theorem current_free {k t : ℕ} (g : Good k t) (early : t < stamp k) :
    count t (value t) < cap k (value t) := by
  have b := g.bound (value t)
  by_contra! no
  have eq := b.antisymm no
  have z := full_root g eq
  rw [z, cap_zero] at eq
  have m := g.mass
  simp_rw [fill_all g z eq] at m
  exact (Nat.ne_of_lt early) m.symm

theorem advance {k t : ℕ} (g : Good k t) (free : count t (value t) < cap k (value t)) : Good k (t + 1) := by
  have p : value t ∈ flag k k := cap_in_flag (by omega : 0 < cap k (value t))
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · rw [count_succ, mark]
    split
    · rename_i eq; rw [← eq]; omega
    · simpa using g.bound x
  · have f := g.flow x
    have u := used_step (lt_of_lt_of_le free (cap_le k _)) x
    change count t x + mark (value t) x + mark (value t ^^^ count t (value t)) x =
      mark 0 x + (used k (bump (count t) (value t)) x).card
    omega
  · simp only [count_succ, sum_add_distrib, g.mass]
    have s : ∑ x ∈ flag k k, mark (value t) x = 1 := by simp [mark, p]
    rw [s]

theorem good {k t : ℕ} (ht : t ≤ stamp k) : Good k t := by
  induction t with
  | zero => exact good_zero k
  | succ t ih =>
    have g := ih (Nat.le_of_succ_le ht)
    exact advance g (current_free g (by omega))

/-- At the predicted time the actual walk is back at zero with exactly the prescribed counts. -/
theorem terminal (k : ℕ) : value (stamp k) = 0 ∧ ∀ x, count (stamp k) x = cap k x := by
  have g := good (k := k) le_rfl
  have eq (x : ℕ) : count (stamp k) x = cap k x := by
    by_cases hx : x ∈ flag k k
    · by_contra ne
      have lt := lt_of_le_of_ne (g.bound x) ne
      have h := sum_lt_sum (fun i _ => g.bound i) ⟨x, hx, lt⟩
      rw [g.mass] at h
      exact (Nat.lt_irrefl (stamp k)) h
    · have z : cap k x = 0 := by by_contra! p; exact hx (cap_in_flag (by omega))
      have := g.bound x
      omega
  exact ⟨full_root g (eq _), eq⟩

theorem return_visit (k : ℕ) : AtVisit 0 k (stamp k) :=
  ⟨(terminal k).1, ((terminal k).2 0).trans (cap_zero _)⟩

theorem rank_sum (k : ℕ) : stamp k = ∑ j ∈ range k, (flag k (k - j)).card := by
  simp only [stamp, cap, labels, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  have sub := increasing k (Nat.sub_le k j)
  simp only [active, h, true_and, ← card_filter]
  have eq : (flag k k).filter (fun x => x ∈ flag k (k - j)) = flag k (k - j) := by
    ext x
    exact ⟨fun p => (mem_filter.mp p).2, fun p => mem_filter.mpr ⟨sub p, p⟩⟩
  rw [eq]

end XorReturns
