import SixRules

namespace SixDynamics
open SixCertificate

private theorem correction_offsets (b a : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) (ha : a ≤ 5) :
    (corrections b a 4-corrections b a 1,corrections b a 3-corrections b a 2) ∈ offsets := by
  interval_cases a <;> interval_cases b <;> decide

private theorem image_offsets (p : Point) (m : List Row) (w : Row) (b a : ℕ) (t : State)
    (hb : 1 ≤ b) (hba : b ≤ a) (ha : a ≤ 5) (h : resolve p (imageFor m w b a)=some t) :
    t.1 ∈ offsets := by
  simp only [imageFor,resolve,Option.some.injEq] at h
  subst t
  exact correction_offsets b a hb hba ha

private theorem high_offsets (p : Point) (m : List Row) (w : Row) (lo : ℕ)
    (js : List ℕ) (t : State) (hl : lo ≤ 4) (hj : ∀ k∈js, k ≤ 4)
    (h : resolve p (findHigh m w lo js)=some t) : t.1∈offsets := by
  induction js with
  | nil => exact image_offsets p m w _ _ t (by omega) (by omega) (by omega) h
  | cons j js ih =>
    have jle := hj j (by simp)
    by_cases low : j ≤ lo
    · simp only [findHigh,if_pos low] at h
      exact image_offsets p m w _ _ t (by omega) (by omega) (by omega) h
    · simp only [findHigh,if_neg low,resolve] at h
      split at h
      · exact image_offsets p m w _ _ t (by omega) (by omega) (by omega) h
      · exact ih (fun k hk => hj k (by simp [hk])) h

private theorem low_offsets (p : Point) (m : List Row) (w : Row) (js : List ℕ)
    (t : State) (hj : ∀ k∈js, k ≤ 4) (h : resolve p (findLow m w js)=some t) : t.1∈offsets := by
  induction js with
  | nil => simp [findLow,resolve] at h
  | cons j js ih =>
    simp only [findLow,resolve] at h
    split at h
    · exact high_offsets p m w j [4,3,2,1,0] t (hj j (by simp)) (by decide) h
    · exact ih (fun k hk => hj k (by simp [hk])) h

private theorem pair_offsets (p : Point) (h : List Row) (w : Row) (fuel i j : ℕ)
    (l r : Row) (m : List Row) (t : State)
    (hs : resolve p (pairRuns h w fuel i j l r m)=some t) : t.1∈offsets := by
  induction fuel generalizing i j l r m with
  | zero => exact low_offsets p m w [0,1,2,3,4] t (by decide) hs
  | succ k ih =>
    simp only [pairRuns,resolve] at hs
    split at hs <;> exact ih _ _ _ _ _ hs

theorem next_offsets (s t : State) (h : next s=some t) : t.1∈offsets :=
  pair_offsets _ _ _ 5 0 5 _ _ _ t h

def Valid (s : State) : Prop := Holds s.2 (hist s.1 vars)
theorem coordinates_of_valid {s : State} (h : Valid s) : Holds s.2 initialRows := by
  simp [Valid,Holds,hist] at h
  simp [Holds,initialRows]
  tauto

theorem constant_max (f : ℕ → ℤ) (n : ℕ) (hn : 0<n) (cycle : Function.Periodic f n)
    (step : ∀ i, f (i+1)  ≤  max 1 (f i)) (i : ℕ) :
    max 1 (f i)=max 1 (f 0) := by
  let g (i : ℕ) := max 1 (f i)
  have anti : Antitone g := antitone_nat_of_succ_le (fun j => max_le (le_max_left 1 _) (step j))
  have per : Function.Periodic g n := fun j => by simp [g,cycle j]
  change g i=g 0
  apply le_antisymm (anti (Nat.zero_le i))
  calc g 0 = g (i*n) := (per.nat_mul_eq i).symm
       _  ≤  g i := anti (Nat.le_mul_of_pos_right i hn)

theorem cycle_from_descent
    (escape : ∀ (s : State) (high : Bool), s.1∈offsets → Valid s →
      0  ≤  (bound high).eval s.2 → ¬ BadPath high s.2 13 s)
    (nonincrease : ∀ (s t : State), s.1∈offsets → Valid s → next s=some t → t.2.q ≤ max 1 s.2.q)
    (closed : ∀ (s t : State), s.1∈offsets → Valid s → Listed s → next s=some t → Listed t)
    (o : ℕ→State) (n : ℕ) (hn : 0<n) (per : Function.Periodic o n)
    (val : ∀ i, Valid (o i)) (nx : ∀ i, next (o i)=some (o (i+1))) : ∀ i, Listed (o i) := by
  have mode (i : ℕ) : (o i).1∈offsets := by
    rw [← per i]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hk]
    exact next_offsets _ _ (nx (i+k))
  have qper : Function.Periodic (fun i => (o i).2.q) n := fun i => by simp [per i]
  have flat := constant_max (fun i => (o i).2.q) n hn qper
    (fun i => nonincrease _ _ (mode i) (val i) (nx i))
  obtain ⟨m,_,minz⟩ := (Finset.range n).exists_min_image (fun i => (o i).2.z)
    ⟨0,Finset.mem_range.mpr hn⟩
  have floorZ (i : ℕ) : (o m).2.z ≤ (o i).2.z := by
    rw [← per.map_mod_nat i]
    exact minz _ (Finset.mem_range.mpr (Nat.mod_lt _ hn))
  let high := decide (2 ≤ (o m).2.q)
  have boundOk : 0 ≤ (bound high).eval (o m).2 := by
    by_cases b : 2 ≤ (o m).2.q <;> simp [bound,high,b]; omega
  have allowed (i : ℕ) : admissible high (o m).2 (o i) := by
    refine ⟨floorZ i,?_⟩
    intro hh
    have hq : 2 ≤ (o m).2.q := of_decide_eq_true hh
    have hm := flat m
    have hi := flat i
    omega
  have existsListed : ∃ j, Listed (o j) := by
    by_contra! missing
    have path (k j : ℕ) : BadPath high (o m).2 k (o j) := by
      induction k generalizing j with
      | zero => exact missing j
      | succ k ih => exact ⟨missing j,o (j+1),nx j,allowed _,ih (j+1)⟩
    exact escape (o m) high (mode m) (val m) boundOk (path 13 m)
  obtain ⟨j,hj⟩ := existsListed
  have allAfter (k : ℕ) : Listed (o (j+k)) := by
    induction k with
    | zero => simpa using hj
    | succ k ih => exact closed _ _ (mode _) (val _) ih (nx (j+k))
  intro i
  have le : j ≤ i+j*n := by have h := Nat.le_mul_of_pos_right j hn; omega
  have later := allAfter (i+j*n-j)
  have recur : o (i+j*n)=o i := by simpa using (per.nat_mul j i)
  rw [show j+(i+j*n-j)=i+j*n by omega,recur] at later
  exact later

end SixDynamics
