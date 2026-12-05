import HardNumbers

/-!
# A short strategy for every decimal input

Splitting in half at each stage gives a uniform logarithmic bound in the
number of digits. Every index of the least-hard-number sequence occurs, and
its values increase strictly.
-/

namespace DecimalCollapse

open OMA.S_oeis_a293929

theorem budget_mono {x j m : ℕ} (h : CollapsesWith x j) (hm : j ≤ m) :
    CollapsesWith x m := by
  obtain ⟨r,z,k,hx,hz,hs,hk⟩ := h
  exact ⟨r,z,k,hx,hz,hs,hk.trans hm⟩

theorem stop_at_digit {x : ℕ} (h : x < 10) (m : ℕ) : CollapsesWith x m :=
  ⟨0, fun _ => x, fun _ => 0, rfl, h, by simp, by simp⟩

theorem prepend {x y k m : ℕ} (h : Step x y k) (hy : CollapsesWith y m) :
    CollapsesWith x (k+m) := by
  obtain ⟨r,z,c,hz,ht,hs,hb⟩ := hy
  let z' : ℕ → ℕ := fun i => Nat.casesOn i x z
  let c' : ℕ → ℕ := fun i => Nat.casesOn i k c
  refine ⟨r+1, z', c', rfl, ht, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => simpa [z', c', hz] using h
    | succ i => exact hs i (by omega)
  · rw [Finset.sum_range_succ']
    change (∑ i ∈ Finset.range r, c i) + k ≤ k + m
    omega

theorem single_cut {x j : ℕ} (hj : 0 < j) (hx : 10^j ≤ x) :
    Step x (x / 10^j + x % 10^j) 1 := by
  let ds := Nat.digits 10 x
  have hlen : j < ds.length := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).mpr hx
  let lo := ds.take j
  let hi := ds.drop j
  have hlo : lo ≠ [] := by
    have : 0 < lo.length := by simp [lo, List.length_take]; omega
    exact List.ne_nil_of_length_pos this
  have hhi : hi ≠ [] := by
    have : 0 < hi.length := by simp [hi]; omega
    exact List.ne_nil_of_length_pos this
  refine ⟨by decide, [hi.reverse, lo.reverse], ?_, ?_, rfl, ?_⟩
  · change hi.reverse ++ (lo.reverse ++ []) = ds.reverse
    rw [List.append_nil, ← List.reverse_append, List.take_append_drop]
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simpa
  · simp [hi, lo, ds, Nat.self_div_pow_eq_ofDigits_drop j x (by decide : 2 ≤ 10),
      Nat.self_mod_pow_eq_ofDigits_take j x (by decide : 2 ≤ 10)]

private theorem cut_units_or_stop {x m : ℕ}
    (h : 10 ≤ x → CollapsesWith (x/10 + x%10) m) : CollapsesWith x (m+1) := by
  by_cases hx : 10 ≤ x
  · have hs : Step x (x/10+x%10) 1 := by
      simpa using single_cut (x := x) (j := 1) (by decide) (by simpa using hx)
    simpa [Nat.add_comm 1] using prepend hs (h hx)
  · exact stop_at_digit (by omega) _

private theorem small {x : ℕ} (hx : x < 1000) : CollapsesWith x 4 := by
  apply cut_units_or_stop
  intro _
  apply cut_units_or_stop
  intro _
  apply cut_units_or_stop
  intro _
  apply cut_units_or_stop
  intro _
  apply stop_at_digit
  omega

/-- An input with at most `2^t+2` digits needs at most `t+4` signs. -/
theorem balanced (t x : ℕ) (hx : x < 10^(2^t+2)) : CollapsesWith x (t+4) := by
  induction t generalizing x with
  | zero => exact small hx
  | succ t ih =>
    let j := 2^t+1
    let b := 10^j
    have hp : 0 < b := by exact pow_pos (by decide) _
    have hxx : x < b*b := by
      have he : 2^(t+1)+2 = j+j := by dsimp [j]; rw [pow_succ]; omega
      rw [he, pow_add] at hx
      exact hx
    have htarget : 10^(2^t+2) = b*10 := by exact pow_succ 10 j
    by_cases hb : b ≤ x
    · have hs := single_cut (x := x) (j := j) (Nat.succ_pos _) hb
      have hd : x/b < b := (Nat.div_lt_iff_lt_mul hp).mpr hxx
      have hm : x%b < b := Nat.mod_lt _ hp
      have hy : x/b + x%b < 10^(2^t+2) := by rw [htarget]; omega
      exact budget_mono (prepend hs (ih _ hy)) (by omega)
    · have hy : x < 10^(2^t+2) := by rw [htarget]; omega
      exact budget_mono (ih x hy) (by omega)

/-- The record-setting input has cost exactly its index. -/
theorem least_hard_attains (n : ℕ) : CollapsesWith (a n) n := by
  cases n with
  | zero =>
    have hz : a 0 = 0 := Nat.le_zero.mp <| Nat.sInf_le (s := {x : ℕ | ∀ m < 0, ¬ CollapsesWith x m})
      (show ∀ m < 0, ¬ CollapsesWith 0 m by simp)
    rw [hz]
    exact stop_at_digit (by decide) _
  | succ n =>
    let x := a (n+1)
    by_cases hx : x < 10
    · exact stop_at_digit hx _
    · let y := x/10+x%10
      have hy : y < x := by dsimp [y]; omega
      have he : ¬ (∀ m < n+1, ¬ CollapsesWith y m) := by
        intro h
        have ha : x ≤ y := Nat.sInf_le (s := {x : ℕ | ∀ m < n+1, ¬ CollapsesWith x m}) h
        omega
      push Not at he
      obtain ⟨j,hj,hc⟩ := he
      have hs : Step x y 1 := by
        simpa [y] using single_cut (x := x) (j := 1) (by decide) (by simpa using Nat.le_of_not_gt hx)
      exact budget_mono (prepend hs hc) (by omega)

theorem records_strictly_increase : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hmem := least_hard (n+1)
  have hle : a n ≤ a (n+1) :=
    Nat.sInf_le (s := {x : ℕ | ∀ m < n, ¬ CollapsesWith x m}) (fun m hm => hmem m (by omega))
  exact lt_of_le_of_ne hle (fun h => hmem n (by omega) (h ▸ least_hard_attains n))

end DecimalCollapse
