import BlockWalks

namespace SignedReturns

open Equiv SignedBallot
open scoped BigOperators Classical

def exactEvent {N : ℕ} (r : ℕ) (y : Fin N → ℝ) : Prop := bridge y ∧ (returnTimes y).card = r

def firstEvent {N : ℕ} (r : ℕ) (k : Fin (N+1)) (y : Fin N → ℝ) : Prop :=
  exactEvent (r+1) y ∧ k ∈ returnTimes y ∧ ∀ j ∈ returnTimes y, k ≤ j

theorem signed_first_sum {N : ℕ} (x : Fin N → ℝ) (r : ℕ) :
    signedFor (exactEvent (r+1)) x = ∑ k, signedFor (firstEvent r k) x := by
  unfold signedFor
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let y := x ∘ σ
  by_cases h : exactEvent (r+1) y
  · have hn : (returnTimes y).Nonempty := Finset.card_pos.mp (h.2 ▸ Nat.succ_pos _)
    let k := (returnTimes y).min' hn
    have hk : firstEvent r k y := ⟨h, Finset.min'_mem _ _, fun j hj => Finset.min'_le _ j hj⟩
    have unique (j : Fin (N+1)) (hj : firstEvent r j y) : j=k := le_antisymm (hj.2.2 _ hk.2.1) (hk.2.2 _ hj.2.1)
    rw [Finset.sum_eq_single k]
    · rw [if_pos h, if_pos hk]
    · intro j _ hj
      exact if_neg (fun he => hj (unique j he))
    · simp
  · rw [if_neg h]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (fun he => h he.1)

theorem first_zero_impossible {N : ℕ} (y : Fin N → ℝ) (r : ℕ) : ¬firstEvent r 0 y := by
  intro h
  have hz := (Finset.mem_filter.mp h.2.1).2.1
  simp at hz

theorem firstBlock_legal {m n : ℕ} (hm : 0 < m) (y : Fin (m+n) → ℝ) (hp : primitive (firstBlock y : Fin m → ℝ)) :
    legal (firstBlock y : Fin m → ℝ) := by
  cases m with
  | zero => omega
  | succ m => exact ((one_return_iff _ hp.2).mpr hp.1).1

def afterEmb (m n : ℕ) : Fin (n+1) ↪ Fin (m+n+1) where
  toFun := lastTime m
  inj' := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem after_cut {m n : ℕ} {j : Fin (n+1)} (hj : 0 < j.val) :
    firstTime n (Fin.last m) < lastTime m j := by
  change m < m+j.val
  omega

/-- Every return after the first excursion is a return of the translated suffix. -/
theorem return_split {m n : ℕ} (hm : 0 < m) (y : Fin (m+n) → ℝ)
    (hp : primitive (firstBlock y : Fin m → ℝ)) :
    returnTimes y = insert (firstTime n (Fin.last m))
      ((returnTimes (lastBlock y : Fin n → ℝ)).map (afterEmb m n)) := by
  have mark : prefixSum y (firstTime n (Fin.last m)) = 0 := by rw [firstTime_prefix, prefix_full, hp.2]
  ext k
  rw [Finset.mem_insert, Finset.mem_map]
  constructor
  · intro hk
    obtain ⟨hkpos, hkzero⟩ := (Finset.mem_filter.mp hk).2
    rcases lt_trichotomy k.val m with hlt | he | hgt
    · let a : Fin m := ⟨k.val, hlt⟩
      have ha : k = firstTime n a.castSucc := Fin.ext rfl
      have hstrict := hp.1 a hkpos
      rw [ha, firstTime_prefix] at hkzero
      exact (hstrict.ne hkzero).elim
    · exact Or.inl (Fin.ext he)
    · let b : Fin (n+1) := ⟨k.val-m, by omega⟩
      have hb : lastTime m b = k := by apply Fin.ext; change m+(k.val-m)=k.val; omega
      refine Or.inr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hb⟩
      · change 0 < k.val-m
        omega
      · rwa [← hb, lastTime_prefix, hp.2, zero_add] at hkzero
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, mark⟩
    · obtain ⟨hjpos, hjzero⟩ := (Finset.mem_filter.mp hj).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · change 0 < m+j.val
        omega
      · change prefixSum y (lastTime m j)=0
        rw [lastTime_prefix, hp.2, zero_add, hjzero]

theorem return_split_card {m n : ℕ} (hm : 0 < m) (y : Fin (m+n) → ℝ)
    (hp : primitive (firstBlock y : Fin m → ℝ)) :
    (returnTimes y).card = (returnTimes (lastBlock y : Fin n → ℝ)).card+1 := by
  have hnot : firstTime n (Fin.last m) ∉ (returnTimes (lastBlock y : Fin n → ℝ)).map (afterEmb m n) := by
    intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_map.mp h
    exact (after_cut (m := m) (Finset.mem_filter.mp hj).2.1).ne he.symm
  rw [return_split hm y hp, Finset.card_insert_of_notMem hnot, Finset.card_map]

theorem first_event_blocks {m n : ℕ} (hm : 0 < m) (y : Fin (m+n) → ℝ) (r : ℕ) :
    firstEvent r (firstTime n (Fin.last m)) y ↔
      primitive (firstBlock y : Fin m → ℝ) ∧ exactEvent r (lastBlock y : Fin n → ℝ) := by
  let k := firstTime n (Fin.last m)
  constructor
  · rintro ⟨⟨hy, hc⟩, hk, hmin⟩
    have he := (Finset.mem_filter.mp hk).2.2
    obtain ⟨hl, hr⟩ := (bridge_pin_iff y).mp ⟨hy,he⟩
    have hp : primitive (firstBlock y : Fin m → ℝ) := by
      refine ⟨?_, hl.2⟩
      intro j hj
      apply lt_of_le_of_ne (hl.1 j.castSucc)
      intro hzero
      have hj' : firstTime n j.castSucc ∈ returnTimes y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, (firstTime_prefix y j.castSucc).trans hzero⟩
      exact (Nat.not_le_of_gt j.isLt) (hmin _ hj')
    exact ⟨hp, hr, Nat.succ.inj ((return_split_card hm y hp).symm.trans hc)⟩
  · rintro ⟨hp, hr, hc⟩
    have hb := (bridge_pin_iff y).mpr ⟨⟨firstBlock_legal hm y hp, hp.2⟩, hr⟩
    refine ⟨⟨hb.1, by rw [return_split_card hm y hp, hc]⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hb.2⟩
    · intro j hj
      rw [return_split hm y hp, Finset.mem_insert, Finset.mem_map] at hj
      rcases hj with rfl | ⟨a, ha, rfl⟩
      · exact le_rfl
      · exact (after_cut (m := m) (Finset.mem_filter.mp ha).2.1).le

end SignedReturns
