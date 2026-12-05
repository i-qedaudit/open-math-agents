import OccurrencePairs

/-! Initial segments of the ordered list of transpositions give the
common-arc count and the exact geometric band criterion. -/

namespace SlotRanks
open OccurrencePairs Finset
variable {n : ℕ} (p : Fin n → Fin n)

def opened (a : Fin n) := univ.filter (fun i => i < a ∧ i < p i)
def closed (b : Fin n) := univ.filter (fun i => p i ≤ b ∧ i < p i)
def downSteps (b : Fin n) := univ.filter (fun j => j ≤ b ∧ p j < j)

theorem fifo (inv : ∀ i, p (p i) = i) (avoid : avoids p) {i j : Fin n}
    (ij : i < j) (op : j < p j) : p i < p j := by
  have a : ¬ p j < p i := fun h => no_open_inversion p inv avoid ij op h
  have ne : p i ≠ p j := fun eq => ij.ne (by simpa only [inv] using congrArg p eq)
  exact lt_of_le_of_ne (le_of_not_gt a) ne

theorem down_card (inv : ∀ i, p (p i) = i) (b : Fin n) :
    (closed p b).card = (downSteps p b).card := by
  apply card_bij (fun i _ => p i)
  · intro i hi; simpa [closed,downSteps,inv] using hi
  · intro i _ j _ eq; simpa only [inv] using congrArg p eq
  · intro j hj; exact ⟨p j,by simpa [closed,downSteps,inv] using hj,inv j⟩

theorem nested (inv : ∀ i, p (p i) = i) (avoid : avoids p) (a b : Fin n) :
    opened p a ⊆ closed p b ∨ closed p b ⊆ opened p a := by
  classical
  by_cases h : opened p a ⊆ closed p b
  · exact Or.inl h
  · obtain ⟨i,hi,hbad⟩ := Finset.not_subset.mp h
    simp [opened] at hi
    simp [closed,hi.2] at hbad
    right; intro j hj
    simp [closed] at hj
    simp [opened,hj.2]
    by_contra hn
    have ij : i < j := lt_of_lt_of_le hi.1 (le_of_not_gt hn)
    exact (not_lt_of_ge (le_trans hj.1 hbad.le)) (fifo p inv avoid ij hj.2)

theorem left_difference {a b : Fin n} (ab : a < b) :
    leftArcs p a b = opened p a \ closed p b := by
  ext i
  simp [leftArcs,opened,closed]
  omega

theorem common_card (inv : ∀ i, p (p i) = i) (avoid : avoids p) {a b : Fin n} (ab : a < b) :
    (leftArcs p a b).card = (opened p a).card-(downSteps p b).card := by
  rw [left_difference p ab,← down_card p inv]
  rcases nested p inv avoid a b with h | h
  · rw [sdiff_eq_empty_iff_subset.mpr h,card_empty,Nat.sub_eq_zero_of_le (card_le_card h)]
  · exact card_sdiff_of_subset h

theorem double_band (a b u d ha hb : ℕ) (ab : a ≤ b)
    (hu : 2*u=a+ha) (hd : 2*d+hb=b) : 2*(u-d)=ha+hb-(b-a) := by omega

theorem bad_pair (a b u d ha hb : ℕ) (ab : a ≤ b) (hu : 2*u=a+ha) (hd : 2*d+hb=b) :
    d < u ↔ b-a < ha+hb := by omega

end SlotRanks
