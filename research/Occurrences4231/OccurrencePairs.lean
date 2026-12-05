import Mathlib

/-! Exact pattern multiplicity in a 4321-avoiding involution. Each choice
of its two middle entries leaves a Cartesian square of enclosing arcs. -/

namespace OccurrencePairs
open Finset
variable {n : ℕ} (p : Fin n → Fin n)

def avoids : Prop := ∀ i j k l, i < j → j < k → k < l →
  p l < p k → p k < p j → p j < p i → False

def kind (i : Fin n) : ℕ := if i < p i then 2 else if p i = i then 1 else 0

theorem no_open_inversion (inv : ∀ i, p (p i) = i) (avoid : avoids p)
    {i j : Fin n} (h : i < j) (hj : j < p j) (cross : p j < p i) : False :=
  avoid i j (p j) (p i) h hj cross (by simpa only [inv] using h)
    (by simpa only [inv] using hj) cross

theorem no_close_inversion (inv : ∀ i, p (p i) = i) (avoid : avoids p)
    {i j : Fin n} (h : i < j) (hi : p i < i) (cross : p j < p i) : False :=
  avoid (p j) (p i) i j cross hi h cross (by simpa only [inv] using hi)
    (by simpa only [inv] using h)

theorem descending_kinds (inv : ∀ i, p (p i) = i) (avoid : avoids p)
    {i j : Fin n} (ij : i < j) (desc : p j < p i) : kind p j < kind p i := by
  have h₁ : ¬ j < p j := fun h => no_open_inversion p inv avoid ij h desc
  have h₂ : ¬ p i < i := fun h => no_close_inversion p inv avoid ij h desc
  unfold kind
  split_ifs <;> omega

theorem fixed_middle (inv : ∀ i, p (p i) = i) (avoid : avoids p)
    {i j k : Fin n} (ij : i < j) (jk : j < k) (d₁ : p j < p i) (d₂ : p k < p j) : p j = j := by
  have a := descending_kinds p inv avoid ij d₁
  have b := descending_kinds p inv avoid jk d₂
  have c : kind p i ≤ 2 := by unfold kind; split_ifs <;> decide
  have d : kind p j = 1 := by omega
  unfold kind at d
  split_ifs at d <;> simp_all

def occurs (i a b j : Fin n) : Prop :=
  i < a ∧ a < b ∧ b < j ∧ p j < p a ∧ p a < p b ∧ p b < p i

theorem occurs_iff (inv : ∀ i, p (p i) = i) (avoid : avoids p) (i a b j : Fin n) :
    occurs p i a b j ↔ a < b ∧ p a=a ∧ p b=b ∧ i < a ∧ b < p i ∧ p j < a ∧ b < j := by
  constructor
  · rintro ⟨ia,ab,bj,ja,vab,bi⟩
    have ha := fixed_middle p inv avoid ia (lt_trans ab bj) (lt_trans vab bi) ja
    have hb := fixed_middle p inv avoid (lt_trans ia ab) bj bi (lt_trans ja vab)
    exact ⟨ab,ha,hb,ia,hb ▸ bi,ha ▸ ja,bj⟩
  · rintro ⟨ab,ha,hb,ia,bi,ja,bj⟩
    unfold occurs
    rw [ha,hb]
    exact ⟨ia,ab,bj,ja,ab,bi⟩

def leftArcs (a b : Fin n) := univ.filter (fun i => i < a ∧ b < p i)
def rightArcs (a b : Fin n) := univ.filter (fun j => p j < a ∧ b < j)
def endpoints (a b : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter (fun v => v.1 < a ∧ a < b ∧ b < v.2 ∧ p v.2 < p a ∧ p a < p b ∧ p b < p v.1)

theorem arc_cards (inv : ∀ i, p (p i) = i) (a b : Fin n) :
    (leftArcs p a b).card = (rightArcs p a b).card := by
  apply card_bij (fun i _ => p i)
  · intro i hi
    simpa [leftArcs,rightArcs,inv] using hi
  · intro i _ j _ eq
    simpa only [inv] using congrArg p eq
  · intro j hj
    exact ⟨p j,by simpa [leftArcs,rightArcs,inv] using hj,inv j⟩

theorem endpoint_product (inv : ∀ i, p (p i) = i) (avoid : avoids p)
    {a b : Fin n} (ab : a < b) (ha : p a=a) (hb : p b=b) :
    endpoints p a b = leftArcs p a b ×ˢ rightArcs p a b := by
  ext v
  change (_ ∈ univ.filter _) ↔ _
  simp only [mem_filter,mem_univ,true_and,mem_product,leftArcs,rightArcs]
  have h := occurs_iff p inv avoid v.1 a b v.2
  simpa only [occurs,ab,ha,hb,true_and,and_assoc] using h

theorem endpoint_square (inv : ∀ i, p (p i) = i) (avoid : avoids p)
    (a b : Fin n) : (endpoints p a b).card =
      if a < b ∧ p a=a ∧ p b=b then (leftArcs p a b).card^2 else 0 := by
  split_ifs with h
  · rw [endpoint_product p inv avoid h.1 h.2.1 h.2.2,card_product,← arc_cards p inv,pow_two]
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have o : occurs p v.1 a b v.2 := (mem_filter.mp hv).2
    obtain ⟨hab,ha,hb,_⟩ := (occurs_iff p inv avoid _ _ _ _).mp o
    exact h ⟨hab,ha,hb⟩

end OccurrencePairs
