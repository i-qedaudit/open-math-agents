import Mathlib

/-! Pairing terms in a binary relation invariant under reflection. -/

namespace YoungPairing

variable {A : Type*} [DecidableEq A]

inductive Pairable (σ : A → A) : Multiset A → Prop
  | empty : Pairable σ 0
  | pair {a b : A} {t : Multiset A} (hab : b = a ∨ b = σ a)
      (ht : Pairable σ t) : Pairable σ (a ::ₘ b ::ₘ t)

def balanced (σ : A → A) (t : Multiset A) : Prop :=
  ∀ x, σ x ≠ x → (t.count x + t.count (σ x)) % 2 = 0

theorem remove_pair {σ : A → A} (hi : Function.Involutive σ) {a b : A}
    {t : Multiset A} (hab : b = a ∨ b = σ a)
    (ht : balanced σ (a ::ₘ b ::ₘ t)) : balanced σ t := by
  intro x hnx
  have h := ht x hnx
  rcases hab with rfl | rfl
  · simp only [Multiset.count_cons] at h
    split_ifs at h <;> omega
  · have h₁ : σ x = σ a ↔ x = a := hi.injective.eq_iff
    have h₂ : σ x = a ↔ x = σ a := ⟨fun z => by rw [← z, hi], fun z => by rw [z, hi]⟩
    simp only [Multiset.count_cons, h₁, h₂] at h
    split_ifs at h <;> omega

theorem exists_pair {σ : A → A} (hu : ∀ a b, σ a = a → σ b = b → a = b)
    (t : Multiset A) (he : t.card % 2 = 0) (hn : t ≠ 0) (ht : balanced σ t) :
    ∃ a b rest, t = a ::ₘ b ::ₘ rest ∧ (b = a ∨ b = σ a) := by
  classical
  by_cases hx : ∃ a ∈ t, σ a ≠ a
  · obtain ⟨a, ha, hna⟩ := hx
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem ha
    have hm : a ∈ u ∨ σ a ∈ u := by
      by_contra! h
      have hzero := ht a hna
      simp [hna, Multiset.count_eq_zero.mpr h.1,
        Multiset.count_eq_zero.mpr h.2] at hzero
    rcases hm with ha | hb
    · obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem ha
      exact ⟨a,a,v,rfl,Or.inl rfl⟩
    · obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hb
      exact ⟨a,σ a,v,rfl,Or.inr rfl⟩
  · push Not at hx
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hn
    obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem ha
    have hne : u ≠ 0 := by
      rintro rfl
      simp at he
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hb
    exact ⟨a,b,v,rfl, Or.inl (hu b a (hx b (by simp)) (hx a (by simp)))⟩

theorem perfect_matching {σ : A → A} (hi : Function.Involutive σ)
    (hu : ∀ a b, σ a = a → σ b = b → a = b) (t : Multiset A)
    (he : t.card % 2 = 0) (ht : balanced σ t) : Pairable σ t := by
  suffices hh : ∀ k (m : Multiset A), m.card = k → m.card % 2 = 0 →
      balanced σ m → Pairable σ m by exact hh t.card t rfl he ht
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m hcard hm hb
    by_cases hz : m = 0
    · rw [hz]
      exact .empty
    obtain ⟨a,b,rest,rfl,hab⟩ := exists_pair hu m hm hz hb
    have hc : rest.card + 2 = k := by simpa [Nat.add_assoc] using hcard
    exact .pair hab (ih rest.card (by omega) rest rfl
      (by simp only [Multiset.card_cons] at hm; omega) (remove_pair hi hab hb))

theorem reflection_unique {G : Type*} [AddCommGroup G] (s : G)
    (h₂ : Function.Injective (fun x : G => x+x)) (a b : G)
    (ha : s-a=a) (hb : s-b=b) : a=b := by
  apply h₂
  have ha' : s = a+a := sub_eq_iff_eq_add.mp ha
  have hb' : s = b+b := sub_eq_iff_eq_add.mp hb
  exact ha'.symm.trans hb'

theorem parity_from_mirrored_coefficients {σ : A → A} (m : Multiset A)
    (h : ∀ x, (m.count x : ZMod 2) + (m.count (σ x) : ZMod 2) = 0) :
    balanced σ m := by
  intro x _
  apply Nat.mod_eq_zero_of_dvd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add] using h x

end YoungPairing
