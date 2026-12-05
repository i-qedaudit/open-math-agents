import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

namespace LateGrowing

def height (w : List ℤ) (j : ℕ) : ℤ := (w.take j).sum

def Weak (w : List ℤ) : Prop := ∀ j ≤ w.length, 0 ≤ height w j

def Strict (w : List ℤ) : Prop := ∀ j, 0 < j → j ≤ w.length → 0 < height w j

def Bottom (w : List ℤ) : Prop := ∀ j ≤ w.length, w.sum ≤ height w j

def LastMin (w : List ℤ) (k : ℕ) : Prop :=
  k ≤ w.length ∧ (∀ j ≤ w.length, height w k ≤ height w j) ∧
    ∀ j, k < j → j ≤ w.length → height w k < height w j

@[simp] theorem height_zero (w : List ℤ) : height w 0 = 0 := by simp [height]
@[simp] theorem height_length (w : List ℤ) : height w w.length = w.sum := by simp [height]

theorem height_left (p a : List ℤ) {j : ℕ} (h : j ≤ p.length) :
    height (p ++ a) j = height p j := by simp [height, List.take_append_of_le_length h]

theorem height_right (p a : List ℤ) (j : ℕ) :
    height (p ++ a) (p.length + j) = p.sum + height a j := by
  simp [height, List.take_length_add_append]

theorem exists_lastMin (w : List ℤ) : ∃ k, LastMin w k := by
  classical
  let r := Finset.range (w.length + 1)
  have hr : r.Nonempty := ⟨0, by simp [r]⟩
  obtain ⟨i, hi, hmin⟩ := r.exists_min_image (height w) hr
  let t := r.filter (fun j => height w j = height w i)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  let k := t.max' ht
  obtain ⟨hkr, hki⟩ := Finset.mem_filter.mp (show k ∈ t from t.max'_mem ht)
  have mem_r (j : ℕ) : j ∈ r ↔ j ≤ w.length := by simp [r]
  refine ⟨k, (mem_r k).mp hkr, ?_, ?_⟩
  · intro j hj
    rw [hki]
    exact hmin _ ((mem_r j).mpr hj)
  · intro j hkj hj
    rw [hki]
    apply lt_of_le_of_ne (hmin _ ((mem_r j).mpr hj))
    intro he
    have hjt : j ∈ t := Finset.mem_filter.mpr ⟨(mem_r j).mpr hj, he.symm⟩
    exact (Nat.not_le_of_gt hkj) (t.le_max' j hjt)

noncomputable def cut (w : List ℤ) : ℕ := (exists_lastMin w).choose

theorem cut_spec (w : List ℤ) : LastMin w (cut w) := (exists_lastMin w).choose_spec

theorem LastMin.unique {w : List ℤ} {k t : ℕ} (h : LastMin w k) (g : LastMin w t) :
    k = t := by
  rcases lt_trichotomy k t with hk | hk | hk
  · exact False.elim ((not_lt_of_ge (g.2.1 k h.1)) (h.2.2 t hk g.1))
  · exact hk
  · exact False.elim ((not_lt_of_ge (h.2.1 t g.1)) (g.2.2 k hk h.1))

theorem lastMin_append (p a : List ℤ) :
    LastMin (p ++ a) p.length ↔ Bottom p ∧ Strict a := by
  have hp : height (p ++ a) p.length = p.sum := by rw [height_left _ _ le_rfl, height_length]
  constructor
  · intro h
    constructor
    · intro j hj
      simpa [hp, height_left p a hj] using h.2.1 j (by simp; omega)
    · intro j hj hja
      have hh := h.2.2 (p.length+j) (by omega) (by simp; omega)
      rw [hp, height_right] at hh
      omega
  · rintro ⟨hb, hs⟩
    refine ⟨by simp, ?_, ?_⟩
    · intro j hj
      rw [hp]
      by_cases hl : j ≤ p.length
      · rw [height_left _ _ hl]
        exact hb j hl
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show p.length ≤ j by omega)
        subst j
        rw [height_right]
        simp only [List.length_append] at hj
        have := hs k (by omega) (by omega)
        omega
    · intro j hj hj'
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hj)
      subst j
      rw [hp, height_right]
      simp only [List.length_append] at hj'
      have := hs k (by omega) (by omega)
      omega

noncomputable def front (w : List ℤ) : List ℤ := w.take (cut w)
noncomputable def tail (w : List ℤ) : List ℤ := w.drop (cut w)

@[simp] theorem front_append_tail (w : List ℤ) : front w ++ tail w = w := List.take_append_drop ..

theorem pieces_spec (w : List ℤ) : Bottom (front w) ∧ Strict (tail w) := by
  apply (lastMin_append ..).mp
  have hl : (front w).length = cut w := by
    simp [front, Nat.min_eq_left (cut_spec w).1]
  rw [hl, front_append_tail]
  exact cut_spec w

theorem recover_pieces {p a : List ℤ} (hb : Bottom p) (hs : Strict a) :
    front (p ++ a) = p ∧ tail (p ++ a) = a := by
  have h := (cut_spec (p ++ a)).unique ((lastMin_append p a).mpr ⟨hb, hs⟩)
  simp [front, tail, h]

theorem Weak.left {p a : List ℤ} (h : Weak (p ++ a)) : Weak p := by
  intro j hj
  rw [← height_left p a hj]
  exact h j (by simp; omega)

theorem Weak.right_of_sum_zero {p a : List ℤ} (h : Weak (p ++ a)) (hz : p.sum = 0) :
    Weak a := by
  intro j hj
  simpa [height_right, hz] using h (p.length + j) (by simpa)

theorem Weak.append_of_sum_zero {p a : List ℤ} (hp : Weak p) (ha : Weak a) (hz : p.sum = 0) :
    Weak (p ++ a) := by
  intro j hj
  by_cases hl : j ≤ p.length
  · simpa [height_left p a hl] using hp j hl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show p.length ≤ j by omega)
    simpa [height_right, hz] using ha k (by simpa using hj)

theorem Weak.bottom_of_sum_zero {w : List ℤ} (h : Weak w) (hz : w.sum = 0) : Bottom w := by
  intro j hj
  simpa [hz] using h j hj

theorem Weak.front_zero {w : List ℤ} (h : Weak w) : (front w).sum = 0 := by
  have h' : Weak (front w ++ tail w) := by simpa
  have lower := h'.left (front w).length le_rfl
  have upper := (pieces_spec w).1 0 (Nat.zero_le _)
  simpa using le_antisymm (by simpa using upper) (by simpa using lower)

theorem Weak.bottom_right {a b : List ℤ} (h : Weak (a ++ b)) (hz : (a ++ b).sum = 0) :
    Bottom b := by
  intro j hj
  have t := h (a.length + j) (by simpa)
  rw [height_right] at t
  rw [List.sum_append] at hz
  omega

theorem Strict.weak {a : List ℤ} (h : Strict a) : Weak a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hp
  · simp
  · exact (h _ hp hj).le

theorem weak_rotation {a b : List ℤ} (ha : Strict a) (hb : Bottom b) (hz : a.sum + b.sum = 0) :
    Weak (a ++ b) := by
  intro j hj
  by_cases hl : j ≤ a.length
  · simpa [height_left a b hl] using ha.weak j hl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show a.length ≤ j by omega)
    rw [height_right]
    have := hb k (by simpa using hj)
    omega

theorem front_ne_nil {v : List ℤ} (hn : v ≠ []) (hz : v.sum = 0) : front v ≠ [] := by
  intro hf
  have ht : tail v = v := by simpa [hf] using front_append_tail v
  have hs := (pieces_spec v).2
  rw [ht] at hs
  have hp : 0 < v.length := List.length_pos_iff.mpr hn
  have ht' := hs v.length hp le_rfl
  simp [hz] at ht'

end LateGrowing
