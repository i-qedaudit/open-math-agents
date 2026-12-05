import Mathlib

/-! The Vandermonde product, with adjacent factors removed, on a word. -/

namespace Wronskian
open Finset

variable {K : Type*} [CommRing K]

def differences (x : K) (w : List K) : K := (w.map (fun y => y-x)).prod

@[simp] theorem differences_nil (x : K) : differences x [] = 1 := rfl
@[simp] theorem differences_cons (x y : K) (w : List K) :
    differences x (y :: w) = (y-x)*differences x w := rfl

theorem differences_ne_zero [IsDomain K] (x : K) (w : List K) :
    differences x w ≠ 0 ↔ x ∉ w := by
  induction w with
  | nil => simp
  | cons y w ih => simp [ih, sub_ne_zero, ne_comm]

def vand : List K → K
  | [] => 1
  | x :: w => differences x w * vand w

def far : List K → K
  | [] => 1
  | x :: w => differences x w.tail * far w

def gapsFrom (x : K) : List K → K
  | [] => 1
  | y :: w => (y-x)*gapsFrom y w

def gaps : List K → K
  | [] => 1
  | x :: w => gapsFrom x w

def doubled {α : Type*} : List α → List α
  | [] => []
  | x :: w => x :: x :: doubled w

@[simp] theorem doubled_length {α : Type*} (w : List α) : (doubled w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [doubled, ih]; omega

theorem doubled_injective {α : Type*} : Function.Injective (doubled (α := α)) := by
  intro u
  induction u with
  | nil => intro v h; cases v <;> simp_all [doubled]
  | cons x u ih =>
    intro v h
    cases v with
    | nil => simp [doubled] at h
    | cons y v =>
      simp only [doubled, List.cons.injEq] at h
      rw [h.1, ih h.2.2]

theorem differences_doubled (x : K) (w : List K) :
    differences x (doubled w) = differences x w ^ 2 := by
  induction w with
  | nil => simp [doubled]
  | cons y w ih => simp only [doubled, differences_cons, ih]; ring

theorem vand_split (w : List K) : vand w = gaps w * far w := by
  induction w with
  | nil => simp [vand, gaps, far]
  | cons x w ih =>
    cases w with
    | nil => simp [vand, gaps, gapsFrom, far]
    | cons y w =>
      change differences x (y :: w) * vand (y :: w) = ((y-x)*gapsFrom y w) *
        (differences x w * far (y :: w))
      rw [differences_cons, ih]
      change _ * (gapsFrom y w * _) = _
      ring

theorem far_doubled (w : List K) : far (doubled w) * gaps w = vand w ^ 4 := by
  induction w with
  | nil => simp [doubled, far, gaps, vand]
  | cons x w ih =>
    cases w with
    | nil => simp [doubled, far, gaps, gapsFrom, vand]
    | cons y w =>
      change (differences x (doubled (y :: w)) *
        (differences x (y :: doubled w) * far (doubled (y :: w)))) *
        ((y-x)*gapsFrom y w) = (differences x (y :: w) * vand (y :: w))^4
      simp only [differences_doubled, differences_cons]
      change far (doubled (y :: w)) * gapsFrom y w = vand (y :: w) ^ 4 at ih
      linear_combination ((y-x)*differences x w)^4 * ih

theorem gaps_ne_zero [IsDomain K] (w : List K) (h : w.Nodup) : gaps w ≠ 0 := by
  induction w with
  | nil => simp [gaps]
  | cons x w ih =>
    cases w with
    | nil => simp [gaps, gapsFrom]
    | cons y w =>
      obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
      exact mul_ne_zero (sub_ne_zero.mpr fun he => hx (by simp [he])) (ih ht)

theorem far_tail [IsDomain K] {x : K} {w : List K} (hf : far (x :: w) ≠ 0) : far w ≠ 0 :=
  (mul_ne_zero_iff.mp hf).2

theorem far_excludes [IsDomain K] {x : K} {w : List K} (hf : far (x :: w) ≠ 0) : x ∉ w.tail :=
  (differences_ne_zero _ _).mp (mul_ne_zero_iff.mp hf).1

variable [DecidableEq K]

theorem word_capacity [IsDomain K] (s : Finset K) (w : List K) (inside : ∀ y ∈ w, y ∈ s)
    (hf : far w ≠ 0) : w.length ≤ 2*s.card := by
  induction w using List.twoStepInduction generalizing s with
  | nil => simp
  | singleton x => have hx := inside x (by simp); have := card_pos.mpr ⟨x,hx⟩; simp; omega
  | cons_cons x y w ihShort ihLong =>
    have hx := inside x (by simp)
    have he : x ∉ w := far_excludes hf
    have ht : ∀ z ∈ w, z ∈ s.erase x := by
      intro z hz
      exact mem_erase.mpr ⟨fun h => he (h ▸ hz), inside z (by simp [hz])⟩
    have hc := card_erase_of_mem hx
    have hp := card_pos.mpr ⟨x,hx⟩
    by_cases hxy : y=x
    · have hb := ihShort (s.erase x) ht (far_tail (far_tail hf))
      simp only [List.length_cons]; omega
    · have hall : ∀ z ∈ y::w, z ∈ s.erase x := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact mem_erase.mpr ⟨hxy,inside _ (by simp)⟩
        · exact ht _ hz
      have hb := ihLong y (s.erase x) hall (far_tail hf)
      simp only [List.length_cons] at hb ⊢
      omega

theorem saturated_word [IsDomain K] (s : Finset K) (w : List K) (inside : ∀ y ∈ w, y ∈ s)
    (hf : far w ≠ 0) (hlen : w.length = 2*s.card) :
    ∃ u, w = doubled u ∧ u.Nodup ∧ u.toFinset = s := by
  induction w using List.twoStepInduction generalizing s with
  | nil =>
    refine ⟨[], rfl, by simp, ?_⟩
    have : s.card = 0 := by simpa using hlen
    simpa using (card_eq_zero.mp this).symm
  | singleton x => simp only [List.length_singleton] at hlen; omega
  | cons_cons x y w ih _ =>
    have hx := inside x (by simp)
    have he : x ∉ w := far_excludes hf
    have ht : ∀ z ∈ w, z ∈ s.erase x := by
      intro z hz
      exact mem_erase.mpr ⟨fun h => he (h ▸ hz), inside z (by simp [hz])⟩
    have hc := card_erase_of_mem hx
    have hp := card_pos.mpr ⟨x,hx⟩
    have hy : y=x := by
      by_contra hn
      have hall : ∀ z ∈ y::w, z ∈ s.erase x := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact mem_erase.mpr ⟨hn,inside _ (by simp)⟩
        · exact ht _ hz
      have hb := word_capacity _ _ hall (far_tail hf)
      simp only [List.length_cons] at hlen hb
      omega
    subst y
    obtain ⟨u,rfl,hu,hs⟩ := ih (s.erase x) ht (far_tail (far_tail hf))
      (by simp only [List.length_cons] at hlen; omega)
    refine ⟨x::u,rfl,List.nodup_cons.mpr ⟨?_,hu⟩,?_⟩
    · intro h
      have hm : x ∈ u.toFinset := List.mem_toFinset.mpr h
      simp [hs] at hm
    · simp [hs, insert_erase hx]

end Wronskian
