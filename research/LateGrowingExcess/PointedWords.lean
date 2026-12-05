import PrefixMinimum
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Dedup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace LateGrowing

def Covers (A : Finset ℤ) (w : List ℤ) : Prop := w.Nodup ∧ w.toFinset = A

theorem Covers.perm {A : Finset ℤ} {w x : List ℤ} (h : Covers A w) (p : w.Perm x) :
    Covers A x := by
  refine ⟨p.nodup h.1, ?_⟩
  rw [← h.2]
  ext i
  simpa using (p.mem_iff (a := i)).symm

def Marked (A : Finset ℤ) (x : List ℤ × List ℤ) : Prop :=
  Covers A (x.1 ++ x.2) ∧ Weak (x.1 ++ x.2) ∧ (x.1 ++ x.2).sum = 0 ∧ x.2 ≠ []

def Rooted (A : Finset ℤ) (x : List ℤ × List ℤ) : Prop :=
  Covers A (x.1 ++ x.2) ∧ Weak x.1 ∧ x.1.sum = 0 ∧ x.2.sum = 0 ∧ x.2 ≠ []

noncomputable def release (l b : List ℤ) : List ℤ × List ℤ := (front l, b ++ tail l)
noncomputable def insertRoot (u v : List ℤ) : List ℤ × List ℤ := (u ++ tail v, front v)

theorem marked_cut {A : Finset ℤ} {l b : List ℤ} (h : Marked A (l, b)) :
    Weak (front l) ∧ (front l).sum = 0 ∧ Bottom b ∧ (b ++ tail l).sum = 0 := by
  obtain ⟨_, hw, hz, _⟩ := h
  change Weak (l ++ b) at hw
  change (l ++ b).sum = 0 at hz
  have hl := hw.left
  have hu : Weak (front l ++ tail l) := by simpa using hl
  have h0 := hl.front_zero
  have hall : Weak (front l ++ (tail l ++ b)) := by simpa only [← List.append_assoc, front_append_tail] using hw
  have hsum : (tail l ++ b).sum = 0 := by
    have := congrArg List.sum (front_append_tail l)
    simp only [List.sum_append] at hz this ⊢
    omega
  exact ⟨hu.left, h0, (hall.right_of_sum_zero h0).bottom_right hsum, by
    simpa [List.sum_append, add_comm] using hsum⟩

theorem release_mark {A : Finset ℤ} {l b : List ℤ} (h : Marked A (l,b)) :
    Rooted A (release l b) := by
  obtain ⟨hu, h0, _, hs⟩ := marked_cut h
  obtain ⟨hc, _, _, hn⟩ := h
  refine ⟨hc.perm ?_, hu, h0, hs, ?_⟩
  · change (l ++ b).Perm (front l ++ (b ++ tail l))
    simpa only [← List.append_assoc, front_append_tail] using
      (List.perm_append_comm (l₁ := tail l) (l₂ := b)).append_left (front l)
  · change b ++ tail l ≠ []
    exact fun he => hn (List.append_eq_nil_iff.mp he).1

theorem insert_root {A : Finset ℤ} {u v : List ℤ} (h : Rooted A (u,v)) :
    Marked A (insertRoot u v) := by
  obtain ⟨hc, hu, h0, hv, hn⟩ := h
  change Covers A (u ++ v) at hc
  change Weak u at hu
  change u.sum = 0 at h0
  change v.sum = 0 at hv
  change v ≠ [] at hn
  obtain ⟨hb, ha⟩ := pieces_spec v
  have hs := congrArg List.sum (front_append_tail v)
  simp only [List.sum_append, hv] at hs
  refine ⟨hc.perm ?_, ?_, ?_, front_ne_nil hn hv⟩
  · change (u ++ v).Perm ((u ++ tail v) ++ front v)
    simpa only [front_append_tail, List.append_assoc] using
      (List.perm_append_comm (l₁ := front v) (l₂ := tail v)).append_left u
  · change Weak ((u ++ tail v) ++ front v)
    rw [List.append_assoc]
    exact hu.append_of_sum_zero (weak_rotation ha hb (by omega)) h0
  · change ((u ++ tail v) ++ front v).sum = 0
    simp only [List.sum_append, h0, zero_add]
    omega

theorem insert_release {A : Finset ℤ} {l b : List ℤ} (h : Marked A (l,b)) :
    insertRoot (release l b).1 (release l b).2 = (l,b) := by
  obtain ⟨_, _, hb, _⟩ := marked_cut h
  obtain ⟨hf, ht⟩ := recover_pieces hb (pieces_spec l).2
  simp [insertRoot, release, hf, ht]

theorem release_insert {A : Finset ℤ} {u v : List ℤ} (h : Rooted A (u,v)) :
    release (insertRoot u v).1 (insertRoot u v).2 = (u,v) := by
  have hb : Bottom u := h.2.1.bottom_of_sum_zero h.2.2.1
  obtain ⟨hf, ht⟩ := recover_pieces hb (pieces_spec v).2
  simp [insertRoot, release, hf, ht]

noncomputable def pointing (A : Finset ℤ) : {x // Marked A x} ≃ {y // Rooted A y} where
  toFun x := ⟨release x.1.1 x.1.2, release_mark x.2⟩
  invFun y := ⟨insertRoot y.1.1 y.1.2, insert_root y.2⟩
  left_inv x := Subtype.ext (insert_release x.2)
  right_inv y := Subtype.ext (release_insert y.2)

end LateGrowing
