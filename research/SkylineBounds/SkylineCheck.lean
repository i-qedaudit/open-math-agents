import SkylineBlocks

namespace SkylineBlocks

open OMA.S_oeis_a401614

instance {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) : Decidable (Chord h i j) := by
  unfold Chord
  infer_instance

def edge {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) : Bool :=
  if i < j then decide (Chord h i j) else if j < i then decide (Chord h j i) else false

theorem edge_iff {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) :
    edge h i j = true ↔ Sees h i j := by
  rcases lt_trichotomy i j with ha | rfl | hb
  · simp [edge, ha, sees_iff_chord ha]
  · simp [edge, Sees]
  · rw [sees_comm, sees_iff_chord hb]
    simp [edge, hb, not_lt_of_gt hb]

def degree {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun j => edge h i j = true)).card

theorem degree_agrees {n : ℕ} (h : Fin n → ℕ) (i : Fin n) :
    degree h i = Nat.card {j : Fin n // Sees h i j} := by
  classical
  unfold degree
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun j => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, edge_iff]

def checked {n : ℕ} (h : Fin n → ℕ) : Bool :=
  decide (∀ i : Fin n, degree h i = h i)

theorem checked_iff {n : ℕ} (h : Fin n → ℕ) : checked h = true ↔ Valid h := by
  simp only [checked, decide_eq_true_eq]
  unfold Valid
  simp only [degree_agrees]

theorem upper_of_checked {n : ℕ} (h : Fin n → ℕ) (hc : checked h = true) :
    a n ≤ Finset.univ.sum h := by
  exact Nat.sInf_le ⟨h, (checked_iff h).mp hc, rfl⟩

theorem step_of_witness {n : ℕ} {h : Fin n → ℕ} {s : Fin (n+1) → ℕ}
    (hc : checked h = true) (hs : Finset.univ.sum h + 2 ≤ Finset.univ.sum s) :
    ∃ v : Fin n → ℕ, Valid v ∧ Finset.univ.sum v + 2 ≤ Finset.univ.sum s :=
  ⟨h, (checked_iff h).mp hc, hs⟩

end SkylineBlocks
