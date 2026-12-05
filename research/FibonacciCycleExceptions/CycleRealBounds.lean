import CycleCones

namespace CycleExceptions

/-- A basis, Fibonacci block index, maximum block length, and number of doublings. -/
structure ConeData where
  basis : Matrix2
  index : ℕ
  cap : ℕ
  doublings : ℕ

/-- The rows correspond to integer energies from 2 to 8. -/
def data : Fin 7 → ConeData
  | 0 => ⟨⟨-1, 1, -1, 0⟩, 8, 89, 3⟩
  | 1 => ⟨⟨-1, 2, -2, 3⟩, 3, 8, 3⟩
  | 2 => ⟨⟨1, -1, 2, -4⟩, 2, 5, 2⟩
  | 3 => ⟨⟨0, -1, 1, -5⟩, 4, 13, 4⟩
  | 4 => ⟨⟨0, -1, 1, -4⟩, 2, 5, 4⟩
  | 5 => ⟨⟨-1, -1, -1, -4⟩, 1, 3, 4⟩
  | 6 => ⟨⟨-1, -1, -3, -1⟩, 1, 3, 4⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem cone_certificates : ∀ j : Fin 7,
    let e : ℚ := (j.val:ℚ)+2
    let s := data j
    s.basis.det ≠ 0 ∧ s.doublings*s.cap ≤ 267 ∧
    (∀ b, (tile s.index b).length ≤ s.cap) ∧
    (∀ b, Growing (conj s.basis (tour e (tile s.index b)))) ∧
    (∀ b, ∀ i : Fin (tile s.index b).length,
      mass ((conj s.basis (tour e ((tile s.index b).take i.val)).inv).act initial) < 2^s.doublings) := by
  decide +kernel

theorem exclude_integer_energy (j : Fin 7) {n : ℕ} (hn : 267 ≤ n) :
    tour ((j.val:ℚ)+2) (fibPrefix n) ≠ Matrix2.unit := by
  obtain ⟨hs, ht, hc, hg, hr⟩ := cone_certificates j
  exact exclude_cone hs hc hg hr (ht.trans hn)

theorem monotone_step {e : ℚ} (he : e ≤ 0) (c : ℕ) {v : Vector2}
    (hu : 0 ≤ v.1) (hv : 0 < v.2) :
    v.1 < ((step e c).act v).1 ∧ 0 < ((step e c).act v).2 := by
  have hx : 0 ≤ (-e)*v.1 := mul_nonneg (by linarith) hu
  by_cases hc : c = 0 <;> constructor <;> norm_num [step, Matrix2.act, hc] <;> nlinarith

theorem increasing_word {e : ℚ} (he : e ≤ 0) (w : List ℕ) (v : Vector2) (hu : 0 ≤ v.1) (hv : 0 < v.2) :
    v.1 ≤ ((tour e w).act v).1 ∧ (w ≠ [] → v.1 < ((tour e w).act v).1) := by
  induction w generalizing v with
  | nil => simp [tour]
  | cons c w ih =>
    have grow := monotone_step he c hu hv
    have tail := ih ((step e c).act v) (hu.trans grow.1.le) grow.2
    rw [tour, Matrix2.act_mul]
    exact ⟨grow.1.le.trans tail.1, fun _ => grow.1.trans_le tail.1⟩

theorem exclude_nonpos {e : ℚ} (he : e ≤ 0) {w : List ℕ} (hw : w ≠ []) : tour e w ≠ Matrix2.unit := by
  intro h
  have bad := (increasing_word he w (0, 1) (by norm_num) (by norm_num)).2 hw
  rw [h, Matrix2.unit_act] at bad
  exact (lt_irrefl _) bad

end CycleExceptions
