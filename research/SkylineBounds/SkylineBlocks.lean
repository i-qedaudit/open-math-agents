import OMAStatements.S_oeis_a401614

namespace SkylineBlocks

open OMA.S_oeis_a401614

/-- The ordered chord predicate, with positive natural distances. -/
def Chord {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) : Prop :=
  ∀ k : Fin n, i < k → k < j →
    h k * (j.val - i.val) ≤ h i * (j.val - k.val) + h j * (k.val - i.val)

theorem sees_comm {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) :
    Sees h i j ↔ Sees h j i := by
  unfold Sees
  constructor <;> rintro ⟨hne, hall⟩ <;> refine ⟨Ne.symm hne, ?_⟩ <;>
    intro k hk <;> specialize hall k (Or.symm hk) <;>
    simpa only [abs_sub_comm (a := (i : ℤ)) (b := (j : ℤ)),
      abs_sub_comm (a := (k : ℤ)) (b := (j : ℤ)),
      abs_sub_comm (a := (k : ℤ)) (b := (i : ℤ)), add_comm] using hall

theorem sees_iff_chord {n : ℕ} {h : Fin n → ℕ} {i j : Fin n} (hij : i < j) :
    Sees h i j ↔ Chord h i j := by
  have cv (k : Fin n) (hik : i < k) (hkj : k < j) :
      ((h k : ℤ) * |(j : ℤ) - i| ≤
       (h i : ℤ) * |(j : ℤ) - k| + (h j : ℤ) * |(k : ℤ) - i|) ↔
       h k * (j.val-i.val) ≤ h i * (j.val-k.val) + h j * (k.val-i.val) := by
    have h₁ : i.val ≤ k.val := (Fin.lt_def.mp hik).le
    have h₂ : k.val ≤ j.val := (Fin.lt_def.mp hkj).le
    have h₃ := h₁.trans h₂
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ j.val-i.val),
      abs_of_nonneg (by omega : (0 : ℤ) ≤ j.val-k.val),
      abs_of_nonneg (by omega : (0 : ℤ) ≤ k.val-i.val),
      ← Int.natCast_sub h₃, ← Int.natCast_sub h₂, ← Int.natCast_sub h₁]
    exact_mod_cast Iff.rfl
  constructor
  · intro hs k hik hkj
    exact (cv k hik hkj).mp (hs.2 k (Or.inl ⟨hik,hkj⟩))
  · intro hc
    refine ⟨ne_of_lt hij, fun k hk => ?_⟩
    rcases hk with ⟨hik,hkj⟩ | ⟨hjk,hki⟩
    · exact (cv k hik hkj).mpr (hc k hik hkj)
    · exact (not_lt_of_ge (le_of_lt hij) (hjk.trans hki)).elim

/-- Adding the same height across a block preserves every internal sight line. -/
theorem shift_on_block {n : ℕ} {h g : Fin n → ℕ} {i j : Fin n} (hij : i < j)
    (c : ℕ) (hs : ∀ k, i ≤ k → k ≤ j → g k = h k + c) :
    Sees g i j ↔ Sees h i j := by
  rw [sees_iff_chord hij, sees_iff_chord hij]
  have eqv (k : Fin n) (hl : i < k) (hr : k < j) :
      g k * (j.val-i.val) ≤ g i * (j.val-k.val) + g j * (k.val-i.val) ↔
      h k * (j.val-i.val) ≤ h i * (j.val-k.val) + h j * (k.val-i.val) := by
    rw [hs k hl.le hr.le, hs i le_rfl hij.le, hs j hij.le le_rfl]
    have span : j.val-i.val = (j.val-k.val)+(k.val-i.val) := by
      have := Fin.lt_def.mp hl
      have := Fin.lt_def.mp hr
      omega
    simp only [add_mul, span, mul_add]
    omega
  exact ⟨fun a k hl hr => (eqv k hl hr).mp (a k hl hr),
    fun a k hl hr => (eqv k hl hr).mpr (a k hl hr)⟩

/-- Two roofs see each other if every intermediate roof is at most as high as both. -/
theorem above_middle {n : ℕ} {h : Fin n → ℕ} {i j : Fin n} (hij : i < j)
    (hb : ∀ k, i < k → k < j → h k ≤ h i ∧ h k ≤ h j) : Sees h i j := by
  apply (sees_iff_chord hij).mpr
  intro k hl hr
  obtain ⟨ha,hb⟩ := hb k hl hr
  have span : j.val-i.val = (j.val-k.val)+(k.val-i.val) := by
    have := Fin.lt_def.mp hl
    have := Fin.lt_def.mp hr
    omega
  rw [span, Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)

/-- An adequately tall roof sees every roof in its adjoining block, including ties. -/
theorem tall_adjacent {n : ℕ} {h : Fin n → ℕ} {i j : Fin n} {M L : ℕ}
    (hij : i < j) (hw : j.val-i.val ≤ L) (ht : M*L ≤ h i ∨ M*L ≤ h j)
    (hm : ∀ k, i < k → k < j → h k ≤ M) : Sees h i j := by
  apply (sees_iff_chord hij).mpr
  intro k hl hr
  have hl' := Fin.lt_def.mp hl
  have hr' := Fin.lt_def.mp hr
  have hleft : h i ≤ h i*(j.val-k.val) := by
    simpa using Nat.mul_le_mul_left (h i) (by omega : 1 ≤ j.val-k.val)
  have hright : h j ≤ h j*(k.val-i.val) := by
    simpa using Nat.mul_le_mul_left (h j) (by omega : 1 ≤ k.val-i.val)
  have limit := Nat.mul_le_mul (hm k hl hr) hw
  rcases ht with h | h <;> omega

/-- A roof strictly above a lower endpoint and at least as high as the other blocks the chord. -/
theorem intervening_roof {n : ℕ} {h : Fin n → ℕ} {i k j : Fin n}
    (hl : i < k) (hr : k < j)
    (hh : (h i < h k ∧ h j ≤ h k) ∨ (h i ≤ h k ∧ h j < h k)) :
    ¬Sees h i j := by
  intro hs
  have line := (sees_iff_chord (hl.trans hr)).mp hs k hl hr
  have hl' := Fin.lt_def.mp hl
  have hr' := Fin.lt_def.mp hr
  have span : j.val-i.val = (j.val-k.val)+(k.val-i.val) := by omega
  rw [span, Nat.mul_add] at line
  rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have a := Nat.mul_lt_mul_of_pos_right h₁ (by omega : 0 < j.val-k.val)
    have b := Nat.mul_le_mul_right (k.val-i.val) h₂
    omega
  · have a := Nat.mul_le_mul_right (j.val-k.val) h₁
    have b := Nat.mul_lt_mul_of_pos_right h₂ (by omega : 0 < k.val-i.val)
    omega

/-- From the exceptional last tall roof, the closest ordinary separator still hides remote blocks. -/
theorem exceptional_blocked {n : ℕ} {h : Fin n → ℕ} {i k j : Fin n} {t : ℕ}
    (hl : i < k) (hr : k < j) (hd : k.val-i.val ≤ j.val-k.val)
    (hlo : h i+t < h k) (hhi : h j ≤ h k+t) : ¬Sees h i j := by
  intro hs
  have line := (sees_iff_chord (hl.trans hr)).mp hs k hl hr
  have hl' := Fin.lt_def.mp hl
  have hr' := Fin.lt_def.mp hr
  have span : j.val-i.val = (j.val-k.val)+(k.val-i.val) := by omega
  rw [span, Nat.mul_add] at line
  have a := Nat.mul_lt_mul_of_pos_right hlo (by omega : 0 < j.val-k.val)
  have b := Nat.mul_le_mul_right (k.val-i.val) hhi
  have c := Nat.mul_le_mul_left t hd
  simp only [Nat.add_mul] at a b
  omega

end SkylineBlocks
