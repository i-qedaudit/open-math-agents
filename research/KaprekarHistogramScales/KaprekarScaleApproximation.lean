import KaprekarScaleVolume
import KaprekarMomentLimits

/-! Bounds for a uniform sample when a cutoff is constant on a large subset. -/
namespace KaprekarScaleApproximation
open Finset Filter
open scoped Topology

theorem count_error {α : Type*} [DecidableEq α] (s t : Finset α) (P : α → Prop)
    [DecidablePred P] (S : Prop) [Decidable S] (sub : t ⊆ s) (nz : 0 < s.card)
    (agree : ∀ x∈t, P x ↔ S) :
    |((s.filter P).card : ℚ) / s.card - (if S then 1 else 0)| ≤
      ((s.card - t.card : ℕ) : ℚ) / s.card := by
  have cp : (0:ℚ) < s.card := by exact_mod_cast nz
  by_cases yes : S
  · have good : t ⊆ s.filter P := fun x hx => mem_filter.mpr ⟨sub hx,(agree x hx).mpr yes⟩
    have within : ((s.filter P).card : ℚ) ≤ s.card := by exact_mod_cast card_filter_le s P
    have many : (t.card : ℚ) ≤ (s.filter P).card := by exact_mod_cast card_le_card good
    rw [if_pos yes,div_sub_one cp.ne',abs_div,abs_of_nonpos (sub_nonpos.mpr within),
      abs_of_pos cp,Nat.cast_sub (card_le_card sub)]
    exact div_le_div_of_nonneg_right (by linarith) cp.le
  · have outside : s.filter P ⊆ s \ t := by
      intro x hx
      obtain ⟨mem,px⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨mem,fun ht => yes ((agree x ht).mp px)⟩
    have c := card_le_card outside
    rw [card_sdiff_of_subset sub] at c
    rw [if_neg yes,sub_zero,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast c) cp.le

theorem room {r L m : ℕ} (large : 2*r ≤ L) (wide : 4 ≤ m) :
    r*(m/L) ≤ m-2 := by
  have h := Nat.mul_le_mul_right (m/L) large
  have h' := Nat.div_mul_le_self m L
  rw [Nat.mul_comm (m/L) L] at h'
  rw [Nat.mul_assoc] at h
  omega

theorem loss {r L m : ℕ} (hr : 0 < r) (large : 2*r ≤ L) (wide : 4 ≤ m) :
    KaprekarScaleVolume.lost r (m-2) (r*(m/L)) ≤ (2*(r:ℚ)^2)/L := by
  have hL : 0 < L := by omega
  refine (KaprekarScaleVolume.fraction hr (room large wide)).trans ?_
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have small := Nat.div_mul_le_self m L
  have twice : m ≤ 2*(m-2+r) := by omega
  have cmp : r*(m/L)*r*L ≤ 2*r^2*(m-2+r) := calc
    _ = r^2*((m/L)*L) := by ring
    _ ≤ r^2*m := Nat.mul_le_mul_left _ small
    _ ≤ r^2*(2*(m-2+r)) := Nat.mul_le_mul_left _ twice
    _ = _ := by ring
  exact_mod_cast cmp

theorem squeeze {f : ℕ → ℚ} {z C : ℚ} {start : ℕ}
    (approx : ∀ L ≥ start, ∀ᶠ m in atTop, |f m-z| ≤ C/L) :
    Tendsto f atTop (𝓝 z) := by
  have near (ε : ℚ) (pos : 0 < ε) : ∀ᶠ m in atTop, |f m-z| < ε := by
    obtain ⟨k,hk⟩ := exists_nat_gt (C/ε)
    let L := k+start+1
    have hL : (0:ℚ) < L := by dsimp [L]; positivity
    have gt : C/ε < (L:ℚ) := hk.trans_le (by exact_mod_cast (show k ≤ L by dsimp [L]; omega))
    have small : C/(L:ℚ) < ε := (div_lt_iff₀ hL).mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ pos).mp gt)
    exact (approx L (by dsimp [L]; omega)).mono (fun _ h => h.trans_lt small)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (near (z-a) (sub_pos.mpr ha)).mono (fun _ h => by have := (abs_lt.mp h).1; linarith)
  · intro a ha
    exact (near (a-z) (sub_pos.mpr ha)).mono (fun _ h => by have := (abs_lt.mp h).2; linarith)

end KaprekarScaleApproximation
