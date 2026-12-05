import ExcessFormula
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace LateGrowing

open Finset

noncomputable section

theorem erase_bound (A : Finset ℤ) (s : ℕ) :
    (zeroSets A (s+1)).card * (s+1) ≤ A.card.choose s := by
  let marks := (zeroSets A (s+1)).sigma (fun B => B)
  let eraseMark (p : (_ : Finset ℤ) × ℤ) := p.1.erase p.2
  have maps : Set.MapsTo eraseMark marks (A.powersetCard s) := by
    intro p hp
    obtain ⟨hb, hi⟩ := Finset.mem_sigma.mp hp
    obtain ⟨⟨hsub, hcard⟩, _⟩ := mem_zeroSets.mp hb
    exact Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset ..).trans hsub,
      by simp [eraseMark, Finset.card_erase_of_mem hi, hcard]⟩
  have inject : (marks : Set ((_ : Finset ℤ) × ℤ)).InjOn eraseMark := by
    rintro ⟨B,i⟩ hp ⟨C,j⟩ hq he
    obtain ⟨hb, hi⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hc, hj⟩ := Finset.mem_sigma.mp hq
    change B.erase i = C.erase j at he
    have hu : total (B.erase i) + i = 0 :=
      (Finset.sum_erase_add B (fun x => x) hi).trans (mem_zeroSets.mp hb).2
    have hv : total (C.erase j) + j = 0 :=
      (Finset.sum_erase_add C (fun x => x) hj).trans (mem_zeroSets.mp hc).2
    rw [he] at hu
    have hij : i = j := by omega
    subst j
    have hBC : B = C := by
      simpa only [Finset.insert_erase hi, Finset.insert_erase hj] using congrArg (insert i) he
    subst C
    rfl
  have h := Finset.card_le_card_of_injOn eraseMark maps inject
  rw [Finset.card_powersetCard] at h
  apply le_trans (le_of_eq ?_) h
  rw [Finset.card_sigma]
  simp only [← Nat.nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun B hB => (mem_zeroSets.mp hB).1.2.symm

theorem completion_bound (A : Finset ℤ) {s : ℕ} (hp : 0 < s) (hle : s ≤ A.card) :
    ((A.card-s+1 : ℕ) : ℝ) * zeroProbability A s ≤ 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hd : A.card-(r+1)+1 = A.card-r := by omega
  rw [hd, zeroProbability, ← mul_div_assoc, div_le_one (by exact_mod_cast Nat.choose_pos hle)]
  exact_mod_cast (show (A.card-r) * (zeroSets A (r+1)).card ≤ A.card.choose (r+1) by
    have h := Nat.mul_le_mul_right (A.card-r) (erase_bound A r)
    rw [← Nat.choose_succ_right_eq] at h
    apply Nat.le_of_mul_le_mul_right (c := r+1) _ (by omega)
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h)

theorem complement_zeroSets {A : Finset ℤ} (hz : total A = 0) {s : ℕ} (hs : s ≤ A.card) :
    (zeroSets A s).card = (zeroSets A (A.card-s)).card := by
  have maps {k : ℕ} {B : Finset ℤ} (h : B ∈ zeroSets A k) :
      A \ B ∈ zeroSets A (A.card-k) := by
    obtain ⟨⟨hb, hc⟩, ht⟩ := mem_zeroSets.mp h
    exact mem_zeroSets.mpr ⟨⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hb, hc]⟩,
      total_sdiff_zero hb hz ht⟩
  exact Finset.card_bij' (fun B _ => A \ B) (fun B _ => A \ B)
    (fun _ h => maps h) (fun _ h => by simpa [Nat.sub_sub_self hs] using maps h)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_zeroSets.mp h).1.1)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_zeroSets.mp h).1.1)

theorem complement_probability {A : Finset ℤ} (hz : total A = 0) {s : ℕ} (hs : s ≤ A.card) :
    zeroProbability A s = zeroProbability A (A.card-s) := by
  simp only [zeroProbability, ← complement_zeroSets hz hs, Nat.choose_symm hs]

theorem zero_probability_bound {A : Finset ℤ} (hz : total A = 0) {s : ℕ}
    (hp : 0 < s) (hs : s < A.card) : zeroProbability A s ≤ 2 / (A.card+2 : ℝ) := by
  have h₁ := completion_bound A hp hs.le
  have h₂ := completion_bound A (s := A.card-s) (by omega) (Nat.sub_le ..)
  rw [← complement_probability hz hs.le, Nat.sub_sub_self hs.le] at h₂
  push_cast [Nat.cast_sub hs.le] at h₁ h₂
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

theorem mass_le {A : Finset ℤ} {s : ℕ} {K : ℝ} (h : ∀ B ∈ zeroSets A s, ratio B ≤ K) :
    mass A s ≤ K * zeroProbability A s := by
  rw [mass, zeroProbability, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _ ∈ zeroSets A s, K := Finset.sum_le_sum h
    _ = _ := by simp [mul_comm]

end

end LateGrowing
