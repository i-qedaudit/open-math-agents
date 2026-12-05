import IntervalConcentration
import LatticeParity

namespace LateGrowing

open Finset

noncomputable section

theorem delete_completion (m k t : ℕ) :
    (offsets m (k+1) t).card*(k+1) ≤ (nearSets m k m t).card := by
  let marks := (offsets m (k+1) t).sigma (fun U => U)
  let eraseMark (p : (_ : Finset ℕ) × ℕ) := p.1.erase p.2
  have info {p : (_ : Finset ℕ) × ℕ} (hp : p ∈ marks) :
      (p.1 ⊆ range m ∧ p.1.card=k+1) ∧ indicesSum (eraseMark p)+p.2=t ∧ p.2∈p.1 := by
    obtain ⟨hU,hi⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hb,ht⟩ := mem_offsets.mp hU
    exact ⟨hb, (Finset.sum_erase_add p.1 (fun x => x) hi).trans ht, hi⟩
  have maps : Set.MapsTo eraseMark marks (nearSets m k m t) := by
    intro p hp
    obtain ⟨⟨hb,hc⟩,hs,hi⟩ := info hp
    have hlt := mem_range.mp (hb hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset ..).trans hb,
      by simp [eraseMark, Finset.card_erase_of_mem hi, hc]⟩, by unfold Near; omega⟩
  have inj : (marks : Set ((_ : Finset ℕ) × ℕ)).InjOn eraseMark := by
    rintro ⟨U,i⟩ hu ⟨V,j⟩ hv he
    obtain ⟨_,hs,hi⟩ := info hu
    obtain ⟨_,ht,hj⟩ := info hv
    change indicesSum (U.erase i)+i=t at hs
    change indicesSum (V.erase j)+j=t at ht
    change U.erase i=V.erase j at he
    rw [he] at hs
    have hij : i=j := by omega
    subst j
    have heq : U=V := by simpa only [Finset.insert_erase hi, Finset.insert_erase hj] using congrArg (insert i) he
    subst V
    rfl
  have h := Finset.card_le_card_of_injOn eraseMark maps inj
  apply le_trans (le_of_eq ?_) h
  rw [Finset.card_sigma, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun U hU => (mem_offsets.mp hU).1.2.symm)

theorem central_concentration {m k t : ℕ} (ht : CenteredTarget m (k+1) t) (hk : 2*(k+1)≤m) :
    (m:ℝ)*zeroProbability (alphabet m) (k+1) ≤ 48/Real.sqrt (((k+1:ℕ):ℝ)) := by
  let z := (zeroSets (alphabet m) (k+1)).card
  have hsame : (offsets m (k+1) t).card = z := by
    simpa only [Finset.card_image_of_injective _ (Finset.image_injective (letter_injective m))] using
      congrArg Finset.card (alphabet_offsets ht)
  have hd : (z:ℝ)*((k:ℝ)+1) ≤ (nearSets m k m t).card := by
    have h := delete_completion m k t
    rw [hsame] at h
    exact_mod_cast h
  let r := Real.sqrt ((k:ℝ)+1)
  have hr : 0<r := Real.sqrt_pos.mpr (by positivity)
  have h1 : (z:ℝ)*(k+1)*r ≤ 24*(m.choose k:ℝ) :=
    (mul_le_mul_of_nonneg_right hd hr.le).trans (interval_bound (by omega) t)
  have hId : (m.choose (k+1):ℝ)*(k+1) = (m.choose k:ℝ)*(m-k:ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq m k
  have htwo : (m:ℝ) ≤ 2*(m-k:ℕ) := by exact_mod_cast (show m≤2*(m-k) by omega)
  have h2 : (z:ℝ)*r*(m-k:ℕ) ≤ 24*(m.choose (k+1):ℝ) := by
    apply le_of_mul_le_mul_right (a := (k:ℝ)+1) _ (by positivity)
    have hmul := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) (m-k))
    linarith only [hmul,hId]
  have h3 := mul_le_mul_of_nonneg_right htwo (mul_nonneg (Nat.cast_nonneg (α:=ℝ) z) hr.le)
  have hC : (0:ℝ) < m.choose (k+1) := by exact_mod_cast Nat.choose_pos (show k+1≤m by omega)
  change (m:ℝ)*((z:ℝ)/(alphabet m).card.choose (k+1)) ≤ _
  rw [card_alphabet, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, div_le_div_iff₀ hC hr]
  linarith only [h2,h3]

/-- A uniform local bound with an explicit constant for the original centered alphabet. -/
theorem uniform_lattice_bound (m s : ℕ) (hs : 0<s) (hm : 2*s≤m) :
    (m:ℝ)*zeroProbability (alphabet m) s ≤ 48/Real.sqrt s := by
  have transfer {t : ℕ} (h : CenteredTarget m s t) :
      (m:ℝ)*zeroProbability (alphabet m) s ≤ 48/Real.sqrt s := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    exact central_concentration h hm
  by_cases he : Even s
  · obtain ⟨r,hr⟩ := he
    apply transfer (t := r*(m-1))
    unfold CenteredTarget
    rw [hr, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1≤m), Nat.cast_one]
    ring
  · obtain ho | ho := Nat.even_or_odd m
    · obtain ⟨p,hp⟩ := ho
      obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp he
      have hM : m=2*(p-1)+2 := by omega
      have hS : s=2*j+1 := by omega
      rw [hM,hS,forbidden_probability,mul_zero]
      positivity
    · obtain ⟨p,hp⟩ := ho
      have hM : m=2*p+1 := by omega
      apply transfer (t := s*p)
      unfold CenteredTarget
      rw [hM]
      push_cast
      ring

end

end LateGrowing
