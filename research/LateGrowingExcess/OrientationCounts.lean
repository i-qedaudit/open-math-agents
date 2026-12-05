import PairClasses
import BinomialPeak

namespace LateGrowing

open Finset

noncomputable section

def Near (width target value : ℕ) : Prop := value ≤ target ∧ target < value+width

instance (w t v : ℕ) : Decidable (Near w t v) := by unfold Near; infer_instance

def nearSets (m k width target : ℕ) : Finset (Finset ℕ) :=
  ((range m).powersetCard k).filter (fun U => Near width target (indicesSum U))

def baseSum (n : ℕ) (p : Pattern) := 2*indicesSum p.1 + indicesSum p.2 + n*p.1.card

def levels (n j base target : ℕ) : Finset ℕ :=
  (range (j+1)).filter (fun q => Near (2*n) target (base+n*q))

theorem level_count (n j base target : ℕ) : (levels n j base target).card ≤ 2 := by
  have close {q r : ℕ} (hq : q ∈ levels n j base target) (hr : r ∈ levels n j base target) : q < r+2 := by
    have ha : base+n*q ≤ target := (Finset.mem_filter.mp hq).2.1
    have hb : target < base+n*r+2*n := (Finset.mem_filter.mp hr).2.2
    by_contra! h
    have H := Nat.mul_le_mul_left n h
    rw [Nat.mul_add, Nat.mul_comm n 2] at H
    omega
  have hmap : Set.MapsTo (fun q : ℕ => q%2) (levels n j base target) (range 2) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  have hin : (levels n j base target : Set ℕ).InjOn (fun q => q%2) := by
    intro q hq r hr he
    have ha := close hq hr
    have hb := close hr hq
    change q%2 = r%2 at he
    omega
  simpa using Finset.card_le_card_of_injOn _ hmap hin

def goodOrientations (n target : ℕ) (p : Pattern) : Finset (Finset ℕ) :=
  p.2.powerset.filter (fun P => Near (2*n) target (baseSum n p+n*P.card))

theorem good_orientation_bound (n target : ℕ) (p : Pattern) :
    (goodOrientations n target p).card ≤ 2*p.2.card.choose (p.2.card/2) := by
  let j := p.2.card
  let admissible := levels n j (baseSum n p) target
  have hmap (P) (hP : P ∈ goodOrientations n target p) : P.card ∈ admissible := by
    obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hP
    have hcard := Finset.card_le_card (Finset.mem_powerset.mp hs)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [j]; omega), hn⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _ ∈ admissible, j.choose (j/2) := by
      apply Finset.sum_le_sum
      intro q _
      have hsub : ((goodOrientations n target p).filter (fun P => P.card=q)) ⊆ p.2.powersetCard q := by
        intro P hP
        obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hP
        exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1,hb⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powersetCard]; exact Nat.choose_le_middle q j)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (level_count ..)

def nearClass (n k t target : ℕ) : Finset (Finset ℕ) :=
  (pairClass n k t).filter (fun U => Near (2*n) target (indicesSum U))

theorem near_class_bound (n k t target : ℕ) :
    (nearClass n k t target).card ≤
      (patterns n k t).card * (2*(k-2*t).choose ((k-2*t)/2)) := by
  let good := (patterns n k t).sigma (goodOrientations n target)
  have hmap : Set.MapsTo (codeOf n) (nearClass n k t target) good := by
    intro U hU
    obtain ⟨hc,hn⟩ := Finset.mem_filter.mp hU
    have hcode := code_class hc
    obtain ⟨hp,hP⟩ := Finset.mem_sigma.mp hcode
    have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hc).1).1
    have hsum := expand_sum (codeOf_valid n U)
    rw [expand_codeOf hsub] at hsum
    exact Finset.mem_sigma.mpr ⟨hp, Finset.mem_filter.mpr ⟨hP, by
      change Near (2*n) target _ at hn
      simpa only [baseSum, ← hsum] using hn⟩⟩
  have hin : (nearClass n k t target : Set (Finset ℕ)).InjOn (codeOf n) := by
    intro U hU V hV he
    have hh {W} (hw : W ∈ nearClass n k t target) := (Finset.mem_powersetCard.mp
       (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1
    exact (expand_codeOf (hh hU)).symm.trans ((congrArg (expandCode n) he).trans (expand_codeOf (hh hV)))
  calc
    _ ≤ good.card := Finset.card_le_card_of_injOn _ hmap hin
    _ ≤ _ := by
      rw [Finset.card_sigma, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      simpa only [(pattern_cards hp).2.2.2] using good_orientation_bound n target p

theorem near_class_root (n k t target : ℕ) :
    ((nearClass n k t target).card:ℝ)*Real.sqrt (((k-2*t : ℕ):ℝ)+1) ≤ 2*classWeight n k t := by
  let j := k-2*t
  have H : ((nearClass n k t target).card:ℝ) ≤
      (patterns n k t).card * (2*(j.choose (j/2):ℝ)) := by exact_mod_cast near_class_bound n k t target
  have hh := mul_le_mul_of_nonneg_right H (Real.sqrt_nonneg ((j:ℝ)+1))
  have hp := mul_le_mul_of_nonneg_left (binomial_peak_bound j (j/2))
    (by positivity : (0:ℝ) ≤ 2*(patterns n k t).card)
  change ((nearClass n k t target).card:ℝ)*Real.sqrt ((j:ℝ)+1) ≤ _
  have hw : (classWeight n k t:ℝ) = (patterns n k t).card*(2:ℝ)^j := by
    rw [classWeight, patterns_card]
    push_cast
    rfl
  rw [hw]
  linarith only [hh, hp]

theorem sum_near_classes (n k target : ℕ) :
    (nearSets (2*n) k (2*n) target).card =
      ∑ t ∈ range (k/2+1), (nearClass n k t target).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fullCount n) (t := range (k/2+1)) (fun U hU => by
    exact mem_range.mpr (by have := fullCount_bound (Finset.mem_filter.mp hU).1; omega))]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  ext U
  simp only [nearSets, pairClass, nearClass, Finset.mem_filter]
  tauto

end

end LateGrowing
