import FormalConjectures.OEIS.«182126»
import Mathlib

/-!
The gap product differs from the consecutive-prime residue only at wraparounds.
Each wrap consumes at least one half-unit in the two-step square-root increment.
Summation bounds the number of wraps by four times the square root of the final
prime. A raw value of 120 always survives reduction, which halves the error
budget when it serves as the winning candidate. In the tail the candidate can
be any multiple of 120 and can vary between checkpoints.

The finite threshold in H1 is the audited sieve range. H2 samples only square
indices. A prefix between squares has at most 2j+1 new observations.
The earlier divisor-pair approach is recorded in desk note 978992.
-/

namespace OMA.R_OeisA182126_conjecture1_R1
open Finset OeisA182126

/-- Finite margin in the unwrapped histogram, with one-sided error for 120. -/
def H1 : Prop :=
  let g := fun n : ℕ => (prime (n+2)-prime n)*(prime (n+2)-prime (n+1))
  let c := fun x v : ℕ => ((range x).filter fun i => g (i+1) = v).card
  ∀ x : ℕ, 10^9 < x → x ≤ 10^10 → ∀ v : ℕ, ¬ 120 ∣ v →
    (c x v : ℝ) + 4*Real.sqrt (prime (x+2)) < (c x 120 : ℝ)

/-- In the tail a positive margin at the square checkpoints pays both for
the intervening observations and for every possible modular wraparound. -/
def H2 : Prop :=
  let g := fun n : ℕ => (prime (n+2)-prime n)*(prime (n+2)-prime (n+1))
  let c := fun x v : ℕ => ((range x).filter fun i => g (i+1) = v).card
  ∀ j : ℕ, 100000 ≤ j → ∀ v : ℕ, ¬ 120 ∣ v → ∃ w : ℕ, 120 ∣ w ∧
    (c (j^2) v : ℝ) + ((2*j+1 : ℕ) : ℝ) +
      (if w=120 then (4:ℝ) else 8)*Real.sqrt (prime ((j+1)^2+2)) < (c (j^2) w : ℝ)

theorem prime_mono : Monotone prime := by
  intro a b hab
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right hab 1)

theorem local_sqrt_step {p r q : ℕ} (hpr : p ≤ r) (hrq : r ≤ q) (hq : 0 < q)
    (hw : q ≤ (q-p)*(q-r)) :
    1 ≤ 2*(Real.sqrt q - Real.sqrt p) := by
  have hpq := hpr.trans hrq
  have hgap : q-r ≤ q-p := Nat.sub_le_sub_left hpr q
  have hs : q ≤ (q-p)^2 := by
    simpa [pow_two] using hw.trans (Nat.mul_le_mul_left (q-p) hgap)
  have hsreal : (q:ℝ) ≤ ((q-p:ℕ):ℝ)^2 := by exact_mod_cast hs
  rw [Nat.cast_sub hpq] at hsreal
  have hnonneg : 0 ≤ (q:ℝ)-p := sub_nonneg.mpr (by exact_mod_cast hpq)
  have hsq : Real.sqrt q ≤ (q:ℝ)-p := (Real.sqrt_le_left hnonneg).2 hsreal
  have hp := Real.sq_sqrt (show 0 ≤ (p:ℝ) by positivity)
  have hq' := Real.sq_sqrt (show 0 ≤ (q:ℝ) by positivity)
  have mono := Real.sqrt_le_sqrt (show (p:ℝ) ≤ q by exact_mod_cast hpq)
  have hpos : 0 < Real.sqrt (q:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
  by_contra! hbad
  have hmul := mul_lt_mul_of_pos_right hbad hpos
  nlinarith [sq_nonneg (Real.sqrt (q:ℝ)-Real.sqrt (p:ℝ))]

theorem telescoping (s : ℕ → ℝ) (x : ℕ) :
    ∑ n ∈ range x, (s (n+3) - s (n+1)) =
      s (x+1) + s (x+2) - s 1 - s 2 := by
  induction x with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    simp only [Nat.add_assoc]
    ring

set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → type_of% @OeisA182126.conjecture1 := by
  intro hfinite htail
  let gapProduct (n : ℕ) : ℕ :=
    (prime (n+2) - prime n) * (prime (n+2) - prime (n+1))
  let wraps (x : ℕ) : Finset ℕ :=
    (range x).filter (fun i => prime (i+3) ≤ gapProduct (i+1))
  let hits (f : ℕ → ℕ) (x v : ℕ) : Finset ℕ :=
    (range x).filter fun i => f (i+1) = v
  let smallPrime (i : ℕ) : ℕ :=
    #[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127][i]?.getD 0

  -- Congruence of the product and the total error from all wraparounds.
  have gap_mod {n : ℕ} (hn : 0 < n) :
      a n = gapProduct n % prime (n+2) := by
    let p := prime n
    let r := prime (n+1)
    let q := prime (n+2)
    have hp : p ≤ q := prime_mono (by omega)
    have hr : r ≤ q := prime_mono (by omega)
    have hid : p*r + q*((q-p)+(q-r)) = (q-p)*(q-r)+q*q := by
      zify [hp,hr]
      ring
    simp only [a, if_neg hn.ne', gapProduct]
    change p*r % q = ((q-p)*(q-r)) % q
    rw [← Nat.add_mul_mod_self_left (p*r) q ((q-p)+(q-r)), hid, Nat.add_mul_mod_self_left]
  have rare_wraps (x : ℕ) :
      ((wraps x).card : ℝ) ≤ 4*Real.sqrt (prime (x+2)) := by
    let s := fun n => Real.sqrt (prime n : ℝ)
    have mono : Monotone s := by
      intro i j hij
      exact Real.sqrt_le_sqrt (by exact_mod_cast prime_mono hij)
    have localBound (i : ℕ) (hi : i ∈ wraps x) : (1:ℝ) ≤ 2*(s (i+3)-s (i+1)) := by
      have h := (mem_filter.mp hi).2
      have hq : 0 < prime (i+3) := (Nat.prime_nth_prime ((i+3)-1)).pos
      exact local_sqrt_step (prime_mono (show i+1 ≤ i+2 by omega))
        (prime_mono (show i+2 ≤ i+3 by omega)) hq h
    have hsum : ((wraps x).card : ℝ) ≤ ∑ i ∈ wraps x, 2*(s (i+3)-s (i+1)) := by
      simpa using (sum_le_sum (s := wraps x) localBound)
    have hsub : wraps x ⊆ range x := filter_subset _ _
    have hall := hsum.trans (sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (mono (by omega : i+1 ≤ i+3)))))
    rw [← mul_sum, telescoping] at hall
    have h1 : 0 ≤ s 1 := Real.sqrt_nonneg _
    have h2 : 0 ≤ s 2 := Real.sqrt_nonneg _
    have hlast := mono (show x+1 ≤ x+2 by omega)
    change ((wraps x).card : ℝ) ≤ 4*s (x+2)
    linarith
  have actual_hits (x v : ℕ) : countA x v = (hits a x v).card := by
    classical
    unfold countA hits
    refine card_bij (fun n _ => n-1) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hir, hpos, ha⟩ := mem_filter.mp hi
      have hil := mem_range.mp hir
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hpos]⟩
    · intro i hi j hj eq
      have h1 := (mem_filter.mp hi).2.1
      have h2 := (mem_filter.mp hj).2.1
      omega
    · intro i hi
      obtain ⟨hr,ha⟩ := mem_filter.mp hi
      have hl := mem_range.mp hr
      exact ⟨i+1, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, ha⟩, by omega⟩
  have hits_le_of_agree (f g : ℕ → ℕ) (x v : ℕ) (errors : Finset ℕ)
      (agree : ∀ i < x, i ∉ errors → f (i+1) = g (i+1)) :
      (hits f x v).card ≤ (hits g x v).card + errors.card := by
    classical
    have hsub : hits f x v ⊆ hits g x v ∪ errors := by
      intro i hi
      obtain ⟨hr,hf⟩ := mem_filter.mp hi
      by_cases bad : i ∈ errors
      · exact mem_union.mpr (Or.inr bad)
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hr, (agree i (mem_range.mp hr) bad).symm.trans hf⟩))
    exact (card_le_card hsub).trans (card_union_le _ _)
  have agree_except_wrap (x i : ℕ) (hi : i < x) (h : i ∉ wraps x) :
      a (i+1) = gapProduct (i+1) := by
    have hl : gapProduct (i+1) < prime (i+3) := by
      by_contra! hbad
      exact h (mem_filter.mpr ⟨mem_range.mpr hi, hbad⟩)
    exact (gap_mod (by omega : 0 < i+1)).trans (Nat.mod_eq_of_lt hl)
  have uniform_histogram_error (x v : ℕ) :
      |(countA x v : ℝ) - ((hits gapProduct x v).card : ℝ)| ≤ 4*Real.sqrt (prime (x+2)) := by
    rw [actual_hits]
    have ha := hits_le_of_agree a gapProduct x v (wraps x) (agree_except_wrap x)
    have hg := hits_le_of_agree gapProduct a x v (wraps x)
      (fun i hi h => (agree_except_wrap x i hi h).symm)
    have hac : ((hits a x v).card : ℝ) ≤ (hits gapProduct x v).card + ((wraps x).card : ℝ) := by
      exact_mod_cast ha
    have hgc : ((hits gapProduct x v).card : ℝ) ≤ (hits a x v).card + ((wraps x).card : ℝ) := by
      exact_mod_cast hg
    have hw := rare_wraps x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have mode_from_unwrapped_margin {x bad good : ℕ} (hm : IsMostFrequent x bad)
      (hgap : ((hits gapProduct x bad).card : ℝ) + 8*Real.sqrt (prime (x+2)) <
        ((hits gapProduct x good).card : ℝ)) : False := by
    have hb := (abs_le.mp (uniform_histogram_error x bad)).2
    have hg := (abs_le.mp (uniform_histogram_error x good)).1
    have hm' : (countA x good : ℝ) ≤ countA x bad := by exact_mod_cast hm good
    linarith

  -- The prime list up to 127 rules out the loss of a raw occurrence of 120.
  have smallPrime_ok (i : Fin 31) : prime (i.val+1) = smallPrime i := by
    have verified : ∀ j : Fin 31, (smallPrime j).Prime ∧ Nat.count Nat.Prime (smallPrime j) = j.val := by
      decide +kernel
    obtain ⟨hp, hc⟩ := verified i
    have h := (smallPrime i).nth_count hp
    rw [hc] at h
    simpa [prime] using h
  have preserves_120 {n : ℕ} (hn : 0 < n) (heq : gapProduct n = 120) : a n = 120 := by
    rw [gap_mod hn, heq]
    apply Nat.mod_eq_of_lt
    by_contra! hsmall
    have h31 := smallPrime_ok (30 : Fin 31)
    have hlast : prime 31 = 127 := h31
    have hn28 : n ≤ 28 := by
      by_contra! hn29
      have hle := prime_mono (show 31 ≤ n+2 by omega)
      omega
    obtain ⟨i, rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
    let j : Fin 28 := ⟨i, by omega⟩
    have excl : ∀ k : Fin 28, (smallPrime (k.val+2)-smallPrime k) *
        (smallPrime (k.val+2)-smallPrime (k.val+1)) ≠ 120 := by decide +kernel
    apply excl j
    have hp := smallPrime_ok (⟨i,by omega⟩ : Fin 31)
    have hr := smallPrime_ok (⟨i+1,by omega⟩ : Fin 31)
    have hq := smallPrime_ok (⟨i+2,by omega⟩ : Fin 31)
    change (prime ((i+2)+1)-prime (i+1)) * (prime ((i+2)+1)-prime ((i+1)+1)) = 120 at heq
    simpa only [hp,hr,hq] using heq
  have raw120_le_actual (x : ℕ) : (hits gapProduct x 120).card ≤ countA x 120 := by
    rw [actual_hits]
    apply card_le_card
    intro i hi
    obtain ⟨hr,hg⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hr, preserves_120 (by omega) hg⟩
  have mode_from_120_margin {x v : ℕ} (hmode : IsMostFrequent x v)
      (margin : ((hits gapProduct x v).card : ℝ) + 4*Real.sqrt (prime (x+2)) <
        ((hits gapProduct x 120).card : ℝ)) : False := by
    have hb := (abs_le.mp (uniform_histogram_error x v)).2
    have hg : ((hits gapProduct x 120).card : ℝ) ≤ countA x 120 := by
      exact_mod_cast raw120_le_actual x
    have hm : (countA x 120 : ℝ) ≤ countA x v := by exact_mod_cast hmode 120
    linarith

  -- Counts grow by at most one per new term.
  have hits_monotone (f : ℕ → ℕ) {x y : ℕ} (h : x ≤ y) (v : ℕ) :
      hits f x v ⊆ hits f y v := by
    intro i hi
    obtain ⟨hr, hf⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le h), hf⟩
  have hits_increment (f : ℕ → ℕ) {x y : ℕ} (_h : x ≤ y) (v : ℕ) :
      (hits f y v).card ≤ (hits f x v).card + (y-x) := by
    have sub : hits f y v ⊆ hits f x v ∪ Ico x y := by
      intro i hi
      obtain ⟨hr,hf⟩ := mem_filter.mp hi
      by_cases early : i < x
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_range.mpr early,hf⟩))
      · exact mem_union.mpr (Or.inr (mem_Ico.mpr ⟨Nat.le_of_not_gt early,mem_range.mp hr⟩))
    simpa only [Nat.card_Ico] using (card_le_card sub).trans (card_union_le _ _)
  have square_checkpoint {x j bad good : ℕ} (lo : j^2 ≤ x) (hi : x < (j+1)^2)
      (hmode : IsMostFrequent x bad)
      (hgap : ((hits gapProduct (j^2) bad).card : ℝ) + ((2*j+1:ℕ):ℝ) +
         (if good=120 then (4:ℝ) else 8)*Real.sqrt (prime ((j+1)^2+2)) <
         ((hits gapProduct (j^2) good).card : ℝ)) : False := by
    have increm := hits_increment gapProduct lo bad
    have distance : x-j^2 ≤ 2*j+1 := by
      have upper : x ≤ j^2 + (2*j+1) := by nlinarith
      omega
    have hb : ((hits gapProduct x bad).card : ℝ) ≤
        (hits gapProduct (j^2) bad).card + ((2*j+1:ℕ):ℝ) := by
      exact_mod_cast increm.trans (Nat.add_le_add_left distance _)
    have hg : ((hits gapProduct (j^2) good).card : ℝ) ≤ (hits gapProduct x good).card := by
      exact_mod_cast card_le_card (hits_monotone gapProduct lo good)
    have hp : Real.sqrt (prime (x+2)) ≤ Real.sqrt (prime ((j+1)^2+2)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast prime_mono (Nat.add_le_add_right hi.le 2))
    by_cases hw : good = 120
    · subst good
      simp only [if_true] at hgap
      exact mode_from_120_margin hmode (by linarith)
    · simp only [if_neg hw] at hgap
      exact mode_from_unwrapped_margin hmode (by linarith)

  intro x hx v hv
  by_contra bad
  by_cases early : x ≤ 10^10
  · exact mode_from_120_margin hv (hfinite x hx early v bad)
  · let j := x.sqrt
    have start : 100000 ≤ j := Nat.le_sqrt'.mpr (by omega)
    obtain ⟨w, _, margin⟩ := htail j start v bad
    exact square_checkpoint (Nat.sqrt_le' x) (Nat.lt_succ_sqrt' x) hv margin

end OMA.R_OeisA182126_conjecture1_R1
