import KaprekarFiberTotals
import KaprekarFiberEndpoints

/-! Power sums over actual output histograms and a decomposition by their canonical codes. -/
namespace KaprekarMomentImages
open KaprekarHistograms KaprekarImageWords KaprekarImageCodes KaprekarImageUniqueness
open KaprekarImageCounts KaprekarSlotCounts KaprekarFiberHistogram KaprekarFiberSizes KaprekarFiberIntegers
open Finset

noncomputable def moment {b : ℕ} (hb : 2≤b) (pad : Bool) (w k : ℕ) :=
  ∑ h∈(image_finite hb pad w).toFinset, (fiber b pad w h).ncard^k

theorem integer_moment {b : ℕ} (hb : 2≤b) (w k : ℕ) :
    (∑ h∈((image_finite hb false w).subset (integer_image hb w).subset).toFinset,
      (integerFiber b w h).ncard^k) = moment hb false w k := by
  unfold moment
  have eq := integer_image hb w
  simp_rw [← (positional_bijection hb w _).ncard_eq]
  congr 1
  ext h
  simp [eq]

private abbrev Fam := Σ _ : ℕ × ℕ, Multiset ℕ
private abbrev Index := Unit ⊕ (ℕ ⊕ Fam)
private def labelCode : Index → Code
  | .inl _ => .flat
  | .inr (.inl j) => .one j
  | .inr (.inr ⟨(a,d),p⟩) => .many a d p

private theorem labelCode_injective : Function.Injective labelCode := by
  rintro (⟨⟩|j|⟨⟨a,d⟩,p⟩) (⟨⟩|j'|⟨⟨a',d'⟩,p'⟩) eq <;> cases eq <;> rfl

def soloSum (b k : ℕ) := ∑ j∈range (rank b), (KaprekarFiberSizes.singles b j).card^k

def pairSum (b m k a d : ℕ) :=
  ∑ p∈choices (lower a d) (rank b-lower a d) (m-2), weight b (.many a d p)^k

noncomputable def statistic {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) (g : ℕ → ℕ) :=
  ∑ h∈(image_finite hb pad w).toFinset, g (fiber b pad w h).ncard

def singleSum (b : ℕ) (g : ℕ → ℕ) :=
  ∑ j∈range (rank b), g (KaprekarFiberSizes.singles b j).card

def middleSum (b m a d : ℕ) (g : ℕ → ℕ) :=
  ∑ p∈choices (lower a d) (rank b-lower a d) (m-2), g (weight b (.many a d p))

theorem sum_by_codes {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) (g : ℕ → ℕ) :
    statistic hb pad w g = g 1 + (if 1≤w/2 then singleSum b g else 0) +
      if 2≤w/2 then ∑ a∈Icc 1 (half b), ∑ d∈Icc 1 (half b), middleSum b (w/2) a d g else 0 := by
  classical
  let jset := if 2≤w then range (rank b) else ∅
  let pairs := if 4≤w then Icc 1 (half b) ×ˢ Icc 1 (half b) else ∅
  let bags (z : ℕ × ℕ) := choices (lower z.1 z.2) (rank b-lower z.1 z.2) (w/2-2)
  let idx : Finset Index := ({()} : Finset Unit).disjSum (jset.disjSum (pairs.sigma bags))
  have member (i : Index) : i∈idx ↔ admissible b w (labelCode i) := by
    rcases i with u|j|⟨⟨a,d⟩,p⟩
    · cases u; simp [idx,labelCode,admissible]
    · simp only [idx,inr_mem_disjSum,inl_mem_disjSum,labelCode,admissible,jset]
      split <;> simp_all
    · simp only [idx,inr_mem_disjSum,mem_sigma,labelCode,bags,mem_choices,admissible,pairs]
      split
      · simp only [mem_product,mem_Icc]
        constructor
        · rintro ⟨⟨⟨pa,ah⟩,pd,dh⟩,rng,cap⟩
          have lr : lower a d ≤ rank b := by unfold lower rank half at *; omega
          exact ⟨pa,ah,pd,dh,fun j hj => by have := rng j hj; omega,by omega⟩
        · rintro ⟨pa,ah,pd,dh,rng,cap⟩
          have lr : lower a d ≤ rank b := by unfold lower rank half at *; omega
          exact ⟨⟨⟨pa,ah⟩,pd,dh⟩,fun j hj => by have := rng j hj; omega,by omega⟩
      · simp only [notMem_empty,false_and,false_iff,not_and]
        omega
  have e : statistic hb pad w g = ∑ i∈idx, g (weight b (labelCode i)) := by
    symm
    apply sum_bij (fun i _ => value b pad w (labelCode i))
    · intro i hi
      rw [Set.Finite.mem_toFinset]
      exact ((canonical hb pad w _).mpr ⟨_,(member i).mp hi,rfl⟩)
    · intro a ha d hd eq
      exact labelCode_injective (injective hb pad ((member _).mp ha) ((member _).mp hd) eq)
    · intro h hh
      rw [Set.Finite.mem_toFinset] at hh
      obtain ⟨c,hc,rfl⟩ := (canonical hb pad w h).mp hh
      cases c with
      | flat => exact ⟨.inl (),(member _).mpr hc,rfl⟩
      | one j => exact ⟨.inr (.inl j),(member _).mpr hc,rfl⟩
      | many a d p => exact ⟨.inr (.inr ⟨(a,d),p⟩),(member _).mpr hc,rfl⟩
    · intro a ha
      exact congrArg g (count_fiber hb pad ((member a).mp ha)).symm
  rw [e]
  simp only [idx,Finset.sum_disjSum,Finset.sum_singleton,Finset.sum_sigma]
  by_cases wide : 4≤w
  · have one : 2≤w := by omega
    simp [jset,pairs,wide,one,show 1≤w/2 by omega,show 2≤w/2 by omega,Finset.sum_product,
      labelCode,weight,singleSum,middleSum,bags,Nat.add_assoc]
  · have small : ¬2≤w/2 := by omega
    by_cases one : 2≤w
    · simp [jset,pairs,wide,one,small,show 1≤w/2 by omega,labelCode,weight,singleSum]
    · simp [jset,pairs,wide,one,small,show ¬1≤w/2 by omega,labelCode,weight]

theorem by_codes {b : ℕ} (hb : 2≤b) (pad : Bool) (w k : ℕ) :
    moment hb pad w k = 1 + (if 1≤w/2 then soloSum b k else 0) +
      if 2≤w/2 then ∑ a∈Icc 1 (half b), ∑ d∈Icc 1 (half b), pairSum b (w/2) k a d else 0 := by
  simpa only [statistic,singleSum,middleSum,moment,soloSum,pairSum,one_pow] using
    sum_by_codes hb pad w (·^k)

end KaprekarMomentImages
