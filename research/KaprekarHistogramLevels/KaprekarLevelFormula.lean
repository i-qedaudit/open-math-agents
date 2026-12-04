import KaprekarLevelWindows
import KaprekarFiberSpectrum
import KaprekarMomentImages

/-! The exact frequency of every class size for Kaprekar subtraction. -/
namespace KaprekarLevelFormula
open Finset KaprekarImageCodes KaprekarMomentImages KaprekarSlotCounts KaprekarHistograms
open KaprekarImageCounts KaprekarImageWords KaprekarFiberHistogram KaprekarFiberSpectrum
open KaprekarFiberSizes KaprekarFiberIntegers KaprekarFiberEndpoints KaprekarLevelBags KaprekarLevelWindows

def family (b a d n v : ℕ) := combine (fun c j => (windowCount b a d n c j:ℤ)) v

def formula (b m v : ℕ) : ℤ :=
  (hit v 1:ℤ) + (if 1 ≤ m then (singleSum b (hit v):ℤ) else 0) +
    if 2 ≤ m then ∑ a∈Icc 1 (half b), ∑ d∈Icc 1 (half b), family b a d (m-2) v else 0

private theorem pair_formula {b a d : ℕ} (pa : 1≤a) (ah : a≤half b) (pd : 1≤d)
    (dh : d≤half b) (m v : ℕ) :
    (middleSum b m a d (hit v):ℤ)=family b a d (m-2) v := by
  let s:=choices (lower a d) (rank b-lower a d) (m-2)
  have lr : lower a d≤rank b := by unfold lower rank half at *; omega
  have hh (p : Multiset ℕ) (hp : p∈s) :
      (hit v (weight b (.many a d p)):ℤ)=combine (fun c j => (selectedHit b a d c p j:ℤ)) v := by
    have rng := ((mem_choices ..).mp hp).1
    rw [many_weight pa ah pd dh (fun j hj => by have := rng j hj; exact ⟨this.1,by omega⟩)]
    exact point ..
  rw [middleSum,Nat.cast_sum,Finset.sum_congr rfl hh,combine_sum]
  unfold family
  have each (c j) : (∑ p∈s,(selectedHit b a d c p j:ℤ))=(windowCount b a d (m-2) c j:ℤ) := by
    exact_mod_cast window_sum pd lr c (m-2) j
  simp only [each]

theorem level_stat {b : ℕ} (hb : 2≤b) (pad : Bool) (w v : ℕ) :
    (level b pad w v).ncard=statistic hb pad w (hit v) := by
  classical
  let s:=(image_finite hb pad w).toFinset
  have eq : level b pad w v=(s.filter (fun y => (fiber b pad w y).ncard=v) : Set (Hist b)) := by
    ext y
    simp [level,s]
  rw [eq,Set.ncard_coe_finset,Finset.card_filter]
  rfl

theorem exact_level {b : ℕ} (hb : 2≤b) (pad : Bool) (w v : ℕ) :
    ((level b pad w v).ncard:ℤ)=formula b (w/2) v := by
  rw [level_stat hb,sum_by_codes,formula]
  push_cast
  by_cases present : 2≤w/2
  · simp only [present,if_true]
    congr 1
    apply sum_congr rfl; intro a ha
    apply sum_congr rfl; intro d hd
    exact pair_formula (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 _ _
  · simp [present]

theorem exact_integers {b : ℕ} (hb : 2≤b) (w v : ℕ) :
    ({y ∈ integerImage b w | (integerFiber b w y).ncard=v}.ncard:ℤ)=formula b (w/2) v := by
  rw [ordinary_level hb,exact_level hb]

end KaprekarLevelFormula
