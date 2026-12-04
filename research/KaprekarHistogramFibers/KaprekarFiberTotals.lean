import KaprekarFiberSharp
import KaprekarImageFormula
import KaprekarSlotCounts

/-! Total numbers of distinct results and the mean size of a histogram fiber. -/
namespace KaprekarFiberTotals
open KaprekarRawGaps KaprekarFiberWords KaprekarFiberReadback KaprekarFiberHistogram KaprekarFiberIntegers
open KaprekarSlotCounts KaprekarImageCodes KaprekarImageWords KaprekarImageFormula KaprekarImageCounts
open KaprekarWidth KaprekarNatural KaprekarDigits KaprekarHistograms

private theorem raw_bags {b : ℕ} (hb : 2≤b) (w : ℕ) :
    Set.BijOn (fun c : Code => (gaps c : Multiset ℕ)) {c | rawOk b w c} (choices 1 (b-1) (w/2)) := by
  have endp : 1+(b-1)=b := by omega
  constructor
  · intro c hc
    obtain ⟨_,bound,cap⟩ := allowed_gaps hc
    apply (mem_choices ..).mpr
    exact ⟨fun j hj => by rw [endp]; exact bound j hj,by simpa only [Multiset.coe_card] using (show (gaps c).length≤w/2 by omega)⟩
  constructor
  · intro c hc d hd e
    apply gaps_injective
    exact (Multiset.coe_eq_coe.mp e).eq_of_pairwise' (allowed_gaps hc).1 (allowed_gaps hd).1
  · intro p hp
    obtain ⟨rng,lim⟩ := (mem_choices ..).mp hp
    let l := p.sort (·≥·)
    have ok : allowed b w l := by
      refine ⟨Multiset.pairwise_sort ..,?_,?_⟩
      · intro j hj; simpa only [endp] using rng j ((Multiset.mem_sort (·≥·)).mp hj)
      · have len : l.length=p.card := Multiset.length_sort ..
        omega
    obtain ⟨c,hc,e⟩ := of_allowed ok
    exact ⟨c,hc,(congrArg (fun x : List ℕ => (x : Multiset ℕ)) e).trans (Multiset.sort_eq ..)⟩

theorem output_finite {b : ℕ} (hb : 2≤b) (w : ℕ) : (outputs b w).Finite :=
  (display_bijective hb w).finite_iff_finite.mp ((raw_bags hb w).finite_iff_finite.mpr (Finset.finite_toSet _))

theorem total_values {b : ℕ} (hb : 2≤b) (w : ℕ) :
    (outputs b w).ncard=(w/2+(b-1)).choose (b-1) := by
  rw [← (display_bijective hb w).ncard_eq,(raw_bags hb w).ncard_eq,Set.ncard_coe_finset,card_choices]

def integerValues (b w : ℕ) := {m : ℕ | ∃ n : ℕ, (b.digits n).length=w ∧ step b n=m}

theorem total_integers {b : ℕ} (hb : 2≤b) (w : ℕ) :
    (integerValues b w).ncard=(w/2+(b-1)).choose (b-1) := by
  have bij : Set.BijOn (number b) (outputs b w) (integerValues b w) := by
    refine ⟨fun y hy => ((positional_bijection hb w (look b false y)).mapsTo ⟨hy,rfl⟩).1,positional_injective hb w,?_⟩
    intro m hm
    obtain ⟨y,hy,e⟩ := (positional_bijection hb w (encode b m)).surjOn ⟨hm,rfl⟩
    exact ⟨y,hy.1,e⟩
  rw [← bij.ncard_eq,total_values hb]

theorem sum_fibers {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) :
    (∑ h∈(image_finite hb pad w).toFinset, (fiber b pad w h).ncard)=(w/2+(b-1)).choose (b-1) := by
  classical
  let s := (output_finite hb w).toFinset
  let t := (image_finite hb pad w).toFinset
  have all : (s : Set (List ℤ)).MapsTo (look b pad) t := by
    intro y hy
    have hi : y∈outputs b w := by simpa only [s,Finset.mem_coe,Set.Finite.mem_toFinset] using hy
    obtain ⟨v,vv,sz,rfl⟩ := hi
    change look b pad (fixed b v)∈(image_finite hb pad w).toFinset
    rw [Set.Finite.mem_toFinset]
    exact ⟨v,vv,sz,by cases pad <;> rfl⟩
  have eq (h : Hist b) : fiber b pad w h = (s.filter (fun y => look b pad y=h) : Set (List ℤ)) := by
    ext y; simp [fiber,s]
  simp_rw [eq,Set.ncard_coe_finset]
  rw [← Finset.card_eq_sum_card_fiberwise all]
  exact (Set.ncard_eq_toFinset_card _ (output_finite hb w)).symm.trans (total_values hb w)

theorem mean_size {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) :
    ((∑ h∈(image_finite hb pad w).toFinset, (fiber b pad w h).ncard : ℕ) : ℚ) / (wordImage b pad w).ncard =
      (((w/2+(b-1)).choose (b-1) : ℕ) : ℚ) / formula b (w/2) := by
  rw [sum_fibers hb,exhaustive_formula hb]

end KaprekarFiberTotals
