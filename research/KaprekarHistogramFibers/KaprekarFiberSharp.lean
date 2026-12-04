import KaprekarFiberUpper
import KaprekarFiberIntegers

/-! Balanced occupancies and explicit endpoint choices attain the bound in every base and width. -/
namespace KaprekarFiberSharp
open BalancedDigitProducts KaprekarImageCodes KaprekarImageWords KaprekarFiberFactors KaprekarFiberEndpoints
open KaprekarFiberUpper KaprekarFiberIntegers KaprekarFiberSizes KaprekarFiberHistogram Finset

def bag (k n : ℕ) : Multiset ℕ := ∑ i∈range k, Multiset.replicate (part k n i) (i+1)

private theorem bag_card {k n : ℕ} (hk : 0<k) : (bag k n).card=n := by
  simp only [bag,Multiset.card_sum,Multiset.card_replicate,parts_sum hk]

private theorem bag_support (k n : ℕ) : supported (bag k n) 1 k := by
  intro j hj
  have h := Multiset.mem_toFinset.mp hj
  obtain ⟨i,hi,rep⟩ := Multiset.mem_sum.mp h
  have e := Multiset.eq_of_mem_replicate rep
  exact Finset.mem_Icc.mpr (by have := mem_range.mp hi; omega)

private theorem bag_count {k n i : ℕ} (hi : i<k) : (bag k n).count (i+1)=part k n i := by
  simp [bag,Multiset.count_sum',Multiset.count_replicate,hi]

private theorem bag_product {k n h : ℕ} (hk : 0<k) (kh : k≤h) : product (bag k n) 1 h=best k n := by
  have sub : Icc 1 k⊆Icc 1 h := fun j hj => mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans kh⟩
  unfold product
  rw [← Finset.prod_subset sub (fun j _ nj => by
    have m : j∉bag k n := fun hj => nj (bag_support k n (Multiset.mem_toFinset.mpr hj))
    simp [Multiset.count_eq_zero.mpr m])]
  change (∏ j∈Ico 1 (k+1), _) = _
  rw [Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  rw [← parts_prod (n:=n) hk]
  apply prod_congr rfl
  intro i hi; rw [Nat.add_comm 1,bag_count (mem_range.mp hi)]

private theorem three {b w : ℕ} (base : 3≤b) (width : 4≤w) :
    ∃ c, admissible b w c ∧ 3≤weight b c := by
  have ah : 1≤half b := by unfold half; omega
  have rng : ∀ j∈(0:Multiset ℕ), lower 1 1≤j ∧ j<rank b := by simp
  refine ⟨.many 1 1 0,⟨by omega,ah,by omega,ah,rng,by simpa using width⟩,?_⟩
  rw [many_weight (by omega) ah (by omega) ah rng]
  simp [product,lowExtra,highExtra,supported,show 1<b-1 by omega]

private theorem balanced_code {b w k a : ℕ} (base : 4≤b) (width : 4≤w) (kp : 0<k)
    (kh : k≤KaprekarFiberFactors.interior b) (pa : 1≤a) (atwo : a≤2) (ah : a≤half b) :
    let n := w/2-2
    let p := bag k n
    admissible b w (.many a 1 p) ∧
      weight b (.many a 1 p)=best k n+lowExtra b a 1 p+highExtra b a 1 p := by
  let n := w/2-2
  let p := bag k n
  have dh : 1≤half b := by unfold half; omega
  have rng : ∀ j∈p, lower a 1≤j ∧ j<rank b := by
    intro j hj
    obtain ⟨l,u⟩ := mem_Icc.mp (bag_support k n (Multiset.mem_toFinset.mpr hj))
    unfold lower rank KaprekarFiberFactors.interior half at *; omega
  have cap : 2*(p.card+2)≤w := by change 2*((bag k n).card+2)≤w; rw [bag_card kp]; unfold n; omega
  refine ⟨⟨pa,ah,by omega,dh,rng,cap⟩,?_⟩
  rw [many_weight pa ah (by omega) dh rng,show max (a-1) 1=1 by omega,bag_product kp kh]

private theorem join_witness {b w x y : ℕ} (a : ∃ c, admissible b w c ∧ x≤weight b c)
    (b' : ∃ c, admissible b w c ∧ y≤weight b c) :
    ∃ c, admissible b w c ∧ max x y≤weight b c := by
  by_cases le : x≤y
  · simpa only [max_eq_right le] using b'
  · simpa only [max_eq_left (by omega : y≤x)] using a

theorem sharp {b w : ℕ} (hb : 2≤b) : ∃ c, admissible b w c ∧ weight b c=peak b w := by
  suffices reach : ∃ c, admissible b w c ∧ peak b w≤weight b c by
    obtain ⟨c,ok,lo⟩ := reach; exact ⟨c,ok,(upper hb ok).antisymm lo⟩
  by_cases early : w<2 ∨ b=2
  · exact ⟨.flat,trivial,by rw [peak,if_pos early]; exact le_rfl⟩
  by_cases width : w<4
  · by_cases tiny : b=3
    · exact ⟨.flat,trivial,by rw [peak,if_neg early,if_pos width,if_pos tiny]; exact le_rfl⟩
    · refine ⟨.one 1,⟨by omega,by unfold rank; omega⟩,?_⟩
      have ne : 2≠b-1 := by omega
      have eq : singles b 1 = {2,b-1} := by
        ext j; simp only [singles,mem_filter,mem_insert,mem_singleton]; omega
      rw [peak,if_neg early,if_pos width,if_neg tiny,weight,eq]; simp [ne]
  rw [peak,if_neg early,if_neg width]
  by_cases tiny : b=3
  · rw [if_pos tiny]; exact three (by omega) (by omega)
  rw [if_neg tiny]
  let h := KaprekarFiberFactors.interior b
  let k := min 2 h
  let n := w/2-2
  have base : 4≤b := by omega
  have hp : 0<h := by unfold h KaprekarFiberFactors.interior half; omega
  have dh : 1≤half b := by unfold half; omega
  have kp : 0<k := by unfold k; omega
  have kh : k≤h := min_le_right ..
  have ah : k≤half b := by unfold h KaprekarFiberFactors.interior at kh; omega
  apply join_witness (three (by omega) (by omega))
  apply join_witness
  · obtain ⟨ok,wt⟩ := balanced_code (b:=b) (w:=w) (k:=h) (a:=1) base (by omega) hp le_rfl (by omega) (by omega) dh
    exact ⟨_,ok,wt ▸ Nat.le_add_right_of_le (Nat.le_add_right ..)⟩
  · obtain ⟨ok,wt⟩ := balanced_code (b:=b) (w:=w) (k:=k) (a:=k) base (by omega) kp kh kp (min_le_left ..) ah
    have extra : lowExtra b k 1 (bag k n)=1 := by
      have lt : k<b-k := by unfold h KaprekarFiberFactors.interior half at kh; omega
      unfold lowExtra
      exact if_pos ⟨lt,kp,bag_support k n⟩
    refine ⟨_,ok,?_⟩
    change best k n+1≤weight b (.many k 1 (bag k n))
    rw [wt,extra]; exact Nat.le_add_right ..

theorem largest_words {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) :
    IsGreatest ((fun h => (fiber b pad w h).ncard) '' wordImage b pad w) (peak b w) := by
  obtain ⟨c,ok,eq⟩ := sharp (w:=w) hb
  refine ⟨⟨value b pad w c,(canonical hb pad w _).mpr ⟨c,ok,rfl⟩,(count_fiber hb pad ok).trans eq⟩,?_⟩
  rintro _ ⟨h,hh,rfl⟩
  obtain ⟨d,hd,rfl⟩ := (canonical hb pad w h).mp hh
  exact (count_fiber hb pad hd).trans_le (upper hb hd)

theorem largest_integers {b : ℕ} (hb : 2≤b) (w : ℕ) :
    IsGreatest ((fun h => (integerFiber b w h).ncard) '' integerImage b w) (peak b w) := by
  rw [integer_image hb]
  obtain ⟨c,hc,eq⟩ := sharp (w:=w) hb
  refine ⟨⟨value b false w c,(canonical hb false w _).mpr ⟨c,hc,rfl⟩,(count_integers hb hc).trans eq⟩,?_⟩
  rintro _ ⟨h,hh,rfl⟩
  obtain ⟨d,hd,rfl⟩ := (canonical hb false w h).mp hh
  exact (count_integers hb hd).trans_le (upper hb hd)

end KaprekarFiberSharp
