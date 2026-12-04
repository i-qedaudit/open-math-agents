import KaprekarFiberEndpoints
import BalancedDigitProducts

/-! Uniform sharp upper bound on a histogram's multiplicity. -/
namespace KaprekarFiberUpper
open KaprekarImageCodes KaprekarFiberSizes KaprekarFiberFactors KaprekarFiberEndpoints BalancedDigitProducts Finset

def peak (b w : ℕ) :=
  let h := KaprekarFiberFactors.interior b
  let n := w/2-2
  if w<2 ∨ b=2 then 1 else if w<4 then (if b=3 then 1 else 2)
  else if b=3 then 3 else max 3 (max (best h n) (best (min 2 h) n+1))

private theorem pair_cap (x y : ℕ) : ({x,y} : Finset ℕ).card≤2 := by
  by_cases e : x=y <;> simp [e]

private theorem counts_le (p : Multiset ℕ) (s : Finset ℕ) : ∑ j∈s,p.count j ≤ p.card := by
  let t := s∪p.toFinset
  have eq : ∑ j∈t,p.count j=p.card := Multiset.sum_count_eq_card (fun j hj => mem_union_right _ (Multiset.mem_toFinset.mpr hj))
  rw [← eq]; apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left ..)
  intros; omega

private theorem bound_set (p : Multiset ℕ) (s : Finset ℕ) (k n : ℕ) (pos : 0<k) (sz : s.card≤k)
    (cap : p.card≤n) : (∏ j∈s,(p.count j+1))≤best k n := by
  have room : k≤(s∪range k).card := by simpa using Finset.card_le_card (t:=s∪range k) (Finset.subset_union_right (s₁:=s) (s₂:=range k))
  obtain ⟨t,inc,_,card⟩ := Finset.exists_subsuperset_card_eq (t:=s∪range k) (Finset.subset_union_left ..) sz room
  have high := BalancedDigitProducts.bound t (fun j => p.count j) n (card ▸ pos) ((counts_le p t).trans cap)
  rw [card] at high
  exact (Finset.prod_le_prod_of_subset_of_one_le inc (fun _ _ => Nat.zero_le _) (fun _ _ _ => by omega)).trans high

private theorem many_upper {b a d n : ℕ} (base : 4≤b) (pa : 1≤a) (ah : a≤half b) (pd : 1≤d)
    (dh : d≤half b) (p : Multiset ℕ) (rng : ∀ j∈p,lower a d≤j ∧ j<rank b) (cap : p.card≤n) :
    weight b (.many a d p)≤ max 3 (max (best (KaprekarFiberFactors.interior b) n) (best (min 2 (KaprekarFiberFactors.interior b)) n+1)) := by
  let h := KaprekarFiberFactors.interior b
  let s := (Icc (max (a-1) d) h).filter (fun j => j∈p)
  have eq : product p (max (a-1) d) h=∏ j∈s,(p.count j+1) := by
    apply (Finset.prod_subset (Finset.filter_subset ..) _).symm
    intro j hj no
    have jm : j∉p := fun m => no (mem_filter.mpr ⟨hj,m⟩)
    simp [Multiset.count_eq_zero.mpr jm]
  have comp : s ⊆ Icc 1 h := by
    intro j hj; obtain ⟨jj,_⟩ := mem_filter.mp hj; obtain ⟨l,u⟩ := mem_Icc.mp jj; apply mem_Icc.mpr; omega
  have sz : s.card≤h := by simpa using Finset.card_le_card comp
  have pos : 0<h := by unfold h KaprekarFiberFactors.interior half; omega
  rw [many_weight pa ah pd dh rng,eq]
  by_cases extra : d<b-d ∧ a≤d ∧ supported p (a-1) (d-1)
  · have empty : s=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj; obtain ⟨ij,jp⟩ := mem_filter.mp hj
      have rng1 := (mem_Icc.mp ij).1
      have rng2 := (mem_Icc.mp (extra.2.2 (Multiset.mem_toFinset.mpr jp))).2
      omega
    rw [empty,prod_empty,highExtra,if_pos extra]
    unfold lowExtra; split_ifs <;> omega
  · rw [highExtra,if_neg extra,add_zero]
    by_cases low : a<b-a ∧ d≤a ∧ supported p d a
    · rw [lowExtra,if_pos low]
      have within : s ⊆ {a-1,a} := by
        intro j hj; obtain ⟨ij,jp⟩ := mem_filter.mp hj
        have l := (mem_Icc.mp ij).1
        have u := (mem_Icc.mp (low.2.2 (Multiset.mem_toFinset.mpr jp))).2
        simp only [mem_insert,mem_singleton]; omega
      have two : s.card≤2 := (Finset.card_le_card within).trans (pair_cap ..)
      have bound := bound_set p s (min 2 h) n (by omega) (by omega) cap
      dsimp only [h] at bound
      omega
    · rw [lowExtra,if_neg low,add_zero]
      have bound := bound_set p s h n pos sz cap
      dsimp only [h] at bound
      omega

theorem upper {b w : ℕ} (hb : 2≤b) {c : Code} (hc : admissible b w c) : weight b c≤peak b w := by
  cases c with
  | flat => change 1≤peak b w; simp only [peak]; split_ifs <;> omega
  | one j =>
    obtain ⟨w2,jr⟩ := hc
    have bound : (singles b j).card≤2 := (Finset.card_filter_le ..).trans (pair_cap ..)
    change (singles b j).card≤_
    by_cases small : b≤3
    · have one : (singles b j).card=1 := by
        unfold rank at jr
        interval_cases b <;> interval_cases j <;> decide
      rw [one]; simp only [peak]; split_ifs <;> omega
    · simp only [peak]; split_ifs <;> omega
  | many a d p =>
    obtain ⟨pa,ah,pd,dh,rng,cap⟩ := hc
    have wide : 4≤w := by omega
    by_cases bb : b=2
    · subst b
      have a1 : a=1 := by unfold half at ah; omega
      have d1 : d=1 := by unfold half at dh; omega
      subst a; subst d
      rw [many_weight pa ah pd dh rng]
      simp [peak,product,KaprekarFiberFactors.interior,half,lowExtra,highExtra]
    · by_cases bt : b=3
      · subst b
        have a1 : a=1 := by unfold half at ah; omega
        have d1 : d=1 := by unfold half at dh; omega
        subst a; subst d
        rw [many_weight pa ah pd dh rng]
        simp [peak,product,KaprekarFiberFactors.interior,half,show ¬w<2 by omega,show ¬w<4 by omega,lowExtra,highExtra]
        split_ifs <;> omega
      · rw [peak,if_neg (by omega),if_neg (by omega),if_neg bt]
        exact many_upper (by omega) pa ah pd dh p rng (by omega)

end KaprekarFiberUpper
