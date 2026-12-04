import KaprekarLevelSlots
import KaprekarMomentBags

/-! Count bounded multisets having a prescribed product of shifted multiplicities. -/
namespace KaprekarLevelBags
open Finset Finset.HasAntidiagonal KaprekarMultiplicityKernels KaprekarLevelSlots
open KaprekarMomentBags KaprekarSlotCounts KaprekarMultiplicityRecurrence

def block (lo q : ℕ) (u : Finset ℕ) := Ico lo (lo+q) ∩ u
def score (s : Finset ℕ) (p : Multiset ℕ) := ∏ j∈s, (p.count j+1)
def hit (v x : ℕ) : ℕ := if x=v then 1 else 0

private theorem append_score (lo q k : ℕ) (u : Finset ℕ) (p : Multiset ℕ) :
    score (block lo q u) (Multiset.replicate k (lo+q)+p)=score (block lo q u) p := by
  apply prod_congr rfl
  intro j hj
  have bd := (mem_Ico.mp (mem_inter.mp hj).1).2
  simp only [Multiset.count_add,Multiset.count_replicate,if_neg (show lo+q≠j by omega),zero_add]

private theorem divided (d x v : ℕ) (pd : 0<d) (px : 0<x) :
    hit v (d*x)=if d∣v ∧ v≠0 then hit (v/d) x else 0 := by
  by_cases ok : d∣v ∧ v≠0
  · have eq : d*x=v ↔ x=v/d := by
      constructor
      · rintro rfl; rw [Nat.mul_div_cancel_left _ pd]
      · rintro rfl; exact Nat.mul_div_cancel' ok.1
    simp [hit,ok,eq]
  · have ne : d*x≠v := by rintro rfl; exact ok ⟨dvd_mul_right _ _,by positivity⟩
    simp [hit,ok,ne]

theorem bag_count (lo q : ℕ) (u : Finset ℕ) (n v : ℕ) :
    (∑ p∈choices lo q n, hit v (score (block lo q u) p)) =
      count (block lo q u).card (q-(block lo q u).card) n v := by
  induction q generalizing n v with
  | zero =>
    simp [choices,score,block,no_factors,hit,eq_comm]
  | succ q ih =>
    let x:=lo+q
    let s:=block lo q u
    have absent : x∉s := fun h => lt_irrefl _ (mem_Ico.mp (mem_inter.mp h).1).2
    have enough : s.card≤q := by
      have sub : s ⊆ Ico lo (lo+q) := inter_subset_left
      simpa using card_le_card sub
    have shape : block lo (q+1) u=if x∈u then insert x s else s := by
      ext j
      rw [block,show lo+(q+1)=(lo+q)+1 by omega,Nat.Ico_succ_right_eq_insert_Ico (by omega)]
      by_cases h : x∈u
      · simp only [if_pos h,mem_insert,mem_inter,s,block,x] at *
        grind
      · simp only [if_neg h,mem_insert,mem_inter,s,block,x] at *
        grind
    rw [split_last,shape]
    by_cases active : x∈u
    · rw [if_pos active,Finset.card_insert_of_notMem absent,Nat.add_sub_add_right,product_slot]
      apply sum_congr rfl
      intro z _
      by_cases ok : z.1+1∣v ∧ v≠0
      · rw [if_pos ok,← ih z.2 (v/(z.1+1))]
        apply sum_congr rfl
        intro p hp
        have none : x∉p := fun h => lt_irrefl _ (((mem_choices ..).mp hp).1 x h).2
        rw [score,Finset.prod_insert absent]
        change hit v (((_+p).count x+1)*score s (Multiset.replicate z.1 x+p))=_
        rw [append_score,Multiset.count_add,Multiset.count_replicate_self,Multiset.count_eq_zero.mpr none,
          Nat.add_zero,divided _ _ _ (by omega) (by unfold score; positivity),if_pos ok]
      · rw [if_neg ok]
        apply sum_eq_zero
        intro p hp
        have none : x∉p := fun h => lt_irrefl _ (((mem_choices ..).mp hp).1 x h).2
        rw [score,Finset.prod_insert absent]
        change hit v (((_+p).count x+1)*score s (Multiset.replicate z.1 x+p))=0
        rw [append_score,Multiset.count_add,Multiset.count_replicate_self,Multiset.count_eq_zero.mpr none,
          Nat.add_zero,divided _ _ _ (by omega) (by unfold score; positivity),if_neg ok]
    · rw [if_neg active,show q+1-s.card=q-s.card+1 by omega,free_slot]
      apply sum_congr rfl
      intro z _
      rw [← ih z.2 v]
      apply sum_congr rfl
      intro p _
      rw [append_score]

end KaprekarLevelBags
