import PositiveCoreCuts
import NineResults

/-! Base-nine cuts of the second primitive cycle, before changing the base. -/
namespace NineCumulativeCuts
open KaprekarCutPairs KaprekarCoreCuts NineTable LiftCore LiftBags

private theorem prefix_copies (n : ℕ) (d : ℤ) (i : ℕ) :
    (n • ({d}:Bag)).countP (fun a => a≤(i:ℤ))=if d≤(i:ℤ) then n else 0 := by
  rw [←bag_replicate,Multiset.coe_countP,List.countP_replicate]
  simp

private theorem through (a b c d e i : ℕ) :
    corePrefix (profile a b c d e) i=
      (if 1 ≤ i then a else 0)+(if 2 ≤ i then b else 0)+(if 3 ≤ i then c else 0)+(if 4 ≤ i then d else 0)+
      (if 5 ≤ i then c else 0)+(if 6 ≤ i then b else 0)+(if 7 ≤ i then a else 0)+(if 8 ≤ i then e else 0) := by
  simp only [corePrefix,profile,Multiset.countP_add,prefix_copies]
  norm_cast

private theorem table {x : Bag} {p q r s c : ℕ} (form : x=profile p q r s c) (i j : ℕ)
    (ij : i≤j) (upper : j<8) :
    (i,j)∈pairs 8 x.card (corePrefix x) ↔
    corePrefix (profile p q r s c) i+corePrefix (profile p q r s c) j=2*(p+q+r)+s+c := by
  rw [form,mem_pairs,card_profile]
  simp only [ij,upper,true_and]

set_option maxHeartbeats 1000000 in
theorem first_pairs (q : ℕ) (pos : 0<q) :
    let x := first q
    pairs 8 x.card (corePrefix x)={(5,7)} := by
  ext ⟨i,j⟩
  by_cases ok : i≤j ∧ j<8
  · have jb : j<8 := ok.2
    have ib : i<8 := by omega
    rw [table (show first q=_ from rfl) i j ok.1 ok.2,through,through]
    interval_cases i <;> interval_cases j <;> norm_num at * <;> omega
  · rw [mem_pairs,Finset.mem_singleton,Prod.mk.injEq]
    omega

private theorem empty_for {p q r s c : ℕ} (avoid : ∀ i j : ℕ, i≤j → j<8 →
    corePrefix (profile p q r s c) i+corePrefix (profile p q r s c) j≠2*(p+q+r)+s+c) :
    let x := profile p q r s c
    pairs 8 x.card (corePrefix x)=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨i,j⟩ h
  obtain ⟨le,up,_⟩ := mem_pairs.mp h
  exact avoid i j le up ((table rfl i j le up).mp h)

set_option maxHeartbeats 1000000 in
theorem second_pairs (q : ℕ) (pos : 0<q) :
    let x := second q
    pairs 8 x.card (corePrefix x)=∅ := by
  apply empty_for
  intro i j ij jb
  have ib : i<8 := by omega
  rw [through,through]
  interval_cases i <;> interval_cases j <;> norm_num at * <;> omega

set_option maxHeartbeats 1000000 in
theorem scale_pairs {q p : ℕ} (pos : 0<p) (room : p≤q) :
    let x := scale q p
    pairs 8 x.card (corePrefix x)=∅ := by
  apply empty_for
  intro i j ij jb
  have ib : i<8 := by omega
  rw [through,through]
  interval_cases i <;> interval_cases j <;> norm_num at * <;> omega

set_option maxHeartbeats 1000000 in
theorem fourth_pairs (q : ℕ) (pos : 0<q) :
    let x := fourth q
    pairs 8 x.card (corePrefix x)=∅ := by
  apply empty_for
  intro i j ij jb
  have ib : i<8 := by omega
  rw [through,through]
  interval_cases i <;> interval_cases j <;> norm_num at * <;> omega

set_option maxHeartbeats 1000000 in
theorem fifth_pairs (q : ℕ) (pos : 0<q) :
    let x := fifth q
    pairs 8 x.card (corePrefix x)=∅ := by
  apply empty_for
  intro i j ij jb
  have ib : i<8 := by omega
  rw [through,through]
  interval_cases i <;> interval_cases j <;> norm_num at * <;> omega

end NineCumulativeCuts
