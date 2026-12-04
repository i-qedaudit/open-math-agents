import PositiveCoreCuts
import LiftResults

/-! Every original dyadic block in the every-period construction has no complementary internal cuts. -/
namespace DyadicCycleCuts
open LiftCore LiftBags LiftFamily LiftTail LiftDyadic LiftCycle LiftOrbit LiftRegular
open KaprekarCutPairs KaprekarCoreCuts

private theorem lower_count {B j : ℕ} (lo : 0<j) (hi : j<B) : (bag (lower B)).count (j:ℤ)=1 := by
  rw [Multiset.coe_count]
  exact List.count_eq_one_of_mem ((labels_order 1 (B-1)).imp (fun h => ne_of_lt h))
    ((lower_mem (B:=B) (by omega) _).mpr (by omega))

theorem initial (v h i : ℕ) (lim : i≤h) :
    let B := power v
    let x := stage B h i
    pairs B x.card (corePrefix x)=∅ := by
  let B := power v
  have hb : 2≤B := power_ge v
  have safe := (cycle v h).1 i
  rw [stage_iter hb lim] at safe
  apply PositiveCoreCuts.even_clean safe.1
  · intro j lo hi
    change 0<j at lo
    change j<B at hi
    have eq : (stage B h i).count (j:ℤ)=power i := by
      simp [stage,uniform,Multiset.count_nsmul,lower_count lo hi,show j≠B by omega]
    rw [eq,power_even]
  · rw [stage_card lim,Nat.add_mod,Nat.mul_mod,power_even]
    simp

theorem tail (v h j : ℕ) (lim : j≤v) :
    let B := power v
    let x := tailState v h j
    pairs B x.card (corePrefix x)=∅ := by
  let B := power v
  let x := stage B h 0
  let e := pushed B (LiftEntry.excess B (power h-2)) j
  have hb : 2≤B := power_ge v
  have eq := tail_iter v h j (by omega)
  have safe := (cycle v h).1 (h+1+j)
  rw [eq] at safe
  have sy : symmetric B ((advance B)^[h+1+j] x) := by
    rw [show h+1+j=(h+j)+1 by omega,Function.iterate_succ_apply']
    exact advance_sym B _
  change (advance B)^[h+1+j] x=tailState v h j at eq
  rw [eq] at sy
  have miss : (B:ℤ)∉e := fun hd => (lt_irrefl (B:ℤ)) (before v (power h-2) j lim hd).2
  apply PositiveCoreCuts.symmetric_clean (by omega : 0<B) safe.1 sy
  · change (baseCounts B+e).count (B:ℤ)=1
    rw [Multiset.count_add,base_top (by omega),Multiset.count_eq_zero_of_notMem miss,Nat.add_zero]
  · intro i lo hi
    change i<B at hi
    change 2≤(baseCounts B+e).count (i:ℤ)
    simp [baseCounts,uniform,Multiset.count_nsmul,lower_count lo hi]
    omega

theorem orbit (v h j : ℕ) :
    let B := power v
    let x := (advance B)^[j] (stage B h 0)
    pairs B x.card (corePrefix x)=∅ := by
  let B := power v
  obtain ⟨_,ret,_⟩ := cycle v h
  dsimp only
  rw [←ret.iterate_mod_apply j]
  let r := j%(h+v+2)
  have lt : r<h+v+2 := Nat.mod_lt _ (by omega)
  change pairs B ((advance B)^[r] (stage B h 0)).card (corePrefix ((advance B)^[r] (stage B h 0)))=∅
  by_cases early : r≤h
  · rw [stage_iter (power_ge v) early]
    exact initial v h r early
  · let i := r-(h+1)
    have ix : r=h+1+i := by dsimp [i]; omega
    have endpt : i≤v := by omega
    rw [ix,tail_iter v h i (by omega)]
    exact tail v h i endpt

theorem advance_card (B : ℤ) (x : Bag) : (advance B x).card=x.card := by
  simp [advance,reduced,diffs,asc]

theorem iterate_card (B : ℤ) (x : Bag) (j : ℕ) : ((advance B)^[j] x).card=x.card := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',advance_card,ih]

theorem orbit_card (v h j : ℕ) :
    let B := power v
    ((advance B)^[j] (stage B h 0)).card=2^(h+v+2)+1 := by
  dsimp only
  rw [iterate_card,stage_card (by omega),product]

end DyadicCycleCuts
