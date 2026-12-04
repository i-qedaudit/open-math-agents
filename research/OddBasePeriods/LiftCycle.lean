import LiftDyadic

/-! Assemble the two stages of a cycle and prove its exact period. -/
namespace LiftCycle
open LiftCore LiftBags LiftFamily LiftTail LiftEntry LiftDyadic

def stage (B h i : ℕ) : Bag :=
  uniform B (power i) (B*power h+1-(B-1)*power i)

theorem stage_card {B h i : ℕ} (hi : i≤h) : (stage B h i).card=B*power h+1 := by
  have le := Nat.mul_le_mul (Nat.sub_le B 1) (power_mono hi)
  rw [stage,uniform_card]
  omega

private theorem lower_count_one {B : ℕ} (hb : 2≤B) : (bag (lower B)).count 1=1 := by
  have mem := (lower_mem (B:=B) (by omega) 1).mpr (by omega)
  have nd := (labels_order 1 (B-1)).imp (fun h => ne_of_lt h)
  rw [Multiset.coe_count]
  exact List.count_eq_one_of_mem (l:=lower B) nd mem

theorem stage_one {B : ℕ} (hb : 2≤B) (h i : ℕ) : (stage B h i).count 1=power i := by
  have ne : (1:ℤ)≠B := by omega
  simp [stage,uniform,Multiset.count_nsmul,lower_count_one hb,ne]

theorem stage_top {B : ℕ} (hb : 2≤B) (h i : ℕ) (hi : i≤h) :
    power h+1≤(stage B h i).count (B:ℤ) := by
  have le := Nat.mul_le_mul_left (B-1) (power_mono hi)
  have eq : B*power h=(B-1)*power h+power h := by
    calc B*power h=((B-1)+1)*power h := by rw [Nat.sub_add_cancel (by omega)]
         _ = _ := by ring
  rw [stage,uniform_top (by omega)]
  omega

theorem stage_advance {B h i : ℕ} (hb : 2≤B) (hi : i<h) :
    ready B (stage B h i) ∧ advance B (stage B h i)=stage B h (i+1) := by
  let a := power i
  let z := B*power h+1-(B-1)*(2*a)
  have small : (B-1)*(2*a)≤B*power h := Nat.mul_le_mul (Nat.sub_le B 1)
    ((power_succ i) ▸ power_mono (i:=i+1) (by omega))
  have split : B*power h+1-(B-1)*a=(B-1)*a+z := by
    dsimp [z]
    rw [show (B-1)*(2*a)=2*((B-1)*a) by ring] at small ⊢
    omega
  have rule := dominant hb (a:=a) (by dsimp [a]; have := power_ge i; omega) z
  simpa only [stage,← split,power_succ,a,z] using rule

theorem stage_packed {B : ℕ} (hb : 2≤B) (h : ℕ) : stage B h h=packed B (power h-2) := by
  have q := power_ge h
  rw [packed_eq (by omega),stage, Nat.sub_add_cancel q]
  have eq : B*power h=(B-1)*power h+power h := calc
    _ = ((B-1)+1)*power h := by rw [Nat.sub_add_cancel (by omega)]
    _ = _ := by ring
  congr 1
  omega

theorem stage_iter {B h i : ℕ} (hb : 2≤B) (hi : i≤h) :
    (advance B)^[i] (stage B h 0)=stage B h i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih (by omega),(stage_advance hb (by omega : i<h)).2]

def tailState (v h j : ℕ) := baseCounts (power v)+pushed (power v) (excess (power v) (power h-2)) j

private theorem entry_return (v h : ℕ) :
    (advance (power v))^[h+1] (stage (power v) h 0)=tailState v h 0 := by
  let B := power v
  let q := power h-2
  have valid : ∀ d∈excess B q, 1≤d ∧ d≤B := by
    intro d hd
    have x := excess_digits (power_ge v) (power_even v) q hd
    exact ⟨x.1,x.2.1⟩
  rw [Function.iterate_succ_apply',stage_iter (power_ge v) (le_refl h),stage_packed (power_ge v),
    (packed_step (power_ge v) (power_even v) _).2,tailState,pushed_zero valid]

private theorem symmetric_iter (B : ℕ) (x : Bag) {m : ℕ} (hm : 0 < m) :
    symmetric B ((advance B)^[m] x) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Function.iterate_succ_apply']
  exact advance_sym B _

theorem tail_iter (v h j : ℕ) (hj : j≤v+1) :
    (advance (power v))^[h+1+j] (stage (power v) h 0)=tailState v h j := by
  induction j with
  | zero => exact entry_return v h
  | succ j ih =>
    have earlier := ih (by omega)
    have sy := symmetric_iter (power v) (stage (power v) h 0) (by omega : 0 < h+1+j)
    rw [earlier] at sy
    have rule := (tail_rule (power_ge v) (power_even v) (fun _ hd => before v (power h-2) j (by omega) hd) sy).2
    rw [show h+1+(j+1)=(h+1+j)+1 by omega,Function.iterate_succ_apply',earlier,tailState,rule]
    exact congrArg (baseCounts (power v)+·) (pushed_succ _ _ j)

private theorem tail_final (v h : ℕ) : tailState v h (v+1)=stage (power v) h 0 := by
  let B := power v
  let Q := power h
  have hb : 2≤B := power_ge v
  have hq : 2≤Q := power_ge h
  rw [tailState,after,stage,power_zero]
  change (2 • bag (lower B) + (1:ℕ) • {(B:ℤ)}) + (B*(Q-2)+2) • {(B:ℤ)} =
    2 • bag (lower B) + (B*Q+1-(B-1)*2) • {(B:ℤ)}
  rw [add_assoc,← add_nsmul]
  have split : B*Q=B*(Q-2)+2*B := calc
    _ = B*((Q-2)+2) := by rw [Nat.sub_add_cancel hq]
    _ = _ := by ring
  congr 2
  omega

theorem cycle (v h : ℕ) :
    let B := power v
    let x := stage B h 0
    (∀ i, ready B ((advance B)^[i] x)) ∧
      Function.IsPeriodicPt (advance B) (h+v+2) x ∧
      Function.minimalPeriod (advance B) x=h+v+2 := by
  let B := power v
  let x := stage B h 0
  have hb : 2≤B := power_ge v
  have ret : Function.IsPeriodicPt (advance B) (h+v+2) x := by
    change (advance B)^[h+v+2] x=x
    rw [show h+v+2=h+1+(v+1) by omega]
    exact (tail_iter v h (v+1) (le_refl _)).trans (tail_final v h)
  have short (i : ℕ) (lt : i<h+v+2) : ready B ((advance B)^[i] x) := by
    by_cases le : i≤h
    · change ready B ((advance B)^[i] (stage B h 0))
      rw [stage_iter hb le]
      by_cases eq : i=h
      · rw [eq,stage_packed hb]
        exact (packed_step hb (power_even v) _).1
      · exact (stage_advance hb (by omega : i<h)).1
    · let j := i-(h+1)
      have ix : i=h+1+j := by dsimp [j]; omega
      have jv : j≤v := by omega
      have sy := symmetric_iter B x (by omega : 0 < i)
      have eq : (advance B)^[i] x=tailState v h j := ix ▸ tail_iter v h j (by omega)
      rw [eq] at sy ⊢
      exact (tail_rule hb (power_even v) (fun _ hd => before v _ j jv hd) sy).1
  refine ⟨fun i => (ret.iterate_mod_apply i) ▸ short _ (Nat.mod_lt _ (by omega)),ret,?_⟩
  have len := ret.minimalPeriod_le (by omega)
  apply Nat.le_antisymm len
  by_contra! lt
  let i := Function.minimalPeriod (advance B) x
  have pos : 0 < i := ret.minimalPeriod_pos (by omega)
  have same : (advance B)^[i] x=x := Function.isPeriodicPt_minimalPeriod _ _
  change i<h+v+2 at lt
  by_cases le : i≤h
  · have eq := (stage_iter hb le).symm.trans same
    have cnt := congrArg (Multiset.count (1:ℤ)) eq
    change (stage B h i).count 1=(stage B h 0).count 1 at cnt
    rw [stage_one hb,stage_one hb,power_zero] at cnt
    have more := power_mono (i:=1) (j:=i) (by omega)
    change 4≤power i at more
    omega
  · let j := i-(h+1)
    have ix : i=h+1+j := by dsimp [j]; omega
    have jv : j≤v := by omega
    have eq := (tail_iter v h j (by omega)).symm
    rw [← ix,same] at eq
    have cnt := congrArg (Multiset.count (B:ℤ)) eq
    have miss : (B:ℤ) ∉ pushed B (excess B (power h-2)) j :=
      fun hd => (lt_irrefl (B:ℤ)) (before v (power h-2) j jv hd).2
    change (baseCounts B+pushed B (excess B (power h-2)) j).count (B:ℤ)=(stage B h 0).count (B:ℤ) at cnt
    rw [Multiset.count_add,Multiset.count_eq_zero_of_notMem miss,base_top (by omega)] at cnt
    have bound := stage_top hb h 0 (by omega)
    have q := power_ge h
    omega

end LiftCycle
