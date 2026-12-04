import NineOrbit
import FixedCounter

/-! Cumulative counts at the first and last blocks after an odd change of base. -/
namespace NineLift
open LiftCore LiftBags LiftLayers LiftOrbit NineTable

private theorem layers_succ (B : ℤ) (t : ℕ) (u : Word) :
    layers B (t+1) u=layers B t u++u.map (fun d => (t:ℤ)*B+d) := by
  rw [layers,List.finRange_succ_last,List.flatMap_append,List.flatMap_map]
  simp [layers]

private theorem low_count {u : Word} (bd : bounded 8 u) (t : ℕ) :
    (layers 8 (t+1) u).countP (fun d => decide (d≤5))=u.countP (fun d => decide (d≤5)) := by
  induction t with
  | zero => simp [layers,List.finRange_succ]
  | succ t ih =>
    rw [layers_succ,List.countP_append,ih]
    refine Nat.add_zero _ ▸ congrArg (_+·) (List.countP_eq_zero.mpr ?_)
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have bound := bd a ha
    simp only [decide_eq_true_eq]
    push_cast
    omega

private theorem high_count {u : Word} (bd : bounded 8 u) (t : ℕ) :
    (layers 8 (t+1) u).countP (fun d => decide (((t:ℤ)+1)*8≤d))=u.countP (fun d => decide (8≤d)) := by
  rw [layers_succ,List.countP_append]
  have none : (layers 8 t u).countP (fun d => decide (((t:ℤ)+1)*8≤d))=0 := by
    apply List.countP_eq_zero.mpr
    intro d hd
    have bound := (layers_bound (by decide : (0:ℤ)<8) bd d hd).2
    simp only [decide_eq_true_eq]
    omega
  rw [none,zero_add,List.countP_map]
  congr 1
  funext d
  change decide (((t:ℤ)+1)*8≤(t:ℤ)*8+d)=decide (8≤d)
  simp [add_mul]

private theorem copies (p : ℤ → Prop) [DecidablePred p] (n : ℕ) (d : ℤ) :
    (n • ({d}:Bag)).countP p = if p d then n else 0 := by
  rw [← bag_replicate,Multiset.coe_countP,List.countP_replicate]
  simp

private theorem single (p : ℤ → Prop) [DecidablePred p] (d : ℤ) :
    ({d}:Bag).countP p = if p d then 1 else 0 := by simpa using copies p 1 d

/-- The low prefix and the maximum digit have equal multiplicities in every lifted first core. -/
theorem cuts {q : ℕ} (pos : 0 < q) (t : ℕ) :
    let B := (t+1)*8
    let x := raised 8 (t+1) (first q)
    x.countP (fun d => d≤5)=16*q-3 ∧ x.countP (fun d => (B:ℤ)≤d)=16*q-3 := by
  let x := first q
  have bd : bounded 8 (asc x) := (first_next q pos).1.1
  have low : (raised 8 (t+1) x).countP (fun d => d≤5) = x.countP (fun d => d≤5) := calc
    _ = (bag (asc x)).countP (fun d => d≤5) := low_count bd t
    _ = _ := by rw [bag_asc]
  have high : (raised 8 (t+1) x).countP (fun d => ((t:ℤ)+1)*8≤d)=x.countP (fun d => 8≤d) := calc
    _ = (bag (asc x)).countP (fun d => 8≤d) := high_count bd t
    _ = _ := by rw [bag_asc]
  dsimp only
  push_cast
  change (raised 8 (t+1) x).countP _=_ ∧ (raised 8 (t+1) x).countP _=_
  rw [low,high]
  simp only [x,first,profile,Multiset.countP_add,copies]
  norm_num
  omega

/-- Relate the two integer digit counts to the index condition in the published conjecture. -/
theorem collision {q t n : ℕ} (pos : 0 < q) (hist : bag (KaprekarNatural.digits ((t+1)*8+1) n)=
    {0}+raised 8 (t+1) (first q)+{(((t+1)*8:ℕ):ℤ)}) :
    let B := (t+1)*8
    ((Nat.digits (B+1) n).countP (fun d => decide (d≤5))=16*q-2 ∧
     (Nat.digits (B+1) n).countP (fun d => decide (B≤d))=16*q-2) ∧ ¬ FixedCounter.inequality (B+1) n := by
  let B := (t+1)*8
  have hp : (5:ℤ)<(B:ℤ) := by dsimp [B]; omega
  have lo : (bag (KaprekarNatural.digits (B+1) n)).countP (fun d => d≤5)=
      (Nat.digits (B+1) n).countP (fun d => decide (d≤5)) := by
    simp [KaprekarNatural.digits,List.countP_map,Function.comp_def]
  have hi : (bag (KaprekarNatural.digits (B+1) n)).countP (fun d => (B:ℤ)≤d)=
      (Nat.digits (B+1) n).countP (fun d => decide (B≤d)) := by
    simp [KaprekarNatural.digits,List.countP_map,Function.comp_def]
  obtain ⟨low,high⟩ := cuts pos t
  change bag (KaprekarNatural.digits (B+1) n)={0}+raised 8 (t+1) (first q)+{(B:ℤ)} at hist
  change (raised 8 (t+1) (first q)).countP (fun d => (B:ℤ)≤d)=_ at high
  have sums : (Nat.digits (B+1) n).countP (fun d => decide (d≤5))=16*q-2 ∧
      (Nat.digits (B+1) n).countP (fun d => decide (B≤d))=16*q-2 := by
    rw [← lo,← hi,hist]
    simp only [Multiset.countP_add,single,low,high]
    split_ifs <;> omega
  refine ⟨sums,fun neq => ?_⟩
  exact neq ⟨5,by omega⟩ ⟨B,by omega⟩ (by change 5<B; omega) (sums.1.trans sums.2.symm)

end NineLift
