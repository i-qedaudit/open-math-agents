import RigidityDesign
import BlackLower

/-! Counting coordinate types evaluates the entire black-square distribution. -/
namespace RigidityCounts
open Finset BlackLower BlackBands RigidityDesign

def frame (f : ℕ → ℕ) := (∑ i ∈ range 6, f i)+∑ i ∈ range 4, f (8+i)
def cycle (f : ℕ → ℕ) := ∑ i ∈ range 4, f (4+(6+i)%4)

theorem whole_cycles (t : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (4*t), f (4+(6+i)%4) = t*cycle f := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.succ_mul t (cycle f)]
    apply congrArg (fun n => t*cycle f+n)
    unfold cycle
    apply sum_congr rfl
    intro i _
    rw [show (6+(4*t+i))%4=(6+i)%4 by omega]

theorem axis_split (t : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ range (dim (t+1)), g i =
    ((∑ i ∈ range 6, g i)+∑ i ∈ range (4*t), g (6+i))+∑ i ∈ range 4, g (6+4*t+i) := by
  rw [show dim (t+1)=(6+4*t)+4 by unfold dim; omega,sum_range_add,sum_range_add]

theorem sum_tags (t : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (dim (t+1)), f (tag (dim (t+1)) i) = frame f+t*cycle f := by
  have front (i : ℕ) (hi : i ∈ range 6) : tag (dim (t+1)) i=i := by
    have := mem_range.mp hi
    unfold tag dim
    split_ifs <;> omega
  have mid (i : ℕ) (hi : i ∈ range (4*t)) : tag (dim (t+1)) (6+i)=4+(6+i)%4 := by
    have := mem_range.mp hi
    unfold tag dim
    split_ifs <;> omega
  have tail (i : ℕ) (hi : i ∈ range 4) : tag (dim (t+1)) (6+4*t+i)=8+i := by
    have := mem_range.mp hi
    unfold tag dim
    split_ifs <;> omega
  rw [axis_split,sum_congr rfl (fun i hi => congrArg f (front i hi)),
    sum_congr rfl (fun i hi => congrArg f (mid i hi)),
    sum_congr rfl (fun i hi => congrArg f (tail i hi)),whole_cycles]
  unfold frame
  omega

theorem frame_linear (f g : ℕ → ℕ) (v : ℕ) :
    frame (fun i => f i+v*g i)=frame f+v*frame g := by
  simp only [frame,sum_add_distrib,←mul_sum]
  ring
theorem cycle_linear (f g : ℕ → ℕ) (v : ℕ) :
    cycle (fun i => f i+v*g i)=cycle f+v*cycle g := by
  simp only [cycle,sum_add_distrib,←mul_sum]

def weight (a : ℕ) := if a=0 then 0 else if a=2 then 2 else 1
def pairs (k : ℕ) := weight (k/4%4)+weight (k%4)
def dark (k i j : ℕ) := black (color k i j)

theorem coefficients : ∀ k : Fin 32,
    frame (fun i => frame (dark k i))=16+2*pairs k ∧
    frame (fun i => cycle (dark k i))=10 ∧
    cycle (fun i => frame (dark k i))=10 ∧
    cycle (fun i => cycle (dark k i))=4 := by decide +kernel

theorem black_count {r s k : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hk : k<32) :
    cells (dim r) (dim s) (grid (dim r) (dim s) k)=minimum r s+2*pairs k := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  obtain ⟨ff,fc,cf,cc⟩ := coefficients ⟨k,hk⟩
  change frame (fun i => frame (dark k i))=_ at ff
  change frame (fun i => cycle (dark k i))=_ at fc
  change cycle (fun i => frame (dark k i))=_ at cf
  change cycle (fun i => cycle (dark k i))=_ at cc
  change ∑ i ∈ range (dim (u+1)), ∑ j ∈ range (dim (v+1)),
    dark k (tag (dim (u+1)) i) (tag (dim (v+1)) j)=_
  rw [sum_congr rfl (fun i _ => sum_tags v (dark k (tag (dim (u+1)) i))),
    sum_tags u (fun i => frame (dark k i)+v*cycle (dark k i)),
    frame_linear,cycle_linear,ff,fc,cf,cc]
  unfold minimum dim
  simp only [Nat.succ_eq_add_one]
  ring

def histogram (m : ℕ) := ((range 32).filter (fun k => pairs k=m)).card

theorem multiplicities : (histogram 0,histogram 1,histogram 2,histogram 3,histogram 4)=(2,8,12,8,2) ∧
    ∀ k : Fin 32, pairs k ≤ 4 := by decide +kernel

end RigidityCounts
