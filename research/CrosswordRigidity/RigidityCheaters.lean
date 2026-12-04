import RigidityCounts
import RigidityFinite

/-! Each nonminimal corner choice loses one black pair in an optimal board. -/
namespace RigidityCheaters
open RigidityCounts RigidityDesign RigidityFinite BlackBands BlackLower
open WeakGrid (Board)

def trim (m : ℕ) := if m=2 then 1 else 0
def next (k : ℕ) :=
  let a := k/4%4
  let b := k%4
  16*(k/16)+4*trim a+(if a=0 then trim b else b)

def Lightens (h w : ℕ) (g f : Board) := (∀ i<h, ∀ j<w, g i j=true → f i j=true) ∧
    cells h w g=cells h w f+2

set_option maxRecDepth 10000 in
theorem change_table : ∀ k : Fin 32, 0<pairs k → next k<32 ∧ pairs k=pairs (next k)+1 ∧
    ∀ i j : Fin 12, color k i j=true → color (next k) i j=true := by decide +kernel

theorem minimal_table : ∀ k : Fin 32, pairs k=0 ↔ (k:ℕ)=0 ∨ (k:ℕ)=16 := by decide +kernel

theorem reflection_table : ∀ i j : Fin 12, color 16 i j=color 0 i (mirror j) := by decide +kernel

theorem reflection {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) : ∀ i<dim r, ∀ j<dim s,
    grid (dim r) (dim s) 16 i j=grid (dim r) (dim s) 0 i (dim s-1-j) := by
  intro i hi j hj
  unfold grid
  rw [tag_mirror hs hj]
  exact reflection_table ⟨_,tag_lt (by unfold dim; omega) hi⟩ ⟨_,tag_lt (by unfold dim; omega) hj⟩

inductive Chain (r s : ℕ) : Fin 32 → Fin 32 → Prop where
  | finish (k) : Chain r s k k
  | step {k l m : Fin 32} (change : Lightens (dim r) (dim s)
        (grid (dim r) (dim s) k) (grid (dim r) (dim s) l))
      (rest : Chain r s l m) : Chain r s k m

theorem normalization {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (k : Fin 32) :
    ∃ z : Fin 32, ((z:ℕ)=0 ∨ (z:ℕ)=16) ∧ Chain r s k z := by
  have recurs (n : ℕ) (m : Fin 32) (eq : pairs m=n) :
      ∃ z : Fin 32, ((z:ℕ)=0 ∨ (z:ℕ)=16) ∧ Chain r s m z := by
    induction n generalizing m with
    | zero => exact ⟨m,(minimal_table m).mp eq,.finish m⟩
    | succ n ih =>
      obtain ⟨small,sub,light⟩ := change_table m (by omega)
      let l : Fin 32 := ⟨next m,small⟩
      have nextN : pairs l=n := by dsimp [l]; omega
      obtain ⟨z,base,rest⟩ := ih l nextN
      refine ⟨z,base,.step (l:=l) ⟨?_,?_⟩ rest⟩
      · intro i hi j hj
        exact light ⟨_,tag_lt (by unfold dim; omega) hi⟩ ⟨_,tag_lt (by unfold dim; omega) hj⟩
      · rw [black_count hr hs m.isLt,black_count hr hs l.isLt,eq,nextN]
        omega
  exact recurs _ k rfl

end RigidityCheaters
