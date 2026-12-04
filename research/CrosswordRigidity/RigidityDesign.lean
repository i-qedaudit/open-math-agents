import RigidityProjection

/-! Twelve coordinate types describe the periodic rectangle and its two independent corner choices. -/
namespace RigidityDesign
open BlackBands FerlandBounds
open WeakGrid (Board)

def tag (n i : ℕ) := if i<4 then i else if n ≤ i+4 then i+12-n else 4+i%4
def mirror (k : ℕ) := if k<4 ∨ 8 ≤ k then 11-k else 4+(5-(k-4))%4
def residue (k : ℕ) := if k<3 then 0 else if k=3 then 1 else if k<8 then (k+2)%4 else if k=8 then 0 else 1
def phase (v : ℕ) := if v=0 then 2 else if v=1 then 3 else if v=2 then 1 else 0

def extra (a b i j : ℕ) : Bool :=
  decide (((a=1 ∨ a=2) ∧ i=0 ∧ j=0) ∨ (a=2 ∧ i=1 ∧ j=0) ∨ (a=3 ∧ i=0 ∧ j=3) ∨
          ((b=1 ∨ b=2) ∧ i=0 ∧ j=11) ∨ (b=2 ∧ i=0 ∧ j=10) ∨ (b=3 ∧ i=3 ∧ j=11))

def color (k i j : ℕ) : Bool :=
  let c := if k<16 then j else mirror j
  decide (residue c ≠ phase (residue i)) && !extra (k/4%4) (k%4) i c &&
    !extra (k/4%4) (k%4) (mirror i) (mirror c)

def grid (h w k : ℕ) : Board := fun i j => color k (tag h i) (tag w j)

theorem tag_lt {n i : ℕ} (_hn : 10 ≤ n) (hi : i<n) : tag n i<12 := by
  unfold tag
  split_ifs <;> omega
theorem tag_mirror {s i : ℕ} (hs : 1 ≤ s) (hi : i<dim s) :
    tag (dim s) (dim s-1-i)=mirror (tag (dim s) i) := by
  unfold tag dim mirror at *
  split_ifs <;> omega

set_option maxRecDepth 10000 in
theorem color_turn_table : ∀ k : Fin 32, ∀ i j : Fin 12,
    color k (mirror i) (mirror j)=color k i j := by decide +kernel

theorem grid_turn {r s k : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hk : k<32) :
    Symmetric (dim r) (dim s) (grid (dim r) (dim s) k) := by
  intro i hi j hj
  unfold grid
  rw [tag_mirror hr hi,tag_mirror hs hj]
  exact color_turn_table ⟨k,hk⟩ ⟨_,tag_lt (by unfold dim; omega) hi⟩ ⟨_,tag_lt (by unfold dim; omega) hj⟩

end RigidityDesign
