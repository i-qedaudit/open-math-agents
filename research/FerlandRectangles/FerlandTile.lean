import FerlandBounds

/-! The periodic core and a finite certificate for paths inside its six-by-six tile. -/
namespace FerlandTile
open FerlandWalks FerlandBounds
open WeakGrid (Board)

def phase (i : ℕ) := if i%4=0 then 2 else if i%4=1 then 3 else if i%4=2 then 1 else 0
def inversePhase (j : ℕ) := if j%4=0 then 3 else if j%4=1 then 2 else if j%4=2 then 0 else 1
def core : Board := fun i j => decide (j%4 ≠ phase i)

theorem phase_bound (i : ℕ) : phase i<4 := by unfold phase; split_ifs <;> decide
theorem inverse_bound (j : ℕ) : inversePhase j<4 := by unfold inversePhase; split_ifs <;> decide

theorem inverse_color (i j : ℕ) : core i j=decide (i%4 ≠ inversePhase j) := by
  apply Bool.decide_congr
  unfold phase inversePhase
  split_ifs <;> omega

theorem color_period (u v i j : ℕ) : core (4*u+i) (4*v+j)=core i j := by
  unfold core phase
  rw [show (4*u+i)%4=i%4 by omega,show (4*v+j)%4=j%4 by omega]

theorem core_turn (r c : ℕ) : Symmetric (4*r+6) (4*c+6) core := by
  intro i hi j hj
  apply Bool.decide_congr
  unfold phase
  split_ifs <;> omega

/-- Distances from the northwest corner for the white cells of the tile. -/
def rank (i j : Fin 6) : ℕ :=
  ![![0,1,0,9,8,9],
    ![1,2,3,0,7,8],
    ![2,0,4,5,6,0],
    ![0,6,5,6,0,10],
    ![8,7,0,7,8,9],
    ![9,8,9,0,9,10]] i j

set_option maxRecDepth 10000 in
theorem tile_descent : ∀ i j : Fin 6, core i j=true →
    (i=0 ∧ j=0) ∨ ∃ u v : Fin 6, core u v=true ∧ Adj (u,v) (i,j) ∧ rank u v<rank i j := by
  unfold Adj
  decide

theorem tile_walk {i j : ℕ} (ir : i<6) (jc : j<6) (white : core i j=true) :
    Walk (cell 6 6 core) (0,0) (i,j) := by
  have aux (n : ℕ) (i j : Fin 6) (eq : rank i j=n) (hw : core i j=true) :
      Walk (cell 6 6 core) (0,0) (i,j) := by
    induction n using Nat.strong_induction_on generalizing i j with
    | h n ih =>
      rcases tile_descent i j hw with ⟨rfl,rfl⟩|⟨u,v,wu,edge,small⟩
      · exact .start _ ⟨by decide,by decide,hw⟩
      · exact .step (ih (rank u v) (by omega) u v rfl wu) edge ⟨i.isLt,j.isLt,hw⟩
  exact aux _ ⟨i,ir⟩ ⟨j,jc⟩ rfl white

end FerlandTile
