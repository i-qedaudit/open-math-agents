import FerlandTile

/-! Overlapping six-by-six tiles connect the periodic core of every larger rectangle. -/
namespace FerlandTiling
open FerlandBounds FerlandWalks FerlandTile

theorem translated {r c u v i j : ℕ} (ur : u ≤ r) (vc : v ≤ c) (ir : i<6) (jc : j<6)
    (white : core i j=true) :
    Walk (cell (4*r+6) (4*c+6) core) (4*u,4*v) (4*u+i,4*v+j) := by
  let shift (p : Point) : Point := (4*u+p.1,4*v+p.2)
  have live (p : Point) (hp : cell 6 6 core p) : cell (4*r+6) (4*c+6) core (shift p) := by
    obtain ⟨hr,hc,color⟩ := hp
    exact ⟨by dsimp [shift]; omega,by dsimp [shift]; omega,by simpa only [shift,color_period] using color⟩
  have edge (x y : Point) (h : Adj x y) : Adj (shift x) (shift y) := by
    dsimp [shift,Adj] at *
    omega
  simpa only [shift,Nat.add_zero] using (tile_walk ir jc white).map shift live edge

theorem anchors {r c : ℕ} (u v : ℕ) (ur : u ≤ r) (vc : v ≤ c) :
    Walk (cell (4*r+6) (4*c+6) core) (0,0) (4*u,4*v) := by
  have down (x : ℕ) (xr : x ≤ r) : Walk (cell (4*r+6) (4*c+6) core) (0,0) (4*x,0) := by
    induction x with
    | zero => exact .start _ ⟨by omega,by omega,by decide⟩
    | succ x ih =>
      have step := translated (r:=r) (c:=c) (u:=x) (v:=0) (i:=4) (j:=0)
        (by omega) (by omega) (by decide) (by decide) (by decide)
      simpa only [Nat.mul_zero,Nat.zero_add,Nat.mul_succ] using (ih (by omega)).append step
  induction v with
  | zero => exact down u ur
  | succ v ih =>
    have step := translated (r:=r) (c:=c) (u:=u) (v:=v) (i:=0) (j:=4)
      ur (by omega) (by decide) (by decide) (by decide)
    simpa only [Nat.add_zero,Nat.mul_succ] using (ih (by omega)).append step

theorem core_connected (r c : ℕ) : Connected (cell (4*r+6) (4*c+6) core) := by
  apply connected_of_anchor (0,0)
  rintro ⟨i,j⟩ ⟨ir,jc,white⟩
  change i<4*r+6 at ir
  change j<4*c+6 at jc
  let u := min (i/4) r
  let v := min (j/4) c
  have ur : u ≤ r := min_le_right _ _
  have vc : v ≤ c := min_le_right _ _
  have row : 4*u+(i-4*u)=i := by dsimp [u]; omega
  have col : 4*v+(j-4*v)=j := by dsimp [v]; omega
  have tileColor : core (i-4*u) (j-4*v)=true := by
    rw [←color_period u v,row,col]
    exact white
  have path := translated ur vc (i:=i-4*u) (j:=j-4*v) (by dsimp [u]; omega)
    (by dsimp [v]; omega) tileColor
  rw [row,col] at path
  exact (anchors u v ur vc).append path

end FerlandTiling
