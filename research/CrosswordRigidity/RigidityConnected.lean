import RigidityPatch

/-! Overlapping windows join every white cell to a common root. -/
namespace RigidityConnected
open RigidityWindows RigidityDesign FerlandWalks FerlandBounds BlackBands

def shift (u v : ℕ) (p : Point) : Point := (origin u+p.1,origin v+p.2)
def anchor (u v : ℕ) := shift u v (1,1)

theorem shift_edge (u v : ℕ) {p q : Point} (edge : Adj p q) : Adj (shift u v p) (shift u v q) := by
  unfold Adj shift at *
  dsimp only at *
  rcases edge with ⟨eq,e|e⟩|⟨eq,e|e⟩ <;> first
    | exact Or.inl ⟨by omega,Or.inl (by omega)⟩
    | exact Or.inl ⟨by omega,Or.inr (by omega)⟩
    | exact Or.inr ⟨by omega,Or.inl (by omega)⟩
    | exact Or.inr ⟨by omega,Or.inr (by omega)⟩

theorem local_color {r s u v i j k : ℕ} (hu : u<r) (hv : v<s)
    (hi : i<size (kind r u)) (hj : j<size (kind s v)) :
    grid (dim r) (dim s) k (origin u+i) (origin v+j)=RigidityPatch.tile k (kind r u) (kind s v) i j := by
  unfold grid RigidityPatch.tile
  rw [tag_local hu hi,tag_local hv hj]

theorem anchor_white {r s u v k : ℕ} (hu : u<r) (hv : v<s) (hk : k<32) :
    cell (dim r) (dim s) (grid (dim r) (dim s) k) (anchor u v) := by
  refine ⟨in_bounds hu (size_lo _),in_bounds hv (size_lo _),?_⟩
  change grid _ _ _ (origin u+1) (origin v+1)=true
  rw [local_color hu hv (size_lo _) (size_lo _)]
  exact RigidityPatch.root_white ⟨k,hk⟩ ⟨_,kind_lt _ _⟩ ⟨_,kind_lt _ _⟩

theorem through_window {r s u v i j k : ℕ} (hu : u<r) (hv : v<s) (hk : k<32)
    (hi : i<size (kind r u)) (hj : j<size (kind s v))
    (live : cell (dim r) (dim s) (grid (dim r) (dim s) k) (shift u v (i,j))) :
    Walk (cell (dim r) (dim s) (grid (dim r) (dim s) k)) (anchor u v) (shift u v (i,j)) := by
  have mapped := (local_color hu hv hi hj).symm.trans live.2.2
  apply (RigidityPatch.walk hk (kind_lt _ _) (kind_lt _ _) hi hj mapped).map (shift u v) _ (fun _ _ => shift_edge u v)
  intro p hp
  exact ⟨in_bounds hu hp.1,in_bounds hv hp.2.1,(local_color hu hv hp.1 hp.2.1).trans hp.2.2⟩

theorem connected {r s k : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hk : k<32) :
    Connected (cell (dim r) (dim s) (grid (dim r) (dim s) k)) := by
  let white := cell (dim r) (dim s) (grid (dim r) (dim s) k)
  have down {u v : ℕ} (hu : u+1<r) (hv : v<s) : Walk white (anchor u v) (anchor (u+1) v) := by
    obtain ⟨i,hi,eq⟩ := overlap hu
    have e : shift u v (i,1)=anchor (u+1) v := Prod.ext eq rfl
    exact e ▸ through_window (by omega : u<r) hv hk hi (size_lo _) (e.symm ▸ anchor_white hu hv hk)
  have right {u v : ℕ} (hu : u<r) (hv : v+1<s) : Walk white (anchor u v) (anchor u (v+1)) := by
    obtain ⟨j,hj,eq⟩ := overlap hv
    have e : shift u v (1,j)=anchor u (v+1) := Prod.ext rfl eq
    exact e ▸ through_window hu (by omega : v<s) hk (size_lo _) hj (e.symm ▸ anchor_white hu hv hk)
  have first (u : ℕ) (hu : u<r) : Walk white (anchor 0 0) (anchor u 0) := by
    induction u with
    | zero => exact .start _ (anchor_white (by omega) (by omega) hk)
    | succ u ih => exact (ih (by omega)).append (down hu (by omega))
  have roots (u v : ℕ) (hu : u<r) (hv : v<s) : Walk white (anchor 0 0) (anchor u v) := by
    induction v with
    | zero => exact first u hu
    | succ v ih => exact (ih (by omega)).append (right hu hv)
  apply connected_of_anchor (anchor 0 0)
  rintro ⟨x,y⟩ ⟨hx,hy,hw⟩
  obtain ⟨u,hu,i,hi,ex⟩ := cover hr hx
  obtain ⟨v,hv,j,hj,ey⟩ := cover hs hy
  change origin u+i=x at ex
  change origin v+j=y at ey
  subst x
  subst y
  exact (roots u v hu hv).append (through_window hu hv hk hi hj
    ⟨in_bounds hu hi,in_bounds hv hj,hw⟩)

end RigidityConnected
