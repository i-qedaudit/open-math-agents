import FerlandBounds
import FerlandPeriodic

/-! Replacing each endpoint by three copies preserves connectedness and half-turn symmetry. -/
namespace FerlandExpansion
open FerlandBounds FerlandPeriodic FerlandWalks
open WeakGrid (Board)

def expand (r c : ℕ) (g : Board) : Board := fun i j => g (clip r i) (clip c j)
def center (p : Point) : Point := (p.1+2,p.2+2)

theorem middle {d i : ℕ} (hi : i ≤ d) : clip d (i+2)=i := by unfold clip; omega

theorem clip_bound (d i : ℕ) : clip d i ≤ d := min_le_right _ _

theorem fiber {d i t : ℕ} (lo : min (clip d i+2) i ≤ t) (hi : t ≤ max (clip d i+2) i) :
    clip d t=clip d i := by unfold clip at *; omega

theorem mirror {d i : ℕ} (hi : i<extent d) : clip d (extent d-1-i)=d-clip d i := by
  unfold extent clip at *
  omega

theorem expand_symmetric {r c : ℕ} {g : Board} (sym : Symmetric (r+1) (c+1) g) :
    Symmetric (extent r) (extent c) (expand r c g) := by
  intro i hi j hj
  unfold expand
  rw [mirror hi,mirror hj]
  exact sym _ (Nat.lt_succ_of_le (clip_bound _ _)) _ (Nat.lt_succ_of_le (clip_bound _ _))

theorem expand_connected {r c : ℕ} {g : Board} (connected : Connected (cell (r+1) (c+1) g)) :
    Connected (cell (extent r) (extent c) (expand r c g)) := by
  let live := cell (extent r) (extent c) (expand r c g)
  let core := cell (r+1) (c+1) g
  let shadow (p : Point) : Point := (clip r p.1,clip c p.2)
  have inside (p : Point) (hp : live p) : core (shadow p) :=
    ⟨Nat.lt_succ_of_le (clip_bound _ _),Nat.lt_succ_of_le (clip_bound _ _),hp.2.2⟩
  have mid (p : Point) (hp : core p) : live (center p) := by
    obtain ⟨hr,hc,white⟩ := hp
    refine ⟨by dsimp [center,extent]; omega,by dsimp [center,extent]; omega,?_⟩
    simpa only [center,expand,middle (by omega : p.1 ≤ r),middle (by omega : p.2 ≤ c)] using white
  have edge (p q : Point) (e : Adj p q) : Adj (center p) (center q) := by
    dsimp [center,Adj] at *
    omega
  have lift (p : Point) (hp : live p) : Walk live (center (shadow p)) p := by
    rcases p with ⟨i,j⟩
    obtain ⟨ir,jc,white⟩ := hp
    change g (clip r i) (clip c j)=true at white
    have ri := clip_bound r i
    have cj := clip_bound c j
    have v : Walk live (clip r i+2,clip c j+2) (i,clip c j+2) := by
      apply vertical
      intro t low high
      refine ⟨by unfold extent at *; omega,by unfold extent; omega,?_⟩
      change g (clip r t) (clip c (clip c j+2))=true
      rwa [fiber low high,middle cj]
    have h : Walk live (i,clip c j+2) (i,j) := by
      apply horizontal
      intro t low high
      refine ⟨ir,by unfold extent at *; omega,?_⟩
      change g (clip r i) (clip c t)=true
      rwa [fiber low high]
    exact v.append h
  intro p q hp hq
  have corepath := connected _ _ (inside p hp) (inside q hq)
  exact ((lift p hp).reverse.append (corepath.map center mid edge)).append (lift q hq)

end FerlandExpansion
