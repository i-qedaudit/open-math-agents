import CrosswordPattern
import CrosswordPaths

/-! Connectivity of the periodic grid and of the fourfold endpoint expansions. -/
namespace CrosswordConnected
open CrosswordGrid CrosswordPaths CrosswordPattern CrosswordStripes

theorem clear_neighbors : Isolated pattern := by
  intro r c i j black r₁ r₂ c₁ c₂ distinct
  have equal : c%5 = (2*r+1)%5 := by
    by_contra ne
    have white : pattern r c = true := decide_eq_true ne
    simp [black] at white
  apply decide_eq_true
  change j%5 ≠ (2*i+1)%5
  omega

theorem common_column (a b : ℕ) : ∃ t < 3, pattern a t = true ∧ pattern b t = true := by
  have choices : (0 ≠ phase a ∧ 0 ≠ phase b) ∨ (1 ≠ phase a ∧ 1 ≠ phase b) ∨
      (2 ≠ phase a ∧ 2 ≠ phase b) := by omega
  rcases choices with h | h | h
  · exact ⟨0,by decide, by simpa [pattern] using h⟩
  · exact ⟨1,by decide, by simpa [pattern] using h⟩
  · exact ⟨2,by decide, by simpa [pattern] using h⟩

theorem core_connected {n : ℕ} (size : 3 ≤ n) : Interlocked n pattern := by
  rintro ⟨r,c⟩ ⟨s,d⟩ ⟨hr,hc,w₁⟩ ⟨hs,hd,w₂⟩
  obtain ⟨t, ht, rt, st⟩ := common_column r s
  have tn : t<n := by omega
  have first := detour (by omega : 2≤n) clear_neighbors hr hc tn w₁ rt
  have col := detour (by omega : 2≤n) (isolated_transpose clear_neighbors) tn hr hs rt st
  have middle : Linked n pattern (r,t) (s,t) := swap_link col
  have last := detour (by omega : 2≤n) clear_neighbors hs tn hd st w₂
  exact (first.join middle).join last

def embed (u : Point) : Point := (3+u.1,3+u.2)

theorem embed_link (k : ℕ) {u v : Point} (h : Linked (limit k+1) pattern u v) :
    Linked (side k) (grid k) (embed u) (embed v) := by
  induction h with
  | same _ => exact .same _
  | @right r c hr hc a b =>
    change Linked _ _ (3+r,3+c) (3+r,3+c+1)
    have x : r ≤ limit k := by omega
    have y : c ≤ limit k := by omega
    have y₁ : c+1 ≤ limit k := by omega
    apply Linked.right (by unfold side limit at *; omega) (by unfold side limit at *; omega)
    · simpa only [grid, center_clip _ _ x, center_clip _ _ y] using a
    · change grid k (3+r) (3+(c+1)) = true
      simpa only [grid, center_clip _ _ x, center_clip _ _ y₁] using b
  | @down r c hr hc a b =>
    change Linked _ _ (3+r,3+c) (3+r+1,3+c)
    have x : r ≤ limit k := by omega
    have y : c ≤ limit k := by omega
    have x₁ : r+1 ≤ limit k := by omega
    apply Linked.down (by unfold side limit at *; omega) (by unfold side limit at *; omega)
    · simpa only [grid, center_clip _ _ x, center_clip _ _ y] using a
    · change grid k (3+(r+1)) (3+c) = true
      simpa only [grid, center_clip _ _ x₁, center_clip _ _ y] using b
  | rev _ ih => exact ih.rev
  | join _ _ ih₁ ih₂ => exact ih₁.join ih₂

theorem fiber {k i j : ℕ} (lo : min i (3+clip k i) ≤ j) (hi : j ≤ max i (3+clip k i)) :
    clip k j = clip k i := by
  unfold clip at *
  omega

theorem to_core {k : ℕ} {u : Point} (hu : White (side k) (grid k) u) :
    Linked (side k) (grid k) u (embed (clip k u.1, clip k u.2)) := by
  rcases u with ⟨r,c⟩
  obtain ⟨hr,hc,white⟩ := hu
  change r < side k at hr
  change c < side k at hc
  change pattern (clip k r) (clip k c) = true at white
  have bound (i : ℕ) : clip k i ≤ limit k := min_le_right ..
  have room (i : ℕ) : 3+clip k i < side k := by
    have := bound i
    unfold side limit at *
    omega
  have horizontal : Linked (side k) (grid k) (r,c) (r,3+clip k c) := by
    apply straight hr hc (room c)
    intro j lo up
    simpa only [grid, fiber lo up] using white
  have vertical : Linked (side k) (transpose (grid k)) (3+clip k c,r) (3+clip k c,3+clip k r) := by
    apply straight (room c) hr (room r)
    intro i lo up
    simpa only [transpose, grid, fiber lo up, center_clip k _ (bound c)] using white
  exact horizontal.join (swap_link vertical)

theorem connected (k : ℕ) : Interlocked (side k) (grid k) := by
  intro u v hu hv
  let image (p : Point) := (clip k p.1,clip k p.2)
  have on_core (p : Point) (hp : White (side k) (grid k) p) : White (limit k+1) pattern (image p) := by
    have bound (i : ℕ) : clip k i ≤ limit k := min_le_right ..
    exact ⟨Nat.lt_succ_of_le (bound _), Nat.lt_succ_of_le (bound _), hp.2.2⟩
  have walk := core_connected (n := limit k+1) (by unfold limit; omega) _ _ (on_core u hu) (on_core v hv)
  exact ((to_core hu).join (embed_link k walk)).join (to_core hv).rev

theorem admissible (k : ℕ) : Admissible (side k) (grid k) := by
  refine ⟨valid_lengths k, half_turn k, ⟨(0,0), ?_⟩, connected k⟩
  exact ⟨by dsimp [side]; omega, by dsimp [side]; omega, by simp [grid,pattern,phase,clip]⟩

end CrosswordConnected
