import CrosswordGrid

/-! Connectivity tools for rectangular white regions and for isolated black cells. -/
namespace CrosswordPaths
open CrosswordGrid

theorem swap_link {n : ℕ} {g : Board} {u v : Point} (walk : Linked n g u v) :
    Linked n (transpose g) u.swap v.swap := by
  induction walk with
  | same _ => exact .same _
  | right hr hc a b => exact .down hc hr a b
  | down hr hc a b => exact .right hc hr a b
  | rev _ ih => exact .rev ih
  | join _ _ ih₁ ih₂ => exact .join ih₁ ih₂

theorem straight_right {n r a b : ℕ} {g : Board} (hr : r < n) (hb : b < n) (le : a ≤ b)
    (white : ∀ j, a ≤ j → j ≤ b → g r j = true) : Linked n g (r,a) (r,b) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact .same _
  | succ b ih =>
    by_cases eq : a = b+1
    · subst a; exact .same _
    · have earlier := ih (by omega) (by omega) (fun j lo up => white j lo (by omega))
      exact earlier.join (.right hr hb (white _ (by omega) (by omega)) (white _ le (by omega)))

theorem straight {n r a b : ℕ} {g : Board} (hr : r < n) (ha : a < n) (hb : b < n)
    (white : ∀ j, min a b ≤ j → j ≤ max a b → g r j = true) : Linked n g (r,a) (r,b) := by
  rcases le_total a b with le | le
  · exact straight_right hr hb le (fun j lo up => white j (by omega) (by omega))
  · exact (straight_right hr ha le (fun j lo up => white j (by omega) (by omega))).rev

def Isolated (g : Board) : Prop :=
  ∀ {r c i j}, g r c = false → r ≤ i+1 → i ≤ r+1 → c ≤ j+1 → j ≤ c+1 →
    (r ≠ i ∨ c ≠ j) → g i j = true

theorem isolated_transpose {g : Board} (clear : Isolated g) : Isolated (transpose g) :=
  fun black r₁ r₂ c₁ c₂ distinct => clear black c₁ c₂ r₁ r₂ distinct.symm

theorem vertical_edge {n r z c : ℕ} {g : Board} (hr : r < n) (hz : z < n) (hc : c < n)
    (neighbor : z=r+1 ∨ r=z+1) (w : g r c = true) (u : g z c = true) :
    Linked n g (r,c) (z,c) := by
  rcases neighbor with rfl | rfl
  · exact .down hz hc w u
  · exact (.down hr hc u w : Linked n g (z,c) (z+1,c)).rev

theorem detour_right {g : Board} {n r a b : ℕ} (size : 2 ≤ n) (clear : Isolated g)
    (hr : r < n) (le : a ≤ b) (hb : b < n) (wa : g r a = true) (wb : g r b = true) :
    Linked n g (r,a) (r,b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases eq : a=b
    · subst b; exact .same _
    have before : b-1+1 = b := by omega
    by_cases white : g r (b-1) = true
    · have old := ih (b-1) (by omega) (by omega) (by omega) white
      have edge := Linked.right hr (by omega : b-1+1 < n) white (before ▸ wb)
      rw [before] at edge
      exact old.join edge
    · have black : g r (b-1) = false := by simpa using white
      have different : a ≠ b-1 := fun e => white (e ▸ wa)
      have skip : a ≤ b-2 := by omega
      have w₂ := clear (i := r) (j := b-2) black (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by omega))
      obtain ⟨z, hz, adj⟩ : ∃ z < n, z=r+1 ∨ r=z+1 := by
        by_cases next : r+1<n
        · exact ⟨r+1,next,Or.inl rfl⟩
        · exact ⟨r-1,by omega,Or.inr (by omega)⟩
      have nearby (j : ℕ) (lo : b-2 ≤ j) (up : j ≤ b) : g z j = true :=
        clear black (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      have first := ih (b-2) (by omega) skip (by omega) w₂
      have leave := vertical_edge hr hz (by omega : b-2<n) adj w₂ (nearby _ (by omega) (by omega))
      have across := straight_right hz hb (by omega : b-2≤b) nearby
      have enter := vertical_edge hr hz hb adj wb (nearby _ (by omega) (by omega))
      exact ((first.join leave).join across).join enter.rev

theorem detour {g : Board} {n r a b : ℕ} (size : 2 ≤ n) (clear : Isolated g)
    (hr : r < n) (ha : a < n) (hb : b < n) (wa : g r a = true) (wb : g r b = true) :
    Linked n g (r,a) (r,b) := by
  rcases le_total a b with le | le
  · exact detour_right size clear hr le hb wa wb
  · exact (detour_right size clear hr le ha wb wa).rev

end CrosswordPaths
