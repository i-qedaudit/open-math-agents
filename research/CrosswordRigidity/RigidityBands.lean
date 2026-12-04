import BlackBands

/-! Offsets of black cells in later interior bands can only increase. -/
namespace RigidityBands
open BlackBands RectLines
open WeakLines (Line count mem_starts)

theorem ordered_offsets {s t u d e : ℕ} {w : Line} (ok : Minimum 3 (dim s) w)
    (full : count (dim s) w=s+1) (tu : t<u) (us : u<s) (hd : d<4) (he : e<4)
    (left : w (index t d)=false) (right : w (index u e)=false) : d ≤ e := by
  obtain ⟨f,mem,travel⟩ := ordered ok
  have bounds (i : ℕ) (hi : i ≤ s) : 4*i ≤ f i ∧ f i ≤ 4*i+3 := by
    have last := (ok _ (mem s (by omega))).1
    have lo := travel 0 i (by omega)
    have hi' := travel i (s-i) (by omega)
    rw [show i+(s-i)=s by omega] at hi'
    simp only [Nat.zero_add] at lo
    unfold dim at last
    omega
  have order₁ := bounds (t+1) (by omega)
  have before : index t d<f (t+1) := by
    by_contra! h
    have white := (ok _ (mem (t+1) (by omega))).2 _ h
      (show index t d<f (t+1)+3 by unfold index; omega)
    simp [left] at white
  have order₂ := bounds u (by omega)
  have after : f u+3 ≤ index u e := by
    by_contra! h
    have white := (ok _ (mem u (by omega))).2 _
      (show f u ≤ index u e by unfold index; omega) h
    simp [right] at white
  have apart := travel (t+1) (u-(t+1)) (by omega)
  rw [show t+1+(u-(t+1))=u by omega] at apart
  unfold index at before after
  omega

/-- Equal black offsets on opposite sides force all middle intervals to be singletons. -/
theorem fixed_between {s t v u d : ℕ} {w : Line} (ok : Minimum 3 (dim s) w)
    (full : count (dim s) w=s+1) (tv : t<v) (vu : v<u) (us : u<s) (hd : d<4)
    (left : w (index t d)=false) (right : w (index u d)=false) :
    ∀ e<4, w (index v e)=decide (e ≠ d) := by
  have only (e : ℕ) (he : e<4) (black : w (index v e)=false) : e=d := by
    have a := ordered_offsets ok full tv (by omega) hd he left black
    have b := ordered_offsets ok full vu us he hd black right
    omega
  obtain ⟨x,hx,black⟩ := has_black ok full (by omega : v<s)
  have eq := only x hx black
  subst x
  intro e he
  by_cases eq : e=d
  · simpa [eq] using black
  · cases colour : w (index v e) with
    | false => exact False.elim (eq (only e he colour))
    | true => simp [eq]

end RigidityBands
