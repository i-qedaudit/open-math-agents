import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic

/-! Least positive return times for semilinear transition relations. -/
namespace SemilinearReturnWidths
open Set

variable {H : Type*} [AddCommMonoid H] [AddMonoid.FG H]

/-- Follow one transition in each of two specified relations. -/
def compose (r s : Set (H × H)) : Set (H × H) :=
  {q | ∃ y, (q.1,y) ∈ r ∧ (y,q.2) ∈ s}

theorem compose_semilinear {r s : Set (H × H)} (hr : IsSemilinearSet r)
    (hs : IsSemilinearSet s) : IsSemilinearSet (compose r s) := by
  let xy : H × H × H →+ H × H := { toFun := fun t => (t.1,t.2.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
  let yz : H × H × H →+ H × H := AddMonoidHom.snd H (H × H)
  let xz : H × H × H →+ H × H := { toFun := fun t => (t.1,t.2.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h := ((hr.preimage xy).inter (hs.preimage yz)).image xz
  convert h using 1
  ext ⟨x,z⟩
  constructor
  · rintro ⟨y, hy, hz⟩
    exact ⟨(x,y,z), ⟨hy,hz⟩, rfl⟩
  · rintro ⟨⟨a,b,c⟩, ⟨hy,hz⟩, he⟩
    change (a,c) = (x,z) at he
    cases he
    exact ⟨b,hy,hz⟩

/-- A path of exactly the given positive length. The index is the length minus one. -/
def positivePath (r : Set (H × H)) : ℕ → Set (H × H)
  | 0 => r
  | k+1 => compose (positivePath r k) r

theorem path_semilinear {r : Set (H × H)} (hr : IsSemilinearSet r) (k : ℕ) :
    IsSemilinearSet (positivePath r k) := by
  induction k with
  | zero => exact hr
  | succ k ih => exact compose_semilinear ih hr

/-- States admitting a return in precisely `k+1` steps. -/
def returns (r : Set (H × H)) (k : ℕ) : Set H := {x | (x,x) ∈ positivePath r k}

theorem returns_semilinear {r : Set (H × H)} (hr : IsSemilinearSet r) (k : ℕ) :
    IsSemilinearSet (returns r k) :=
  (path_semilinear hr k).preimage ((AddMonoidHom.id H).prod (AddMonoidHom.id H))

/-- The least positive return length is `k+1`. -/
def firstReturn (r : Set (H × H)) (k : ℕ) : Set H :=
  returns r k \ ⋃ j : Fin k, returns r j

theorem firstReturn_semilinear {r : Set (H × H)} (hr : IsSemilinearSet r) (k : ℕ) :
    IsSemilinearSet (firstReturn r k) :=
  (returns_semilinear hr k).sdiff (.iUnion fun j : Fin k => returns_semilinear hr j)

/-- At fixed least return time, widths measured by an additive map have eventually periodic support. -/
theorem width_support {r : Set (H × H)} (hr : IsSemilinearSet r) (k : ℕ) (width : H →+ ℕ) :
    ∃ N, ∃ T > 0, ∀ n ≥ N,
      (∃ x ∈ firstReturn r k, width x = n) ↔ ∃ x ∈ firstReturn r k, width x = n+T :=
  Nat.isSemilinearSet_iff_ultimately_periodic.mp ((firstReturn_semilinear hr k).image width)

def graph (f : H → H) : Set (H × H) := {q | f q.1 = q.2}

omit [AddCommMonoid H] [AddMonoid.FG H] in
theorem path_graph (f : H → H) (k : ℕ) (x y : H) :
    (x,y) ∈ positivePath (graph f) k ↔ f^[k+1] x = y := by
  induction k generalizing x y with
  | zero => simp [positivePath, graph]
  | succ k ih =>
    change (∃ z, (x,z) ∈ positivePath (graph f) k ∧ f z=y) ↔ _
    simp only [ih, exists_eq_left']
    rw [Function.iterate_succ_apply' f (k+1)]

omit [AddCommMonoid H] [AddMonoid.FG H] in
theorem firstReturn_graph (f : H → H) (k : ℕ) (x : H) :
    x ∈ firstReturn (graph f) k ↔ Function.minimalPeriod f x = k+1 := by
  have ret (j : ℕ) : x ∈ returns (graph f) j ↔ Function.IsPeriodicPt f (j+1) x :=
    path_graph f j x x
  simp only [firstReturn, Set.mem_sdiff, Set.mem_iUnion, not_exists, ret]
  constructor
  · rintro ⟨hx, small⟩
    have le := hx.minimalPeriod_le (by omega)
    have pos := hx.minimalPeriod_pos (by omega)
    by_contra ne
    let j : Fin k := ⟨Function.minimalPeriod f x - 1, by omega⟩
    have eq : (j : ℕ)+1 = Function.minimalPeriod f x := by dsimp [j]; omega
    exact small j (eq ▸ Function.isPeriodicPt_minimalPeriod f x)
  · intro eq
    refine ⟨eq ▸ Function.isPeriodicPt_minimalPeriod f x, ?_⟩
    intro j cyclic
    have le := cyclic.minimalPeriod_le (by omega)
    omega

theorem minimalPeriod_widths {f : H → H} (h : IsSemilinearSet (graph f))
    (k : ℕ) (width : H →+ ℕ) : ∃ N, ∃ T > 0, ∀ n ≥ N,
      (∃ x, Function.minimalPeriod f x = k+1 ∧ width x = n) ↔
      ∃ x, Function.minimalPeriod f x = k+1 ∧ width x = n+T := by
  simpa only [firstReturn_graph] using width_support h k width

end SemilinearReturnWidths
