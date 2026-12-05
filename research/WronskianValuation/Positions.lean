import AlternatingWords

/-! Change between increments and positions, and evaluate products after a ring map. -/

namespace Wronskian
open Finset

variable {R S : Type*} [CommRing R] [CommRing S]

def visit (x : R) : List R → List R
  | [] => []
  | t::ts => (x+t)::visit (x+t) ts

def steps (x : R) : List R → List R
  | [] => []
  | y::ys => (y-x)::steps y ys

@[simp] theorem visit_length (x : R) (ts : List R) : (visit x ts).length = ts.length := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih => simp [visit, ih]

@[simp] theorem steps_length (x : R) (ys : List R) : (steps x ys).length = ys.length := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih => simp [steps, ih]

@[simp] theorem steps_visit (x : R) (ts : List R) : steps x (visit x ts) = ts := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih => simp [visit, steps, ih]

@[simp] theorem visit_steps (x : R) (ys : List R) : visit x (steps x ys) = ys := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih => simp [visit, steps, ih]

theorem visit_injective (x : R) : Function.Injective (visit x) :=
  Function.LeftInverse.injective (steps_visit x)

theorem gaps_visit (x : R) (ts : List R) : gaps (x::visit x ts) = ts.prod := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
    change ((x+t)-x)*gaps ((x+t)::visit (x+t) ts) = t*ts.prod
    rw [ih, add_sub_cancel_left]

theorem map_visit (f : R →+* S) (x : R) (ts : List R) :
    (visit x ts).map f = visit (f x) (ts.map f) := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih => simp [visit, ih]

theorem map_differences (f : R →+* S) (x : R) (w : List R) :
    f (differences x w) = differences (f x) (w.map f) := by
  induction w with
  | nil => simp
  | cons y w ih => simp [ih]

theorem map_vand (f : R →+* S) (w : List R) : f (vand w) = vand (w.map f) := by
  induction w with
  | nil => simp [vand]
  | cons x w ih => simp [vand, map_differences, ih]

theorem map_far (f : R →+* S) (w : List R) : f (far w) = far (w.map f) := by
  induction w with
  | nil => simp [far]
  | cons x w ih => cases w <;> simp_all [far, map_differences]

variable [Fintype R] [DecidableEq R]

def grid (R : Type*) [Fintype R] [DecidableEq R] (m : ℕ) : Finset (List R) :=
  (univ : Finset (Fin m → R)).image List.ofFn

omit [CommRing R] in
theorem mem_grid {m : ℕ} {w : List R} : w ∈ grid R m ↔ w.length = m := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact List.length_ofFn
  · rintro rfl
    exact mem_image.mpr ⟨w.get, mem_univ _, List.ofFn_get w⟩

theorem visit_grid (m : ℕ) (x : R) : (grid R m).image (visit x) = grid R m := by
  ext w
  constructor
  · rintro h
    obtain ⟨ts, hts, rfl⟩ := mem_image.mp h
    simpa [mem_grid] using hts
  · intro hw
    exact mem_image.mpr ⟨steps x w, mem_grid.mpr (by simpa using mem_grid.mp hw), visit_steps x w⟩

theorem sum_visits (m : ℕ) (x : R) (g : List R → R) :
    (∑ f : Fin m → R, g (visit x (List.ofFn f))) = ∑ w ∈ grid R m, g w := by
  calc
    _ = ∑ ts ∈ grid R m, g (visit x ts) := (sum_image List.ofFn_injective.injOn).symm
    _ = ∑ w ∈ (grid R m).image (visit x), g w := (sum_image (visit_injective x).injOn).symm
    _ = _ := by rw [visit_grid]

end Wronskian
