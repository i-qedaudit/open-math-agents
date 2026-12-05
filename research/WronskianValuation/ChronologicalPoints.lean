import IntegralNormalization

/-! Reverse the order in which the increments are introduced, keeping the sign of the determinant. -/

namespace Wronskian

variable {R : Type*} [CommRing R]

def suffixPoints : List R → List R
  | [] => [0]
  | t::ts => (t+ts.sum)::suffixPoints ts

@[simp] theorem suffixPoints_length (ts : List R) : (suffixPoints ts).length = ts.length+1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [suffixPoints, ih]

theorem suffixPoints_head (ts : List R) : suffixPoints ts = ts.sum::(suffixPoints ts).tail := by
  cases ts <;> rfl

theorem suffixPoints_from_positions (x : R) (ts : List R) :
    (x::visit x ts).map (fun y => x+ts.sum-y) = suffixPoints ts := by
  induction ts generalizing x with
  | nil => simp [visit, suffixPoints]
  | cons t ts ih =>
    simp only [List.sum_cons, visit, List.map_cons, suffixPoints, add_sub_cancel_left]
    rw [← add_assoc]
    congr 1
    exact ih (x+t)

theorem vand_snoc (w : List R) (z : R) :
    vand (w++[z]) = vand w * (w.map (fun y => z-y)).prod := by
  induction w with
  | nil => simp [vand]
  | cons y w ih =>
    simp only [List.cons_append, vand, ih, differences, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    ring

theorem vand_reverse_reflected (c : R) (w : List R) :
    vand ((w.map (fun y => c-y)).reverse) = vand w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons, List.reverse_cons, vand_snoc, ih, vand]
    simp [differences, List.map_map, Function.comp_def, mul_comm]

theorem vand_chronological (ts : List R) :
    vand (suffixPoints ts).reverse = vand (0::visit 0 ts) := by
  rw [← suffixPoints_from_positions 0 ts]
  exact vand_reverse_reflected _ _

theorem list_rev_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_reverse, Fin.rev]
    congr 2
    omega

noncomputable def suffixCoordinate (m : ℕ) (i : Fin (m+1)) : Poly (Fin m) ℤ :=
  (suffixPoints (coordinateList ℤ m))[i.val]'(by simpa [coordinateList] using i.isLt)

theorem suffixCoordinate_list (m : ℕ) :
    List.ofFn (suffixCoordinate m) = suffixPoints (coordinateList ℤ m) := by
  apply List.ext_getElem
  · simp [coordinateList]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

theorem chronological_det (m : ℕ) :
    (Matrix.vandermonde (fun i : Fin (m+1) => suffixCoordinate m i.rev)).det = fullPolynomial ℤ m := by
  rw [← vand_det, list_rev_ofFn, suffixCoordinate_list, vand_chronological]
  rfl

theorem zip_powers {m : ℕ} (v : Fin m → R) (d : Fin m → ℕ) :
    ((List.ofFn v).zipWith (·^·) (List.ofFn d)).prod = ∏ i, v i^d i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.ofFn_succ (f := d), List.zipWith_cons_cons,
      List.prod_cons, ih, Fin.prod_univ_succ]

end Wronskian
