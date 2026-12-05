import ChronologicalPoints

namespace Wronskian

variable {R : Type*} [CommRing R]

theorem visit_append (x : R) (a b : List R) :
    visit x (a++b) = visit x a ++ visit (x+a.sum) b := by
  induction a generalizing x with
  | nil => simp [visit]
  | cons t a ih => simp [visit, ih, add_assoc]

theorem visit_shift (c x : R) (a : List R) :
    (visit x a).map (fun y => c+y) = visit (c+x) a := by
  induction a generalizing x with
  | nil => rfl
  | cons t a ih => simp [visit, ih, add_assoc]

private theorem neg_list_sum (a : List R) : (a.map Neg.neg).sum = -a.sum := by
  induction a with
  | nil => simp
  | cons t a ih => simp [ih, add_comm]

private theorem reverse_neg_sum (a : List R) : (a.reverse.map Neg.neg).sum = -a.sum := by
  rw [List.map_reverse, List.sum_reverse, neg_list_sum]

theorem reverse_walk (x : R) (a : List R) :
    (x :: visit x a).reverse = (x+a.sum) :: visit (x+a.sum) (a.reverse.map Neg.neg) := by
  induction a generalizing x with
  | nil => simp [visit]
  | cons t a ih =>
    conv_lhs => rw [List.reverse_cons, visit, ih]
    rw [List.reverse_cons, List.map_append, visit_append]
    rw [reverse_neg_sum]
    simp [visit, List.sum_cons, add_assoc]

theorem vand_shift (c : R) (w : List R) : vand (w.map (fun y => c+y)) = vand w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [vand, differences, List.map_map, Function.comp_def, ih]

private theorem prod_flip (x : R) (u : List R) :
    (u.map (fun y => x-y)).prod = (-1:R)^u.length * differences x u := by
  induction u with
  | nil => simp
  | cons y u ih => simp only [List.map_cons,List.prod_cons,List.length_cons,differences_cons,ih,pow_succ]; ring

theorem vand_reverse (u : List R) : vand u.reverse = (-1:R)^(u.length.choose 2)*vand u := by
  induction u with
  | nil => simp [vand]
  | cons x u ih =>
    rw [List.reverse_cons, vand_snoc, ih, List.map_reverse, List.prod_reverse, prod_flip]
    rw [List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, vand]
    ring

def crossDifferences (u v : List R) : R := (u.map (fun x => differences x v)).prod

theorem vand_append (u v : List R) :
    vand (u++v) = vand u * vand v * crossDifferences u v := by
  induction u with
  | nil => simp [vand, crossDifferences]
  | cons x u ih =>
    simp only [List.cons_append, vand, ih, crossDifferences, List.map_cons, List.prod_cons]
    simp only [differences, List.map_append, List.prod_append]
    ring

theorem vand_reverse_prefix (u v : List R) :
    vand (u.reverse++v) = (-1:R)^(u.length.choose 2)*vand (u++v) := by
  rw [vand_append, vand_append, vand_reverse]
  simp only [crossDifferences, List.map_reverse, List.prod_reverse]
  ring

/-- Reverse the first path from the common initial point to concatenate both paths. -/
theorem pinned_path_vand (a b : List R) :
    vand ((0 :: visit 0 a) ++ visit 0 b) =
      (-1:R)^((a.length+1).choose 2)*vand (0 :: visit 0 (a.reverse.map Neg.neg ++ b)) := by
  let u := 0 :: visit (0:R) a
  have hv := vand_reverse_prefix (R := R) u.reverse (visit 0 b)
  rw [List.reverse_reverse] at hv
  rw [hv]
  have hl : u.reverse.length=a.length+1 := by simp [u]
  rw [hl]
  congr 1
  have he : u.reverse ++ visit 0 b = (a.sum :: visit a.sum (a.reverse.map Neg.neg ++ b)) := by
    dsimp only [u]
    rw [reverse_walk, zero_add, visit_append, List.cons_append]
    rw [reverse_neg_sum, add_neg_cancel]
  rw [he]
  have hh := vand_shift a.sum (0 :: visit (0:R) (a.reverse.map Neg.neg ++ b))
  simpa only [List.map_cons, add_zero, visit_shift] using hh

end Wronskian
