import AlternatingWords

/-! The fourth power of the Vandermonde over a complete finite field. -/

namespace Wronskian
open Finset
variable {K : Type*} [Field K] [DecidableEq K]

def rows (s : Finset K) : K := ∏ x ∈ s, ∏ y ∈ s.erase x, (y-x)^2

theorem rows_insert (s : Finset K) (x : K) (hx : x ∉ s) :
    rows (insert x s) = (∏ y ∈ s, (y-x))^4 * rows s := by
  rw [rows, prod_insert hx, erase_insert hx]
  have he (y : K) (hy : y ∈ s) : (insert x s).erase y = insert x (s.erase y) := by
    ext z
    have hn : x ≠ y := fun h => hx (h ▸ hy)
    simp only [mem_erase, mem_insert]
    by_cases hzx : z=x
    · subst z; simp [hn]
    · simp [hzx]
  have hrow (y : K) (hy : y ∈ s) :
      (∏ z ∈ (insert x s).erase y, (z-y)^2) = (y-x)^2 * ∏ z ∈ s.erase y, (z-y)^2 := by
    rw [he y hy, prod_insert (fun h => hx (mem_of_mem_erase h))]
    congr 1
    ring
  rw [prod_congr rfl hrow, prod_mul_distrib, ← mul_assoc]
  unfold rows
  simp only [prod_pow]
  ring

theorem rows_vand (w : List K) (hw : w.Nodup) : rows w.toFinset = vand w ^ 4 := by
  induction w with
  | nil => simp [rows, vand]
  | cons x w ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hw
    rw [List.toFinset_cons, rows_insert _ _ (by simpa using hx), ih ht, vand, mul_pow]
    rw [List.prod_toFinset _ ht, differences]

theorem field_nonzero_product [Fintype K] : (∏ y ∈ (univ : Finset K).erase 0, y) = -1 := by
  let e : Kˣ ↪ K := ⟨Units.val, Units.val_injective⟩
  have he : univ.map e = (univ : Finset K).erase 0 := by
    ext y
    simp only [mem_map, mem_univ, true_and, mem_erase, and_true, e, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨z,h⟩ => h ▸ z.ne_zero, fun h => ⟨Units.mk0 y h, rfl⟩⟩
  rw [← he, prod_map]
  change (∏ y : Kˣ, (y : K)) = -1
  exact (map_prod (Units.coeHom K) (fun y : Kˣ => y) univ).symm.trans
    (congrArg Units.val (FiniteField.prod_univ_units_id_eq_neg_one (K := K)))

theorem field_difference_product [Fintype K] (x : K) :
    (∏ y ∈ (univ : Finset K).erase x, (y-x)) = -1 := by
  rw [← field_nonzero_product (K := K)]
  apply prod_bij' (fun y _ => y-x) (fun z _ => z+x)
  · intro y hy
    simpa using sub_ne_zero.mpr (mem_erase.mp hy).1
  · intro z hz
    simpa using (mem_erase.mp hz).1
  · simp
  · simp
  · simp

theorem field_vand_fourth [Fintype K] (w : List K) (hw : w.Nodup) (he : w.toFinset = univ) :
    vand w ^ 4 = 1 := by
  rw [← rows_vand _ hw, he]
  apply prod_eq_one
  intro x _
  rw [prod_pow, field_difference_product]
  norm_num

end Wronskian
