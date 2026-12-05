import PinRows
import PinGrading

namespace Wronskian
open Finset MvPolynomial

noncomputable section

def armWeight {r k : ℕ} : Fin r ⊕ Fin k → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

def inGrade {r k : ℕ} (n : ℕ) (v : ArmPoly r k) : Prop :=
  gradeBy armWeight v = Polynomial.monomial n v

theorem inGrade_zero (r k n : ℕ) : inGrade n (0 : ArmPoly r k) := by simp [inGrade]

theorem inGrade_add {r k n : ℕ} {v z : ArmPoly r k} (hv : inGrade n v) (hz : inGrade n z) :
    inGrade n (v+z) := by
  unfold inGrade at *
  rw [map_add, hv, hz, map_add]

theorem inGrade_visit {r k n : ℕ} {z : ArmPoly r k} (hz : inGrade n z) (ts : List (ArmPoly r k))
    (ht : ∀ x ∈ ts, inGrade n x) : ∀ v ∈ visit z ts, inGrade n v := by
  induction ts generalizing z with
  | nil => simp [visit]
  | cons x ts ih =>
    have h := inGrade_add hz (ht x List.mem_cons_self)
    intro v hv
    rcases List.mem_cons.mp hv with he | hv
    · exact he ▸ h
    · exact ih h (fun t hmem => ht t (by simp [hmem])) v hv

theorem inGrade_sum {r k n : ℕ} (ts : List (ArmPoly r k)) (ht : ∀ x ∈ ts, inGrade n x) :
    inGrade n ts.sum := by
  induction ts with
  | nil => exact inGrade_zero _ _ _
  | cons x ts ih =>
    exact inGrade_add (ht x List.mem_cons_self) (ih (fun t hmem => ht t (by simp [hmem])))

theorem left_inGrade (r k : ℕ) : ∀ y ∈ leftSteps r k, inGrade 0 y := by
  intro y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  simp [inGrade, gradeBy, armWeight]

theorem right_inGrade (r k : ℕ) : ∀ y ∈ rightSteps r k, inGrade 1 y := by
  intro y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  simp [inGrade, gradeBy, armWeight]

theorem uniform_arm_weight (r k p : ℕ) :
    gradeIndex (armWeight (r:=r) (k:=k)) (uniform p) = k*p := by
  rw [gradeIndex, Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fintype.sum_sum_type]
  simp [armWeight]

def rowGrade (r : ℕ) {m : ℕ} (i : Fin m) : ℕ := if r < i.val then 1 else 0

theorem arm_point_parts (r k : ℕ) (i : Fin (r+k+1)) :
    inGrade (rowGrade r i) (armPoint true r k i) ∧
    armPoint false r k i = (if r < i.val then (leftSteps r k).sum else 0) + armPoint true r k i := by
  let l := (0:ArmPoly r k) :: visit 0 (leftSteps r k)
  let t := visit (0:ArmPoly r k) (rightSteps r k)
  let base := (leftSteps r k).sum
  have hl : l.length=r+1 := by simp [l, leftSteps]
  have ht : t.length=k := by simp [t, rightSteps]
  have hc : armRows true r k = l++t := rfl
  have hu : armRows false r k = l++t.map (fun x => base+x) := by
    simp [armRows, l, t, base, visit_shift]
  unfold armPoint
  simp only [hc, hu]
  by_cases hi : i.val < l.length
  · have hn : ¬ r < i.val := by omega
    simp only [List.getElem_append_left hi, if_neg hn, zero_add, rowGrade, and_true]
    have hm : l[i.val] ∈ l := List.getElem_mem _
    rcases List.mem_cons.mp hm with he | he
    · rw [he]
      exact inGrade_zero _ _ _
    · exact inGrade_visit (inGrade_zero _ _ _) _ (left_inGrade r k) _ he
  · have hy : r < i.val := by omega
    have hle : l.length ≤ i.val := by omega
    simp only [List.getElem_append_right hle, List.getElem_map, if_pos hy, rowGrade]
    refine ⟨?_, rfl⟩
    exact inGrade_visit (inGrade_zero _ _ _) _ (right_inGrade r k) _ (List.getElem_mem _)

theorem point_top (r k : ℕ) (i : Fin (r+k+1)) :
    (gradeBy armWeight (armPoint false r k i)).natDegree ≤ rowGrade r i ∧
    (gradeBy armWeight (armPoint false r k i)).coeff (rowGrade r i) = armPoint true r k i := by
  obtain ⟨hc, hv⟩ := arm_point_parts r k i
  have hb := inGrade_sum _ (left_inGrade r k)
  unfold inGrade at hc hb
  rw [hv, map_add, hc]
  by_cases hi : r < i.val
  · rw [if_pos hi, hb]
    simp only [rowGrade, if_pos hi]
    constructor
    · exact (Polynomial.natDegree_add_le ..).trans (max_le
        ((Polynomial.natDegree_monomial_le _).trans (by decide : 0≤1)) (Polynomial.natDegree_monomial_le _))
    · simp
  · rw [if_neg hi, map_zero, zero_add]
    exact ⟨Polynomial.natDegree_monomial_le _, Polynomial.coeff_monomial_same ..⟩

def suffixDegree {m : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin (m+1))) : ℕ :=
  ∑ i, if r < i.val then (σ i).val else 0

theorem pin_selects_word (p r k : ℕ) (σ : Equiv.Perm (Fin (r+k+1))) :
    coeff (uniform p) (∏ i, (armPoint true r k i)^(σ i).val) =
      if suffixDegree r σ = k*p then coeff (uniform p) (∏ i, (armPoint false r k i)^(σ i).val) else 0 := by
  have h := coefficient_of_pin armWeight (uniform p) (armPoint false r k) (armPoint true r k)
    (rowGrade r) (fun i => (σ i).val) (fun i => (arm_point_parts r k i).1)
    (fun i => (point_top r k i).1) (fun i => (point_top r k i).2)
  have hs : (∑ i : Fin (r+k+1), rowGrade r i*(σ i).val) = suffixDegree r σ := by
    unfold suffixDegree
    apply Finset.sum_congr rfl
    intro i _
    by_cases hlt : r < i.val <;> simp [rowGrade, hlt]
  rw [uniform_arm_weight, hs] at h
  by_cases he : suffixDegree r σ = k*p
  · rw [if_pos he] at h ⊢
    exact h
  · rw [if_neg he] at h ⊢
    exact h

end
end Wronskian
