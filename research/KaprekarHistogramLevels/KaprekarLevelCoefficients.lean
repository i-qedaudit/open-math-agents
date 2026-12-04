import KaprekarLevelPolynomial

/-! Top coefficients of the individual windows, including inactive product constraints. -/
namespace KaprekarLevelCoefficients
open Polynomial Finset KaprekarImageCodes KaprekarMultiplicityKernels KaprekarMomentTerms
open KaprekarLevelGeometry KaprekarLevelPolynomial KaprekarMomentWindows

def order (b v : ℕ) := if v=1 then rank b else rank b-1
def unitLead (D : ℕ) : ℚ := (D.factorial:ℚ)⁻¹
def Shape (D : ℕ) (u : ℚ) (p : ℚ[X]) := p.natDegree≤D ∧ p.coeff D=u

theorem shape_add {D : ℕ} {u v : ℚ} {p q : ℚ[X]} (h : Shape D u p) (k : Shape D v q) :
    Shape D (u+v) (p+q) := ⟨natDegree_add_le_of_degree_le h.1 k.1,by rw [coeff_add,h.2,k.2]⟩

theorem shape_sub {D : ℕ} {u v : ℚ} {p q : ℚ[X]} (h : Shape D u p) (k : Shape D v q) :
    Shape D (u-v) (p-q) := ⟨(natDegree_sub_le _ _).trans (max_le h.1 k.1),by rw [coeff_sub,h.2,k.2]⟩

theorem shape_sum {α : Type*} (s : Finset α) (D : ℕ) (u : α → ℚ) (p : α → ℚ[X])
    (h : ∀ i∈s, Shape D (u i) (p i)) : Shape D (∑ i∈s,u i) (∑ i∈s,p i) :=
  ⟨natDegree_sum_le_of_forall_le _ _ (fun i hi => (h i hi).1),
    by rw [finsetSum_coeff]; exact sum_congr rfl fun i hi => (h i hi).2⟩

theorem negligible {D : ℕ} {p : ℚ[X]} (lt : p.natDegree<D) : Shape D 0 p :=
  ⟨lt.le,coeff_eq_zero_of_natDegree_lt lt⟩

theorem zero_shape (D : ℕ) : Shape D 0 0 := by simp [Shape]

private theorem one_tuple {v : ℕ} (p : 0<v) : tuples 1 v={[v]} := by
  ext xs
  rw [mem_tuples,Finset.mem_singleton]
  cases xs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp_all
    | cons y ys => simp

private theorem small {b a d v D : ℕ} {c : Term} (h : free b a d c<D) :
    Shape D 0 (windowPoly b a d c v) := by
  by_cases ok : enabled b a d c
  · rw [windowPoly,if_pos ok]; exact negligible ((kernel_degree ..).1.trans_lt h)
  · rw [windowPoly,if_neg ok]; exact zero_shape _

private theorem no_product {b a d v : ℕ} {c : Term} (ac : axes b a d c=0) (ne : v≠1) :
    windowPoly b a d c v=0 := by
  by_cases ok : enabled b a d c <;> simp [windowPoly,ok,fixedPoly,ac,tuples,ne]

private theorem full {b a d v D : ℕ} {c : Term} (ok : enabled b a d c)
    (f : free b a d c=D) (one : (tuples (axes b a d c) v).card=1) :
    Shape D (unitLead D) (windowPoly b a d c v) := by
  rw [windowPoly,if_pos ok,f]
  obtain ⟨bd,top⟩ := kernel_degree (axes b a d c) D v
  exact ⟨bd,by rw [top,one]; simp [unitLead]⟩

def pivot (b v : ℕ) := if v=1 then half b else half b-1
def broadTop (b a d v : ℕ) : ℚ :=
  if a=1 ∧ d=pivot b v then unitLead (order b v) else 0

theorem broad_shape {b a d v : ℕ} (hb : 4≤b) (pa : 1≤a) (ah : a≤half b) (pd : 1≤d)
    (dh : d≤half b) (pv : 1≤v) : Shape (order b v) (broadTop b a d v) (windowPoly b a d broad v) := by
  have ok : enabled b a d broad := by simp [enabled,broad]
  by_cases one : v=1
  · subst v
    simp only [order,broadTop,pivot,if_true]
    obtain ⟨main,other⟩ := broad_singleton hb pa ah pd dh
    split
    · rename_i h
      obtain ⟨ac,fr⟩ := main h
      exact full ok fr (by simp [ac,tuples])
    · rename_i h; exact small (other h)
  · simp only [order,broadTop,pivot,one,if_false]
    obtain ⟨main,other⟩ := broad_multiple hb pa ah pd dh
    split
    · rename_i h
      obtain ⟨ac,fr⟩ := main h
      exact full ok fr (by rw [ac,one_tuple pv,Finset.card_singleton])
    · rename_i h; rcases other h with no|few
      · rw [no_product no one]; exact zero_shape _
      · exact small few

theorem low_shape {b a d v : ℕ} (hb : 4≤b) (pa : 1≤a) (pd : 1≤d) (t : ℕ) :
    Shape (order b v) 0 (windowPoly b a d low t) := by
  by_cases ok : enabled b a d low
  · have h := low_free hb pa pd ok
    apply small; unfold order; split <;> omega
  · rw [windowPoly,if_neg ok]; exact zero_shape _

theorem both_shape {b a d v : ℕ} (hb : 4≤b) (t : ℕ) :
    Shape (order b v) 0 (windowPoly b a d both t) := by
  apply small; rw [intersection_empty]; unfold order rank; split <;> omega

def highTop (b a d v t : ℕ) : ℚ :=
  if v≠1 ∧ a=1 ∧ d=rank b-1 ∧ t=1 then unitLead (order b v) else 0

theorem high_shape {b a d v : ℕ} (hb : 4≤b) (pa : 1≤a) (t : ℕ) :
    Shape (order b v) (highTop b a d v t) (windowPoly b a d high t) := by
  by_cases ok : enabled b a d high
  · have ac := (high_dims (by omega : 2≤b) pa ok).1
    obtain ⟨main,other⟩ := high_critical hb pa ok
    by_cases special : a=1 ∧ d=rank b-1
    · have fr := main special
      by_cases one : v=1
      · simp only [highTop,one,ne_eq,not_true_eq_false,false_and,if_false,order,if_true]
        apply small; rw [fr]; unfold rank; omega
      · by_cases hit : t=1
        · subst t
          rw [highTop,if_pos ⟨one,special.1,special.2,rfl⟩,order,if_neg one]
          apply full
          · exact ok
          · exact fr
          · simp [ac,tuples]
        · simp only [highTop,hit,and_false,if_false]
          rw [no_product ac hit]; exact zero_shape _
    · have f := other special
      have no : ¬(v≠1 ∧ a=1 ∧ d=rank b-1 ∧ t=1) := fun z => special ⟨z.2.1,z.2.2.1⟩
      rw [highTop,if_neg no]
      apply small; unfold order; split <;> omega
  · have no : ¬(v≠1 ∧ a=1 ∧ d=rank b-1 ∧ t=1) := by
      rintro ⟨_,rfl,rfl,_⟩
      exact ok (high_exists hb)
    rw [highTop,if_neg no,windowPoly,if_neg ok]; exact zero_shape _

end KaprekarLevelCoefficients
