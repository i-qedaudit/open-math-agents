import KaprekarMomentFormula
import KaprekarMomentGeometry

/-! The degree and leading coefficient of the polynomial for every positive moment. -/
namespace KaprekarMomentLeading
open Polynomial Finset KaprekarImageCodes KaprekarMomentPolynomial KaprekarMomentTerms KaprekarMomentWindows
open KaprekarMomentGeometry KaprekarMomentFormula KaprekarMomentImages

private def Shape (d : ℕ) (v : ℚ) (p : ℚ[X]) := p.natDegree≤d ∧ p.coeff d=v

private theorem add_shape {d : ℕ} {v u : ℚ} {p q : ℚ[X]} (a : Shape d v p) (b : Shape d u q) :
    Shape d (v+u) (p+q) :=
  ⟨natDegree_add_le_of_degree_le a.1 b.1,by rw [coeff_add,a.2,b.2]⟩

private theorem zero_shape (d : ℕ) : Shape d 0 0 := by simp [Shape]

private theorem negligible {p : ℚ[X]} {d : ℕ} (h : p.natDegree<d) : Shape d 0 p :=
  ⟨h.le,coeff_eq_zero_of_natDegree_lt h⟩

private theorem sum_shape {α : Type*} (s : Finset α) (d : ℕ) (v : α → ℚ) (p : α → ℚ[X])
    (h : ∀ x∈s, Shape d (v x) (p x)) : Shape d (∑ x∈s,v x) (∑ x∈s,p x) :=
  ⟨natDegree_sum_le_of_forall_le _ _ (fun x hx => (h x hx).1),
    by rw [finsetSum_coeff]; exact sum_congr rfl (fun x hx => (h x hx).2)⟩

private theorem list_zero {α : Type*} (s : List α) (d : ℕ) (p : α → ℚ[X])
    (h : ∀ x∈s, Shape d 0 (p x)) : Shape d 0 (s.map p).sum := by
  induction s with
  | nil => exact zero_shape _
  | cons a s ih =>
    simpa only [List.map_cons,List.sum_cons,add_zero] using
      add_shape (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

def lead (b k : ℕ) : ℚ :=
  (k.factorial : ℚ)^KaprekarFiberFactors.interior b / (KaprekarMomentGeometry.degree b k).factorial

private theorem family_shape {b a d k : ℕ} (hb : 2≤b) (hk : 1≤k) (pa : 1≤a) (ah : a≤half b)
    (pd : 1≤d) (dh : d≤half b) : Shape (KaprekarMomentGeometry.degree b k)
      (if a=1 ∧ d=1 then lead b k else 0) (familyPoly b a d k) := by
  let D := KaprekarMomentGeometry.degree b k
  have mixed_terms : Shape D 0 ((mixed k).map (termPoly b a d)).sum := by
    apply list_zero
    intro c hc
    by_cases ok : enabled b a d c
    · rw [termPoly,if_pos ok]
      exact negligible ((degree_bound ..).trans_lt (mixed_order hb pa pd ah dh hc ok))
    · rw [termPoly,if_neg ok]; exact zero_shape _
  have even : enabled b a d (plain k) := by simp [enabled,plain]
  have p : Shape D (if a=1 ∧ d=1 then lead b k else 0) (termPoly b a d (plain k)) := by
    rw [termPoly,if_pos even]
    by_cases same : a=1 ∧ d=1
    · obtain ⟨rfl,rfl⟩ := same
      rw [if_pos ⟨rfl,rfl⟩]
      obtain ⟨d,n⟩ := unique_top b k
      refine ⟨(degree_bound _ _ _).trans d.le,?_⟩
      change (poly _ 0 0).coeff (KaprekarMomentGeometry.degree b k)=lead b k
      rw [← d,KaprekarMomentPolynomial.top_coefficient,n,d,lead,Nat.cast_pow]
    · rw [if_neg same]
      exact negligible ((degree_bound ..).trans_lt (other_order pa pd hk (by tauto) ah dh))
  simpa only [familyPoly,terms,List.map_cons,List.sum_cons,add_zero] using add_shape p mixed_terms

theorem leading_term {b k : ℕ} (hb : 2≤b) (hk : 1≤k) :
    (momentPoly b k).natDegree=KaprekarMomentGeometry.degree b k ∧
    (momentPoly b k).leadingCoeff=lead b k := by
  let s:=Icc 1 (half b)
  let D:=KaprekarMomentGeometry.degree b k
  have one : 1∈s := mem_Icc.mpr ⟨le_rfl,by unfold half; omega⟩
  have merged := sum_shape s D
    (fun a => ∑ d∈s, if a=1 ∧ d=1 then lead b k else 0)
    (fun a => ∑ d∈s, familyPoly b a d k) (fun a ha =>
      sum_shape s D _ _ (fun d hd =>
        family_shape hb hk (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 (mem_Icc.mp hd).1 (mem_Icc.mp hd).2))
  have val (a : ℕ) : (∑ d∈s,if a=1 ∧ d=1 then lead b k else 0) =
      if a=1 then lead b k else 0 := by
    by_cases e : a=1 <;> simp [e,one]
  simp_rw [val] at merged
  simp only [Finset.sum_ite_eq',one,if_true] at merged
  have positive : 0<D := by dsimp [D,KaprekarMomentGeometry.degree,rank]; omega
  have const : Shape D 0 (C ((1+soloSum b k : ℕ):ℚ)) := negligible (by rw [natDegree_C]; exact positive)
  have main : Shape D (lead b k) (momentPoly b k) := by
    simpa only [momentPoly,zero_add] using add_shape const merged
  have nz : lead b k≠0 := by unfold lead; positivity
  have nd := natDegree_eq_of_le_of_coeff_ne_zero main.1 (main.2 ▸ nz)
  exact ⟨nd,by rw [← coeff_natDegree,nd]; exact main.2⟩

/-- The zeroth power counts every attainable histogram once. -/
theorem count_leading {b : ℕ} (hb : 2≤b) :
    (momentPoly b 0).natDegree=rank b ∧
      (momentPoly b 0).leadingCoeff=(half b : ℚ)/(rank b).factorial := by
  let R:=rank b
  let s:=Icc 1 (half b)
  let v : ℚ := (R.factorial : ℚ)⁻¹
  have pos : 0<R := by dsimp [R,rank]; omega
  have one : 1∈s := mem_Icc.mpr ⟨le_rfl,by unfold half; omega⟩
  have card : s.card=half b := by simp [s,Nat.card_Icc]
  have shape (a d : ℕ) (ha : a∈s) (hd : d∈s) :
      Shape R (if a=1 then v else 0) (familyPoly b a d 0) := by
    let c:=plain 0
    have ok : enabled b a d c := by simp [c,enabled,plain]
    change Shape R _ (termPoly b a d c+0)
    rw [add_zero,termPoly,if_pos ok]
    have eq : order (exponents b a d c) 0 0=R-lower a d := by
      rw [order_eq]; simp [width,start,stop,c,plain,R]
    by_cases e : a=1
    · subst a
      have ord : order (exponents b 1 d c) 0 0=R := by simpa [lower] using eq
      rw [if_pos rfl]
      refine ⟨(degree_bound ..).trans ord.le,?_⟩
      rw [← ord,KaprekarMomentPolynomial.top_coefficient,numerator_eq,ord]
      simp [c,plain,v]
    · rw [if_neg e]
      have ap := (mem_Icc.mp ha).1
      have dp := (mem_Icc.mp hd).1
      have elt : R-lower a d<R := by unfold lower; omega
      exact negligible ((degree_bound ..).trans_lt (eq ▸ elt))
  have merged := sum_shape s R (fun a => ∑ _d∈s, if a=1 then v else 0)
    (fun a => ∑ d∈s, familyPoly b a d 0) (fun a ha => sum_shape s R _ _ (fun d hd => shape a d ha hd))
  have weights (a : ℕ) : (∑ _d∈s,if a=1 then v else 0)=if a=1 then (half b:ℚ)*v else 0 := by
    by_cases e : a=1 <;> simp [e,card]
  simp_rw [weights] at merged
  simp only [Finset.sum_ite_eq',one,if_true] at merged
  have const : Shape R 0 (C ((1+soloSum b 0 : ℕ):ℚ)) := negligible (by rw [natDegree_C]; exact pos)
  have final : Shape R ((half b:ℚ)*v) (momentPoly b 0) := by
    simpa only [momentPoly,zero_add] using add_shape const merged
  have hp : 0<half b := by unfold half; omega
  have nz : (half b:ℚ)*v≠0 := by dsimp [v]; positivity
  have nd := natDegree_eq_of_le_of_coeff_ne_zero final.1 (final.2 ▸ nz)
  exact ⟨nd,by rw [← coeff_natDegree,nd]; simpa only [div_eq_mul_inv] using final.2⟩

end KaprekarMomentLeading
