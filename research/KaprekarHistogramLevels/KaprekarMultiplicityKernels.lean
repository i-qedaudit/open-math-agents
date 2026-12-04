import KaprekarMomentPolynomial

/-! Ordered factorizations and the stars-and-bars kernel for a prescribed product. -/
namespace KaprekarMultiplicityKernels
open Finset Polynomial KaprekarMomentPolynomial

def tuples : ℕ → ℕ → Finset (List ℕ)
  | 0, v => if v=1 then {[]} else ∅
  | a+1, v => v.divisors.biUnion (fun d => (tuples a (v/d)).image (d::·))

theorem mem_tuples (a v : ℕ) (xs : List ℕ) :
    xs∈tuples a v ↔ xs.length=a ∧ (∀ d∈xs,0<d) ∧ xs.prod=v := by
  induction a generalizing v xs with
  | zero =>
    cases xs with
    | nil => by_cases e : v=1 <;> simp_all [tuples,eq_comm]
    | cons x xs => by_cases e : v=1 <;> simp [tuples,e]
  | succ a ih =>
    rw [tuples,mem_biUnion]
    constructor
    · rintro ⟨d,hd,hx⟩
      obtain ⟨ys,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨len,pos,prod⟩ := (ih ..).mp hy
      obtain ⟨dv,vn⟩ := Nat.mem_divisors.mp hd
      have dp : 0<d := by by_contra! z; simp_all
      exact ⟨by simp [len],fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ dp) (pos e),
        by rw [List.prod_cons,prod,Nat.mul_div_cancel' dv]⟩
    · rintro ⟨len,pos,pr⟩
      cases xs with
      | nil => simp at len
      | cons d ys =>
        have dp := pos d List.mem_cons_self
        have yp : 0<ys.prod := List.prod_pos (fun j hj => pos j (List.mem_cons_of_mem d hj))
        have val : v=d*ys.prod := pr.symm
        refine ⟨d,Nat.mem_divisors.mpr ⟨⟨ys.prod,val⟩,by rw [val]; positivity⟩,
          mem_image.mpr ⟨ys,(ih ..).mpr ⟨by simpa using len,fun j hj => pos j (List.mem_cons_of_mem d hj),?_⟩,rfl⟩⟩
        rw [val,Nat.mul_div_cancel_left _ dp]

def excess (xs : List ℕ) := (xs.map (·-1)).sum

theorem excess_bound {xs : List ℕ} (h : ∀ d∈xs,0<d) : excess xs+1≤xs.prod := by
  induction xs with
  | nil => simp [excess]
  | cons a xs ih =>
    have a1:=h a List.mem_cons_self
    have rest:=ih (fun j hj => h j (List.mem_cons_of_mem a hj))
    have p := Nat.mul_le_mul_left a rest
    have t := Nat.mul_le_mul_right (excess xs) a1
    change (a-1+excess xs)+1≤a*xs.prod
    nlinarith [Nat.sub_add_cancel a1]

def count (a f n v : ℕ) :=
  ∑ xs∈tuples a v, if excess xs≤n then (n-excess xs+f).choose f else 0

noncomputable def fixedPoly (a f v : ℕ) : ℚ[X] :=
  ∑ xs∈tuples a v, (choosePoly f f).comp (X-C (excess xs:ℚ))

theorem polynomial_count {n v : ℕ} (cap : v≤n+1) (a f : ℕ) :
    (fixedPoly a f v).eval (n:ℚ)=(count a f n v:ℚ) := by
  simp only [fixedPoly,count,Polynomial.eval_finsetSum,Nat.cast_sum]
  apply sum_congr rfl
  intro xs mem
  obtain ⟨_,pos,p⟩ := (mem_tuples ..).mp mem
  have bound := excess_bound pos
  have fit : excess xs≤n := by omega
  rw [if_pos fit,eval_comp,eval_sub,eval_X,eval_C,← Nat.cast_sub fit,choose_eval]

theorem kernel_degree (a f v : ℕ) :
    (fixedPoly a f v).natDegree≤f ∧
    (fixedPoly a f v).coeff f=((tuples a v).card:ℚ)/(f.factorial:ℚ) := by
  let term (xs : List ℕ) := (choosePoly f f).comp (X-C (excess xs:ℚ))
  have td (xs : List ℕ) : (term xs).natDegree=f := by
    dsimp only [term]; rw [natDegree_comp,choose_degree,natDegree_X_sub_C,mul_one]
  have top (xs : List ℕ) : (term xs).coeff f=(f.factorial:ℚ)⁻¹ := by
    calc _ = (term xs).leadingCoeff := by simpa only [td] using coeff_natDegree (p:=term xs)
         _ = _ := by
           have non : (X-C (excess xs:ℚ)).natDegree≠0 := by rw [natDegree_X_sub_C]; decide
           have lead : (choosePoly f f).leadingCoeff=(f.factorial:ℚ)⁻¹ := by
             simpa only [← coeff_natDegree,choose_degree] using choose_top f f
           dsimp only [term]; rw [leadingCoeff_comp non,lead,leadingCoeff_X_sub_C,one_pow,mul_one]
  change (∑ xs∈tuples a v, term xs).natDegree≤f ∧ _
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun xs _ => (td xs).le),?_⟩
  change (∑ xs∈tuples a v, term xs).coeff f=_
  simp [finsetSum_coeff,top,div_eq_mul_inv]

end KaprekarMultiplicityKernels
