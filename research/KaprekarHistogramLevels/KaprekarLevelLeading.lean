import KaprekarLevelCoefficients

/-! The dominant windows at every prescribed class size. -/
namespace KaprekarLevelLeading
open Polynomial Finset KaprekarImageCodes KaprekarMomentImages KaprekarLevelBags
open KaprekarLevelGeometry KaprekarLevelWindows KaprekarLevelPolynomial KaprekarLevelCoefficients

def highGain (b a d v : ℕ) : ℚ :=
  if v=2 ∧ a=1 ∧ d=rank b-1 then unitLead (order b v) else 0

def lead (b v : ℕ) : ℚ := (if v=2 then 2 else 1) / ((order b v).factorial:ℚ)

theorem family_shape {b a d v : ℕ} (hb : 4≤b) (ha : a∈Icc 1 (half b))
    (hd : d∈Icc 1 (half b)) (pv : 1≤v) :
    Shape (order b v) (broadTop b a d v+highGain b a d v) (familyPoly b a d v) := by
  obtain ⟨pa,ah⟩ := mem_Icc.mp ha
  obtain ⟨pd,dh⟩ := mem_Icc.mp hd
  have lo := low_shape (v:=v) hb pa pd
  have hi := high_shape (v:=v) (d:=d) hb pa
  have bo := both_shape (v:=v) (a:=a) (d:=d) hb
  have hh := shape_add (shape_add (shape_add (broad_shape hb pa ah pd dh pv)
    (shape_sub (lo (v-1)) (lo v))) (shape_sub (hi (v-1)) (hi v)))
    (shape_add (shape_sub (shape_sub (bo (v-2)) (bo (v-1))) (bo (v-1))) (bo v))
  have z : highTop b a d v v=0 := by
    rw [highTop,if_neg]; tauto
  have g : highTop b a d v (v-1)=highGain b a d v := by
    unfold highTop highGain
    congr 1; apply propext; omega
  simpa only [familyPoly,combine,z,g,sub_zero,add_zero] using hh

theorem leading_term {b v : ℕ} (hb : 4≤b) (pv : 1≤v) :
    (levelPoly b v).natDegree=order b v ∧ (levelPoly b v).leadingCoeff=lead b v := by
  let s:=Icc 1 (half b)
  let D:=order b v
  have one : 1∈s := mem_Icc.mpr ⟨le_rfl,by unfold half; omega⟩
  have piv : pivot b v∈s := by
    apply mem_Icc.mpr; unfold pivot half; split <;> omega
  have endpt : rank b-1∈s := by apply mem_Icc.mpr; unfold rank half; omega
  have u (a : ℕ) : (∑ d∈s,broadTop b a d v)=if a=1 then unitLead D else 0 := by
    by_cases e : a=1 <;> simp [broadTop,e,piv,D]
  have w (a : ℕ) : (∑ d∈s,highGain b a d v)=if a=1 then (if v=2 then unitLead D else 0) else 0 := by
    by_cases e : a=1 <;> by_cases two : v=2 <;> simp [highGain,e,two,endpt,D]
  have weights : (∑ a∈s,∑ d∈s,(broadTop b a d v+highGain b a d v))=lead b v := by
    simp_rw [Finset.sum_add_distrib,u,w]
    simp only [Finset.sum_ite_eq',one,if_true]
    by_cases two : v=2
    · simp [lead,two,unitLead,D,div_eq_mul_inv]; ring
    · simp [lead,two,unitLead,D,div_eq_mul_inv]
  have merged := shape_sum s D (fun a => ∑ d∈s,(broadTop b a d v+highGain b a d v))
    (fun a => ∑ d∈s,familyPoly b a d v) (fun a ha =>
      shape_sum s D _ _ (fun d hd => family_shape hb ha hd pv))
  rw [weights] at merged
  have pos : 0<D := by unfold D order rank; split <;> omega
  have const : Shape D 0 (C ((hit v 1+singleSum b (hit v):ℕ):ℚ)) :=
    negligible (by rw [natDegree_C]; exact pos)
  have all : Shape D (lead b v) (levelPoly b v) := by
    simpa only [levelPoly,zero_add] using shape_add const merged
  have nz : lead b v≠0 := by unfold lead; split <;> positivity
  have deg := natDegree_eq_of_le_of_coeff_ne_zero all.1 (all.2 ▸ nz)
  exact ⟨deg,by rw [← coeff_natDegree,deg]; exact all.2⟩

end KaprekarLevelLeading
