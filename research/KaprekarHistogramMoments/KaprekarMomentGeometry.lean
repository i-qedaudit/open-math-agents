import KaprekarMomentWindows
import KaprekarMomentPolynomial

/-! Count active labels and isolate the unique term of full degree. -/
namespace KaprekarMomentGeometry
open Finset KaprekarImageCodes KaprekarFiberFactors KaprekarMomentBags KaprekarMomentTerms
open KaprekarMomentWindows KaprekarMomentPolynomial

def bins (b a d : ℕ) (c : Term) := Ico (start a d c) (start a d c+width b a d c) ∩ active b a d
def degree (b k : ℕ) := rank b+k*KaprekarFiberFactors.interior b

private theorem lists (e : ℕ → ℕ) (lo q : ℕ) :
    (powers e lo q).length=q ∧ (powers e lo q).sum=∑ j∈range q, e (lo+j) ∧
    numerator (powers e lo q)=∏ j∈range q, (e (lo+j)).factorial := by
  induction q with
  | zero => simp [powers,numerator]
  | succ q ih =>
    obtain ⟨len,val,prod⟩ := ih
    simp [powers,numerator,List.sum_append,List.prod_append,len,val,numerator] at prod ⊢
    simp [Finset.sum_range_succ,Finset.prod_range_succ,prod]

private theorem addends (b a d : ℕ) (c : Term) :
    (exponents b a d c).sum=(bins b a d c).card*c.power := by
  rw [exponents,(lists ..).2.1]
  let lo:=start a d c
  let q:=width b a d c
  have e := sum_Ico_eq_sum_range (exponent b a d c) lo (lo+q)
  rw [Nat.add_sub_cancel_left] at e
  rw [← e]
  simp [exponent,Finset.sum_ite_mem,bins,lo,q]

theorem order_eq (b a d : ℕ) (c : Term) :
    order (exponents b a d c) 0 0=width b a d c+(bins b a d c).card*c.power := by
  unfold order
  rw [addends]
  simp [exponents,(lists ..).1]

theorem numerator_eq (b a d : ℕ) (c : Term) :
    numerator (exponents b a d c)=c.power.factorial^(bins b a d c).card := by
  rw [exponents,(lists ..).2.2]
  let lo:=start a d c
  let q:=width b a d c
  have e := prod_Ico_eq_prod_range (fun j => (exponent b a d c j).factorial) lo (lo+q)
  rw [Nat.add_sub_cancel_left] at e
  rw [← e]
  simp only [exponent,apply_ite Nat.factorial,Nat.factorial_zero,Finset.prod_ite_mem,Finset.prod_const]
  rfl

private theorem cap_width (b a d : ℕ) (c : Term) : width b a d c≤rank b := by
  unfold width stop; omega

private theorem cap_bins (b a d : ℕ) (pd : 1≤d) (c : Term) :
    (bins b a d c).card≤KaprekarFiberFactors.interior b := by
  have sub : bins b a d c ⊆ Icc 1 (KaprekarFiberFactors.interior b) := by
    intro j hj
    have h := mem_Icc.mp (mem_inter.mp hj).2
    exact mem_Icc.mpr ⟨by omega,h.2⟩
  have h := card_le_card sub
  simpa [Nat.card_Icc] using h

private theorem pure_counts (b k : ℕ) :
    width b 1 1 (plain k)=rank b ∧ (bins b 1 1 (plain k)).card=KaprekarFiberFactors.interior b := by
  have span : start 1 1 (plain k)=0 := by simp [start,plain,lower]
  have w : width b 1 1 (plain k)=rank b := by rw [width,span]; simp [stop,plain]
  refine ⟨w,?_⟩
  have bns : bins b 1 1 (plain k)=Icc 1 (KaprekarFiberFactors.interior b) := by
    ext j
    simp only [bins,active,span,w,zero_add,mem_inter,mem_Ico,mem_Icc]
    unfold KaprekarFiberFactors.interior half rank at *
    omega
  rw [bns,Nat.card_Icc]; omega

theorem unique_top (b k : ℕ) :
    order (exponents b 1 1 (plain k)) 0 0=degree b k ∧
    numerator (exponents b 1 1 (plain k))=k.factorial^(KaprekarFiberFactors.interior b) := by
  obtain ⟨w,n⟩ := pure_counts b k
  rw [order_eq,numerator_eq,w,n]
  simp [plain,degree,Nat.mul_comm]

theorem other_order {b a d k : ℕ} (pa : 1≤a) (pd : 1≤d) (hk : 1≤k)
    (other : a≠1 ∨ d≠1) (ah : a≤half b) (dh : d≤half b) :
    order (exponents b a d (plain k)) 0 0<degree b k := by
  rw [order_eq]
  change width b a d (plain k)+(bins b a d (plain k)).card*k<rank b+k*KaprekarFiberFactors.interior b
  have wa := cap_width b a d (plain k)
  have ca := cap_bins b a d pd (plain k)
  rcases other with ne|ne
  · have less : width b a d (plain k)<rank b := by
      unfold width stop start lower rank half at *; simp [plain]; omega
    nlinarith [Nat.mul_le_mul_right k ca]
  · have sub : bins b a d (plain k)⊆Icc 2 (KaprekarFiberFactors.interior b) := by
      intro j hj
      have h := mem_Icc.mp (mem_inter.mp hj).2
      exact mem_Icc.mpr ⟨by omega,h.2⟩
    have hh : 1≤KaprekarFiberFactors.interior b := by unfold KaprekarFiberFactors.interior half at *; omega
    have card := Finset.card_le_card sub
    rw [Nat.card_Icc] at card
    have lt : (bins b a d (plain k)).card<KaprekarFiberFactors.interior b := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_right lt hk]

theorem mixed_order {b a d k : ℕ} (hb : 2≤b) (pa : 1≤a) (pd : 1≤d)
    (ah : a≤half b) (dh : d≤half b) {c : Term} (mix : c∈mixed k) (ok : enabled b a d c) :
    order (exponents b a d c) 0 0<degree b k := by
  obtain ⟨lt,flags⟩ := mixed_bounds mix
  rw [order_eq,degree]
  have wa := cap_width b a d c
  have ca := cap_bins b a d pd c
  by_cases pos : 0<KaprekarFiberFactors.interior b
  · nlinarith [Nat.mul_le_mul_right c.power ca,Nat.mul_lt_mul_of_pos_right lt pos]
  · have bb : b=2 ∨ b=3 := by unfold KaprekarFiberFactors.interior half at *; omega
    have ea : a=1 := by unfold half at *; omega
    have ed : d=1 := by unfold half at *; omega
    subst a; subst d
    have wlt : width b 1 1 c<rank b := by
      rcases c with ⟨t,l,h⟩
      rcases bb with rfl|rfl <;> cases l <;> cases h <;>
        norm_num [width,start,stop,lower,rank,enabled] at *
    have zero : KaprekarFiberFactors.interior b=0 := by omega
    simp [zero,show (bins b 1 1 c).card=0 by omega,wlt]

end KaprekarMomentGeometry
