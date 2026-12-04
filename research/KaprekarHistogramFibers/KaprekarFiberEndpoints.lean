import KaprekarFiberFactors

/-! A broad lift contributes a product. Each of the two shorter intervals contributes at most one. -/
namespace KaprekarFiberEndpoints
open KaprekarImageCodes KaprekarFiberSizes KaprekarFiberFactors Finset

def lowExtra (b a d : ℕ) (p : Multiset ℕ) :=
  if a<b-a ∧ d≤a ∧ supported p d a then 1 else 0
def highExtra (b a d : ℕ) (p : Multiset ℕ) :=
  if d<b-d ∧ a≤d ∧ supported p (a-1) (d-1) then 1 else 0

theorem many_weight {b a d : ℕ} (pa : 1≤a) (ah : a≤half b) (pd : 1≤d) (dh : d≤half b)
    {p : Multiset ℕ} (rng : ∀ j∈p,lower a d≤j ∧ j<rank b) :
    weight b (.many a d p)=product p (max (a-1) d) (interior b)+lowExtra b a d p+highExtra b a d p := by
  let small : Finset (ℕ × ℕ) := if a<b-a ∧ d≤a then {(a,d)} else ∅
  let big : Finset (ℕ × ℕ) := if d<b-d ∧ a≤d then {(b-a,b-d)} else ∅
  have sm (x : ℕ × ℕ) : x∈small ↔ (a<b-a ∧ d≤a) ∧ x=(a,d) := by
    by_cases h : a<b-a ∧ d≤a <;> simp [small,h]
  have bg (x : ℕ × ℕ) : x∈big ↔ (d<b-d ∧ a≤d) ∧ x=(b-a,b-d) := by
    by_cases h : d<b-d ∧ a≤d <;> simp [big,h]
  have shape : ends b a d = insert (b-a,d) (small∪big) := by
    ext ⟨x,y⟩
    simp only [ends,mem_filter,mem_product,mem_insert,mem_singleton,mem_union,sm,bg,Prod.mk.injEq]
    unfold half at *; omega
  have sep : (b-a,d)∉small∪big := by
    simp only [mem_union,sm,bg,Prod.mk.injEq]; omega
  have dis : Disjoint small big := by
    apply Finset.disjoint_left.mpr
    rintro x left right
    obtain ⟨h,rfl⟩ := (sm x).mp left
    obtain ⟨_,e⟩ := (bg _).mp right
    simp only [Prod.mk.injEq] at e; omega
  have high := fun j hj => (rng j hj).2
  have smCount : (∑ t∈small,liftCount b t.1 t.2 p)=lowExtra b a d p := by
    by_cases h : a<b-a ∧ d≤a
    · simp [small,h,lowExtra,low_lifts pa h.1 high]
    · have none : ¬(a<b-a ∧ d≤a ∧ supported p d a) := fun v => h ⟨v.1,v.2.1⟩
      simp only [small,if_neg h,sum_empty,lowExtra,if_neg none]
  have bgCount : (∑ t∈big,liftCount b t.1 t.2 p)=highExtra b a d p := by
    by_cases h : d<b-d ∧ a≤d
    · simp [big,h,highExtra,high_lifts pa ah pd h.1 high]
    · have none : ¬(d<b-d ∧ a≤d ∧ supported p (a-1) (d-1)) := fun v => h ⟨v.1,v.2.1⟩
      simp only [big,if_neg h,sum_empty,highExtra,if_neg none]
  rw [weight,shape,Finset.sum_insert sep,Finset.sum_union dis,smCount,bgCount,wide_lifts pa ah pd dh rng,Nat.add_assoc]

end KaprekarFiberEndpoints
