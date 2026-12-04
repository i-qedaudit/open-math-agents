import KaprekarMomentBags
import KaprekarMomentTerms
import KaprekarFiberEndpoints

/-! A monomial's two endpoint flags restrict the possible middle labels to one interval. -/
namespace KaprekarMomentWindows
open Finset KaprekarImageCodes KaprekarFiberFactors KaprekarFiberEndpoints
open KaprekarMomentBags KaprekarMomentBasis KaprekarMomentTerms KaprekarSlotCounts

def start (a d : ℕ) (c : Term) :=
  max (max (lower a d) (if c.low then d else 0)) (if c.high then a-1 else 0)

def stop (b a d : ℕ) (c : Term) :=
  min (min (rank b) (if c.low then a+1 else rank b)) (if c.high then d else rank b)

def width (b a d : ℕ) (c : Term) := stop b a d c-start a d c

def active (b a d : ℕ) := Icc (max (a-1) d) (interior b)
def exponent (b a d : ℕ) (c : Term) (j : ℕ) := if j∈active b a d then c.power else 0
def exponents (b a d : ℕ) (c : Term) := powers (exponent b a d c) (start a d c) (width b a d c)

def enabled (b a d : ℕ) (c : Term) : Prop :=
  (c.low=true → a<b-a ∧ d≤a) ∧ (c.high=true → d<b-d ∧ a≤d)
instance (b a d : ℕ) (c : Term) : Decidable (enabled b a d c) :=
  inferInstanceAs (Decidable ((_ → _ ∧ _) ∧ (_ → _ ∧ _)))

def selected (a d : ℕ) (c : Term) (p : Multiset ℕ) : Prop :=
  (c.low=true → supported p d a) ∧ (c.high=true → supported p (a-1) (d-1))
instance (a d : ℕ) (c : Term) (p : Multiset ℕ) : Decidable (selected a d c p) :=
  inferInstanceAs (Decidable ((_ → supported _ _ _) ∧ (_ → supported _ _ _)))

private theorem bounds (b a d j : ℕ) (c : Term) :
    start a d c≤j ∧ j<start a d c+width b a d c ↔
      (lower a d≤j ∧ j<rank b) ∧ (c.low=true → d≤j ∧ j≤a) ∧
         (c.high=true → a-1≤j ∧ j<d) := by
  rcases c with ⟨t,u,v⟩
  cases u <;> cases v <;> simp [start,width,stop] <;> omega

private theorem selected_choices {b a d : ℕ} (pd : 1≤d) (lr : lower a d≤rank b)
    (c : Term) (n : ℕ) :
    (choices (lower a d) (rank b-lower a d) n).filter (selected a d c) =
      choices (start a d c) (width b a d c) n := by
  ext p
  simp only [mem_filter,mem_choices,show lower a d+(rank b-lower a d)=rank b by omega]
  constructor
  · rintro ⟨⟨rng,cap⟩,sel⟩
    refine ⟨fun j hj => (bounds b a d j c).mpr ⟨rng j hj,?_,?_⟩,cap⟩
    · exact fun h => mem_Icc.mp (sel.1 h (Multiset.mem_toFinset.mpr hj))
    · intro h
      have br := mem_Icc.mp (sel.2 h (Multiset.mem_toFinset.mpr hj))
      omega
  · rintro ⟨rng,cap⟩
    have ok := fun j hj => (bounds b a d j c).mp (rng j hj)
    refine ⟨⟨fun j hj => (ok j hj).1,cap⟩,fun h j hj => mem_Icc.mpr ((ok j (Multiset.mem_toFinset.mp hj)).2.1 h),?_⟩
    intro h j hj
    have br := (ok j (Multiset.mem_toFinset.mp hj)).2.2 h
    exact mem_Icc.mpr ⟨br.1,by omega⟩

private theorem keep_product {b a d n : ℕ} (c : Term) {p : Multiset ℕ}
    (hp : p∈choices (start a d c) (width b a d c) n) :
    product p (max (a-1) d) (interior b)^c.power =
      mass (exponent b a d c) (start a d c) (width b a d c) p := by
  let x := start a d c
  let q := width b a d c
  let s := Ico x (x+q)
  let g (j : ℕ) := (p.count j+1)^c.power
  have convertMass : mass (exponent b a d c) x q p = ∏ j∈s, if j∈active b a d then g j else 1 := by
    rw [Finset.prod_Ico_eq_prod_range]
    simp only [Nat.add_sub_cancel_left,mass]
    apply prod_congr rfl
    intro j _
    by_cases mem : x+j∈active b a d <;> simp [exponent,mem,g]
  rw [convertMass,Finset.prod_ite_mem]
  change (∏ j∈active b a d, (p.count j+1))^c.power=_
  rw [← Finset.prod_pow]
  symm
  apply Finset.prod_subset Finset.inter_subset_right
  intro j hj hmiss
  have out : j∉p := by
    intro m
    exact hmiss (mem_inter.mpr ⟨mem_Ico.mpr (((mem_choices ..).mp hp).1 j m),hj⟩)
  simp [g,Multiset.count_eq_zero.mpr out]

def termValue (b a d n : ℕ) (c : Term) :=
  if enabled b a d c then binomialSum (exponents b a d c) 0 0 n else 0

theorem sum_monomial {b a d : ℕ} (pd : 1≤d) (lr : lower a d≤rank b) (c : Term) (n : ℕ) :
    (∑ p∈choices (lower a d) (rank b-lower a d) n,
      monomial (product p (max (a-1) d) (interior b)) (lowExtra b a d p) (highExtra b a d p) c) =
    termValue b a d n c := by
  let f (p : Multiset ℕ) := product p (max (a-1) d) (interior b)^c.power
  have point (p : Multiset ℕ) :
      monomial (product p (max (a-1) d) (interior b)) (lowExtra b a d p) (highExtra b a d p) c =
        if enabled b a d c then (if selected a d c p then f p else 0) else 0 := by
    rcases c with ⟨t,u,v⟩
    cases u <;> cases v <;> simp [monomial,lowExtra,highExtra,enabled,selected,f] <;> split_ifs <;> simp_all
  simp_rw [point]
  by_cases ok : enabled b a d c
  · simp only [ok,if_true,termValue]
    rw [← sum_filter,selected_choices pd lr,exponents,← occupancy_sum]
    exact sum_congr rfl (fun p hp => keep_product c hp)
  · simp [termValue,ok]

end KaprekarMomentWindows
