import KaprekarFiberSizes

/-! Count the lifts in the broad interval and the two possible shorter intervals. -/
namespace KaprekarFiberFactors
open KaprekarImageCodes KaprekarImageGaps KaprekarFiberSizes
open Finset

def interior (b : ℕ) := half b-1
def product (p : Multiset ℕ) (l u : ℕ) := ∏ j∈Icc l u, (p.count j+1)
def supported (p : Multiset ℕ) (l u : ℕ) := p.toFinset ⊆ Icc l u
instance (p : Multiset ℕ) (l u : ℕ) : Decidable (supported p l u) := inferInstanceAs (Decidable (p.toFinset ⊆ Icc l u))

private def binomFactor (b u v j n : ℕ) :=
  (((Icc v u).filter (fun t => fold b t=j)).card+n-1).choose n

private theorem aliases {b u v j : ℕ} (ub : u<b) (jr : j<rank b) :
    (Icc v u).filter (fun t => fold b t=j) =
      ({j,top b-j} : Finset ℕ).filter (fun t => v≤t ∧ t≤u) := by
  ext t
  simp only [mem_filter,mem_Icc,mem_insert,mem_singleton]
  unfold KaprekarImageCodes.fold rank top at *; omega

private theorem two_card (x y : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (({x,y} : Finset ℕ).filter p).card=(if p x then 1 else 0)+(if y≠x ∧ p y then 1 else 0) := by
  by_cases eq : y=x
  · subst y; by_cases px : p x <;> simp [Finset.filter_singleton,px]
  · by_cases px : p x <;> by_cases py : p y <;> simp [Finset.filter_insert,Finset.filter_singleton,px,py,eq,Ne.symm eq]

private theorem factor {b u v j : ℕ} (ub : u<b) (jr : j<rank b) (n : ℕ) :
    binomFactor b u v j n =
      if n=0 then 1 else
      if (v≤j ∧ j≤u) ∧ (top b-j≠j ∧ v≤top b-j ∧ top b-j≤u) then n+1
      else if (v≤j ∧ j≤u) ∨ (v≤top b-j ∧ top b-j≤u) then 1 else 0 := by
  rw [binomFactor,aliases ub jr,two_card]
  by_cases zero : n=0
  · simp [zero]
  · have z : (0+n-1).choose n=0 := Nat.choose_eq_zero_of_lt (by omega)
    have o : (1+n-1).choose n=1 := by rw [show 1+n-1=n by omega,Nat.choose_self]
    have t : (2+n-1).choose n=n+1 := by rw [show 2+n-1=n+1 by omega,Nat.choose_succ_self_right]
    split_ifs <;> first | exact z | exact o | exact t | omega

theorem wide_lifts {b a d : ℕ} (pa : 1≤a) (ah : a≤half b) (pd : 1≤d) (dh : d≤half b)
    {p : Multiset ℕ} (rng : ∀ j∈p,lower a d≤j ∧ j<rank b) :
    liftCount b (b-a) d p=product p (max (a-1) d) (interior b) := by
  let s := Icc (max (a-1) d) (interior b)
  have sub : s⊆range (rank b) := by
    intro j hj; have h := (mem_Icc.mp hj).2; apply mem_range.mpr; unfold interior half rank at *; omega
  have point (j : ℕ) (jr : j<rank b) :
      binomFactor b (b-a) d j (p.count j)=if j∈s then p.count j+1 else 1 := by
    rw [factor (u:=b-a) (v:=d) (by unfold half at *; omega) jr]
    by_cases hz : p.count j=0
    · simp [hz]
    · have low := (rng j (Multiset.count_pos.mp (by omega))).1
      simp only [hz,if_false,s,mem_Icc]
      unfold lower rank half top interior at *
      unfold half at *
      split_ifs <;> omega
  change (∏ j∈range (rank b),binomFactor b (b-a) d j (p.count j))=_
  calc _ = ∏ j∈range (rank b), (if j∈s then p.count j+1 else 1) :=
         prod_congr rfl (fun j hj => point j (mem_range.mp hj))
       _ = ∏ j∈s, (p.count j+1) := by
         rw [← Finset.prod_subset sub (fun j _ hj => if_neg hj)]
         exact prod_congr rfl (fun j hj => if_pos hj)

private theorem short_result {b u v l h : ℕ} {p : Multiset ℕ} (rng : ∀ j∈p,j<rank b)
    (point : ∀ j∈range (rank b), binomFactor b u v j (p.count j)=
        if p.count j=0 ∨ l≤j ∧ j≤h then 1 else 0) :
    liftCount b u v p=if supported p l h then 1 else 0 := by
  change (∏ j∈range (rank b),binomFactor b u v j (p.count j))=_
  by_cases cover : supported p l h
  · rw [if_pos cover]; apply Finset.prod_eq_one
    intro j hj; rw [point j hj,if_pos]
    by_cases m : j∈p
    · exact Or.inr (mem_Icc.mp (cover (Multiset.mem_toFinset.mpr m)))
    · exact Or.inl (Multiset.count_eq_zero.mpr m)
  · rw [if_neg cover]
    obtain ⟨j,hj,bad⟩ := Set.not_subset.mp (show ¬(p.toFinset : Set ℕ)⊆(Icc l h : Finset ℕ) from cover)
    have mem := Multiset.mem_toFinset.mp hj
    have jr := mem_range.mpr (rng j mem)
    apply Finset.prod_eq_zero jr
    rw [point j jr,if_neg]
    have pos := Multiset.count_pos.mpr mem
    exact not_or.mpr ⟨by omega,fun ok => bad (mem_Icc.mpr ok)⟩

theorem low_lifts {b a d : ℕ} (a1 : 1≤a) (short : a<b-a) {p : Multiset ℕ} (rng : ∀ j∈p,j<rank b) :
    liftCount b a d p=if supported p d a then 1 else 0 := by
  apply short_result rng
  intro j hj
  have jr := mem_range.mp hj
  rw [factor (u:=a) (v:=d) (by omega) jr]
  unfold top rank at *
  split_ifs <;> omega

theorem high_lifts {b a d : ℕ} (pa : 1≤a) (ah : a≤half b) (pd : 1≤d) (short : d<b-d)
    {p : Multiset ℕ} (rng : ∀ j∈p,j<rank b) :
    liftCount b (b-a) (b-d) p=if supported p (a-1) (d-1) then 1 else 0 := by
  apply short_result rng
  intro j hj
  have jr := mem_range.mp hj
  rw [factor (u:=b-a) (v:=b-d) (by unfold half at *; omega) jr]
  unfold top rank half at *
  split_ifs <;> omega

end KaprekarFiberFactors
