import KaprekarFixedObstruction

/-! Bounds using only specified compulsory bands and a set of permitted bands. -/
namespace KaprekarFixedSupport
open NinePairs NestedKaprekarBands KaprekarFixedBalance KaprekarFixedObstruction

private theorem sum_subset {α : Type*} [DecidableEq α] (f : α → ℤ) (l : List α)
    (s : Finset α) (present : ∀ e∈s, e∈l) (nonneg : ∀ e∈l, 0≤f e) :
    s.sum f ≤ (l.map f).sum := by
  induction l generalizing s with
  | nil =>
    have empty : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e he => by simpa using present e he)
    simp [empty]
  | cons a l ih =>
    have inner : ∀ e∈l, 0≤f e := fun e he => nonneg e (List.mem_cons_of_mem _ he)
    have ha := nonneg a (List.mem_cons_self ..)
    by_cases mem : a∈s
    · have pr : ∀ e∈s.erase a, e∈l := by
        intro e he
        obtain ⟨ne,sm⟩ := Finset.mem_erase.mp he
        exact (List.mem_cons.mp (present e sm)).resolve_left ne
      have h := ih (s.erase a) pr inner
      rw [← Finset.sum_erase_add _ _ mem]
      change (s.erase a).sum f + f a ≤ f a + (l.map f).sum
      omega
    · have pr : ∀ e∈s, e∈l := by
        intro e he
        rcases List.mem_cons.mp (present e he) with rfl|h
        · exact (mem he).elim
        · exact h
      have h := ih s pr inner
      simp only [List.map_cons,List.sum_cons]
      omega

theorem necessary {B m : ℤ} {z : ℕ} {rs : List Band} (pos : copiesPositive rs)
    (f : ℤ → ℤ) (bal : totalLoss B f rs+(z:ℤ)*(f m-f B)=correction B f (edges rs))
    (required : Finset Edge) (present : ∀ e∈required, e∈edges rs)
    (ok : ∀ e∈edges rs, 0≤loss B f e) (mid : 0 ≤ middleLoss B f (NestedKaprekarBands.midpoint m z)) :
    required.sum (loss B f) + middleLoss B f (NestedKaprekarBands.midpoint m z) ≤ correction B f (edges rs) := by
  have bound := sum_subset (loss B f) (edges rs) required present ok
  have balance := admissible pos f bal
  have all : (edges rs).all (fun e => decide (0≤loss B f e))=true := List.all_eq_true.mpr
    (fun e he => decide_eq_true (ok e he))
  by_contra! bad
  have violates : correction B f (edges rs) <
      ((edges rs).map (loss B f)).sum+middleLoss B f (NestedKaprekarBands.midpoint m z) := by omega
  simp [separates,all,mid,violates] at balance

/-- At equality, every additional permitted edge of strictly positive weight
    is absent. This can remove many incompatible shapes in one inference. -/
theorem absent {B m : ℤ} {z : ℕ} {rs : List Band} (pos : copiesPositive rs) (f : ℤ → ℤ)
    (bal : totalLoss B f rs+(z:ℤ)*(f m-f B)=correction B f (edges rs))
    (required : Finset Edge) (present : ∀ e∈required, e∈edges rs)
    (ok : ∀ e∈edges rs, 0≤loss B f e) (mid : 0 ≤ middleLoss B f (NestedKaprekarBands.midpoint m z))
    (tight : required.sum (loss B f)+middleLoss B f (NestedKaprekarBands.midpoint m z)=correction B f (edges rs))
    {e : Edge} (extra : e∉required) (strict : 0<loss B f e) : e∉edges rs := by
  intro he
  have more : ∀ j∈insert e required, j∈edges rs := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|inside
    · exact he
    · exact present j inside
  have bound := necessary pos f bal (insert e required) more ok mid
  rw [Finset.sum_insert extra] at bound
  change loss B f e + required.sum (loss B f) + _ ≤ _ at bound
  omega

end KaprekarFixedSupport
