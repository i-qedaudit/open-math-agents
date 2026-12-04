import KaprekarFixedBalance

/-! The support of a compressed word is ordered by strict interval inclusion. -/
namespace NestedKaprekarGeometry
open NestedKaprekarBands KaprekarFixedBalance

def contains (o i : Edge) : Prop := o.1 ≤ i.1 ∧ i.2 ≤ o.2
instance (o i : Edge) : Decidable (contains o i) := inferInstanceAs (Decidable (o.1 ≤ i.1 ∧ i.2 ≤ o.2))
def comparable (e f : Edge) : Prop := contains e f ∨ contains f e
instance (e f : Edge) : Decidable (comparable e f) := inferInstanceAs (Decidable (contains e f ∨ contains f e))

theorem refl (e : Edge) : contains e e := ⟨le_rfl,le_rfl⟩
theorem trans {x y z : Edge} (h : contains x y) (k : contains y z) : contains x z :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩
theorem antisymm {x y : Edge} (h : contains x y) (k : contains y x) : x=y :=
  Prod.ext (le_antisymm h.1 k.1) (le_antisymm k.2 h.2)

private theorem narrower {x y : Edge} (h : contains x y) (ne : x ≠ y) : gap y < gap x := by
  obtain ⟨a,b⟩ := h
  by_contra! no
  unfold gap at no
  exact ne (Prod.ext (by omega) (by omega))

def strict (x y : Edge) := contains x y ∧ gap y < gap x
instance (x y : Edge) : Decidable (strict x y) := inferInstanceAs (Decidable (contains x y ∧ gap y < gap x))

theorem ordered {c : Option ℤ} {es : List Edge} (h : chain c es) : es.Pairwise strict := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have tail := ih h.2.2.2
    refine List.pairwise_cons.mpr ⟨?_,tail⟩
    cases es with
    | nil => simp
    | cons q qs =>
      have first : contains e q := h.2.1
      have less := narrower first (show e ≠ q from h.2.2.1)
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ⟨first,less⟩
      · have k := (List.pairwise_cons.mp tail).1 j hj
        exact ⟨trans first k.1,k.2.trans less⟩

theorem nodup {es : List Edge} (order : es.Pairwise strict) : es.Nodup :=
  order.imp fun {x y} h eq => by subst y; exact lt_irrefl _ h.2

theorem from_support {es fs : List Edge} (a : es.Pairwise strict) (b : fs.Pairwise strict)
    (same : es.toFinset=fs.toFinset) : es=fs := by
  have perm := List.perm_of_nodup_nodup_toFinset_eq (nodup a) (nodup b) same
  exact perm.eq_of_pairwise (fun _ _ _ _ h k => antisymm h k) (a.imp fun h => h.1) (b.imp fun h => h.1)

theorem pairs_comparable {es : List Edge} (h : es.Pairwise strict) {e f : Edge}
    (he : e ∈ es) (hf : f ∈ es) : comparable e f := by
  induction es with
  | nil => simp at he
  | cons q qs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp h
    by_cases eq : e=q
    · subst e
      rcases List.mem_cons.mp hf with eq|inner
      · subst f; exact Or.inl (refl q)
      · exact Or.inl (first f inner).1
    · have inner := (List.mem_cons.mp he).resolve_left eq
      rcases List.mem_cons.mp hf with eqf|other
      · subst f; exact Or.inr (first e inner).1
      · exact ih tail inner other

theorem extremes {es : List Edge} {c : Option ℤ} {o i : Edge}
    (ch : chain c es) (first : es.head?=some o) (last : es.getLast?=some i) :
    (∀ e ∈ es, contains o e ∧ contains e i ∧ e.1 < e.2) ∧
    (∀ d, c=some d → i.1 ≤ d ∧ d ≤ i.2) := by
  induction es generalizing o with
  | nil => simp at first
  | cons e es ih =>
    have eq : e=o := by simpa using first
    subst o
    cases es with
    | nil =>
      have bot : e=i := by simpa using last
      subst i
      refine ⟨?_,ch.2.1⟩
      intro f hf
      have fe : f=e := by simpa using hf
      subst f
      exact ⟨refl _,refl _,ch.1⟩
    | cons f fs =>
      obtain ⟨rest,mid⟩ := ih ch.2.2.2 (o:=f) rfl (by simpa using last)
      have sub : contains e f := ch.2.1
      refine ⟨?_,mid⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨refl _,trans sub (rest f (by simp)).2.1,ch.1⟩
      · have v := rest q hq
        exact ⟨trans sub v.1,v.2⟩

end NestedKaprekarGeometry
