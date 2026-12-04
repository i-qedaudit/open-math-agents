import Mathlib

/-! Count bounded multisets of consecutive integer labels by splitting at the least label. -/
namespace KaprekarSlotCounts

def choices (lo q m : ℕ) : Finset (Multiset ℕ) :=
  match q,m with
  | 0,_ => {0}
  | _+1,0 => {0}
  | q+1,m+1 => choices (lo+1) q (m+1) ∪
      (choices lo (q+1) m).image (fun ps => lo ::ₘ ps)
termination_by q+m

theorem mem_choices (lo q m : ℕ) (ps : Multiset ℕ) :
    ps∈choices lo q m ↔ (∀ j∈ps, lo≤j ∧ j<lo+q) ∧ ps.card≤ m := by
  induction q generalizing lo m ps with
  | zero =>
    rw [choices]
    simp only [Finset.mem_singleton, Nat.add_zero]
    constructor
    · rintro rfl; simp
    · rintro ⟨hr,_⟩
      by_contra hn
      obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero hn
      have := hr j hj
      omega
  | succ q iq =>
    induction m generalizing ps with
    | zero =>
      rw [choices]
      simp only [Finset.mem_singleton, Nat.le_zero, Multiset.card_eq_zero]
      constructor
      · rintro rfl; simp
      · exact And.right
    | succ m im =>
      rw [choices, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (one|⟨p,valid,rfl⟩)
        · obtain ⟨bound,cap⟩ := (iq _ _ _).mp one
          exact ⟨fun j hj => by have := bound j hj; omega,cap⟩
        · obtain ⟨bound,cap⟩ := (im _).mp valid
          constructor
          · intro j hj
            rcases Multiset.mem_cons.mp hj with rfl|hj
            · omega
            · exact bound j hj
          · simp only [Multiset.card_cons]; omega
      · rintro ⟨bound,cap⟩
        by_cases hp : lo∈ps
        · obtain ⟨p,rfl⟩ := Multiset.exists_cons_of_mem hp
          right
          refine ⟨p,(im _).mpr ⟨fun j hj => bound j (Multiset.mem_cons_of_mem hj),?_⟩,rfl⟩
          simp only [Multiset.card_cons] at cap; omega
        · left
          refine (iq _ _ _).mpr ⟨?_,cap⟩
          intro j hj
          have neq : j≠lo := fun e => hp (e ▸ hj)
          have h := bound j hj
          omega

theorem card_choices (lo q m : ℕ) : (choices lo q m).card=(m+q).choose q := by
  induction q generalizing lo m with
  | zero => rw [choices]; simp
  | succ q iq =>
    induction m with
    | zero => rw [choices]; simp
    | succ m im =>
      rw [choices,Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (fun _ _ eq => (Multiset.cons_inj_right lo).mp eq),iq,im]
        have e : m+1+q=m+(q+1) := by omega
        have f : m+1+(q+1)=(m+(q+1))+1 := by omega
        rw [e,f,Nat.choose_succ_succ]
      · apply Finset.disjoint_left.mpr
        intro p hp himage
        obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp himage
        have h := ((mem_choices _ _ _ _).mp hp).1 lo (Multiset.mem_cons_self ..)
        omega

end KaprekarSlotCounts
