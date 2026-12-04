import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Pairwise

/-! Weights of weakly ordered words on a finite alphabet form a semilinear set. -/
namespace OrderedWeightSums
open Set AddSubmonoid
variable {E M : Type*} [AddCommMonoid M]

def letters (f : E → M) (w : List E) : Set M := {x | ∃ e ∈ w, f e = x}

omit [AddCommMonoid M] in
theorem letters_finite (f : E → M) (w : List E) : (letters f w).Finite :=
  (List.finite_toSet w).image f

private theorem accumulate (f : E → M) {w v : List E} (hw : ∀ e ∈ w, e ∈ v) :
    (w.map f).sum ∈ closure (letters f v) := by
  induction w with
  | nil => exact zero_mem _
  | cons e w ih =>
    exact add_mem (subset_closure ⟨e,hw e (by simp),rfl⟩)
      (ih (fun a h => hw a (by simp [h])))

private theorem expand {r : E → E → Prop} (refl : ∀ e, r e e) (f : E → M) {v : List E}
    (ord : v.Pairwise r) {x : M} (hx : x ∈ closure (letters f v)) :
    ∃ w : List E, w.Pairwise r ∧ (∀ e ∈ w, e ∈ v) ∧ (w.map f).sum = x := by
  induction v generalizing x with
  | nil =>
    have emp : letters f [] = ∅ := by ext; simp [letters]
    have eq : x=0 := by simpa [emp] using hx
    exact ⟨[], by simp, by simp, by simp [eq]⟩
  | cons a v ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    have eq : letters f (a :: v) = {f a} ∪ letters f v := by
      ext x
      simp [letters, eq_comm]
    rw [eq,closure_union,AddSubmonoid.mem_sup] at hx
    obtain ⟨p,hp,q,hq,rfl⟩ := hx
    obtain ⟨k,rfl⟩ := mem_closure_singleton.mp hp
    obtain ⟨w, wo, inside, total⟩ := ih tail hq
    refine ⟨List.replicate k a ++ w, List.pairwise_append.mpr ⟨?_,wo,?_⟩, ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (.inr (refl a))
    · intro t ht e he
      obtain rfl := (List.mem_replicate.mp ht).2
      exact first e (inside e he)
    · intro e he
      rcases List.mem_append.mp he with h|h
      · exact List.mem_cons.mpr (.inl (List.mem_replicate.mp h).2)
      · exact List.mem_cons_of_mem a (inside e h)
    · simp [total]

/-- No antisymmetry or transitivity hypothesis is needed. A sublist of representatives
retains every comparison needed to rebuild the repeated letters in order. -/
theorem semilinear [Fintype E] (f : E → M) (p : E → Prop) (r : E → E → Prop)
    (refl : ∀ e, r e e) :
    IsSemilinearSet {x | ∃ w : List E, w.Pairwise r ∧ (∀ e ∈ w, p e) ∧ (w.map f).sum=x} := by
  classical
  let patterns : Set (List E) := {v | v.Nodup ∧ v.Pairwise r ∧ ∀ e ∈ v, p e}
  have finite : patterns.Finite := (List.finite_length_le E (Fintype.card E)).subset
    (fun v hv => hv.1.length_le_card)
  have eq : {x | ∃ w : List E, w.Pairwise r ∧ (∀ e ∈ w, p e) ∧ (w.map f).sum=x} =
      ⋃ v ∈ patterns, (closure (letters f v) : Set M) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, SetLike.mem_coe]
    constructor
    · rintro ⟨w,order,hp,rfl⟩
      refine ⟨w.dedup,⟨List.nodup_dedup _, order.sublist (List.dedup_sublist w),?_⟩,?_⟩
      · exact fun e h => hp e (List.mem_dedup.mp h)
      · exact accumulate f (fun e he => List.mem_dedup.mpr he)
    · rintro ⟨v,hv,hx⟩
      obtain ⟨w,wo,sub,eq⟩ := expand refl f hv.2.1 hx
      exact ⟨w,wo,fun e he => hv.2.2 e (sub e he),eq⟩
  rw [eq]
  exact .biUnion finite (fun v _ => .closure_of_finite (letters_finite f v))

end OrderedWeightSums
