import SemilinearReturnWidths
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin

/-! Threshold and equality sets for the cardinalities of finite unary fibers. -/
namespace SemilinearFiberThresholds
open Set Function
variable {H : Type*} [AddCommMonoid H] [AddMonoid.FG H]

private abbrev Sample (H : Type*) (q : ℕ) := ℕ × (Fin q → H)
private def readAt {q : ℕ} (j : Fin q) : Sample H q →+ H where
  toFun t := t.2 j
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem equalizer {A B : Type*} [AddCommMonoid A] [AddMonoid.FG A] [AddCommMonoid B]
    (f g : A →+ B) : IsSemilinearSet {x | f x=g x} := by
  simpa only [zero_add] using isSemilinearSet_setOfPred_eq (0:B) 0 f g

private theorem witness_count {A : Type*} {s : Set A} (finite : s.Finite) (q : ℕ) :
    q≤s.ncard ↔ ∃ f : Fin q → A, Injective f ∧ ∀ j, f j∈s := by
  classical
  let _ := finite.fintype
  have card : s.ncard=Fintype.card s := Nat.card_eq_fintype_card
  constructor
  · intro h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (α:=Fin q) (β:=s) (by simpa only [Fintype.card_fin,← card] using h)
    exact ⟨fun j => (f j).1,Subtype.val_injective.comp f.injective,fun j => (f j).2⟩
  · rintro ⟨f,inj,p⟩
    let g : Fin q ↪ s := ⟨fun j => ⟨f j,p j⟩,fun _ _ he => inj (congrArg Subtype.val he)⟩
    simpa only [Fintype.card_fin,← card] using Fintype.card_le_of_embedding g

theorem at_least {s : Set H} (hs : IsSemilinearSet s) (weight : H →+ ℕ)
    (finite : ∀ n, {h ∈ s | weight h=n}.Finite) (q : ℕ) :
    IsSemilinearSet {n | q≤{h ∈ s | weight h=n}.ncard} := by
  let head := AddMonoidHom.fst ℕ (Fin q → H)
  let each : Set (Sample H q) := ⋂ j : Fin q, (readAt j ⁻¹' s) ∩ {t | weight (readAt j t)=head t}
  let distinct : Set (Sample H q) := ⋂ u : {p : Fin q × Fin q // p.1≠p.2},
    {t | readAt u.1.1 t ≠ readAt u.1.2 t}
  have heach : IsSemilinearSet each := .iInter (fun j =>
    (hs.preimage (readAt j)).inter (equalizer (weight.comp (readAt j)) head))
  have hdist : IsSemilinearSet distinct := .iInter (fun u =>
    (equalizer (readAt (H:=H) u.1.1) (readAt u.1.2)).compl)
  have eq : {n | q≤{h ∈ s | weight h=n}.ncard} = head '' (each ∩ distinct) := by
    ext n
    change (q≤{h ∈ s | weight h=n}.ncard) ↔ _
    rw [witness_count (finite n)]
    constructor
    · rintro ⟨f,inj,hf⟩
      refine ⟨(n,f),⟨Set.mem_iInter.mpr (fun j => hf j),Set.mem_iInter.mpr ?_⟩,rfl⟩
      intro u he
      exact u.2 (inj he)
    · rintro ⟨⟨w,f⟩,⟨h,d⟩,rfl⟩
      refine ⟨f,?_,fun j => Set.mem_iInter.mp h j⟩
      intro a b he
      by_contra ne
      exact (Set.mem_iInter.mp d ⟨(a,b),ne⟩) he
  exact eq ▸ (heach.inter hdist).image head

theorem exactly {s : Set H} (hs : IsSemilinearSet s) (weight : H →+ ℕ)
    (finite : ∀ n, {h ∈ s | weight h=n}.Finite) (q : ℕ) :
    IsSemilinearSet {n | {h ∈ s | weight h=n}.ncard=q} := by
  have eq : {n | {h ∈ s | weight h=n}.ncard=q} =
      {n | q≤{h ∈ s | weight h=n}.ncard} \ {n | q+1≤{h ∈ s | weight h=n}.ncard} := by
    ext n; simp only [mem_sdiff,mem_ofPred_eq]; omega
  exact eq ▸ (at_least hs weight finite q).sdiff (at_least hs weight finite (q+1))

end SemilinearFiberThresholds
