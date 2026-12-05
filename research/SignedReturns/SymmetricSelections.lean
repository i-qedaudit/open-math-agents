import ReflectedSubsets
import BlockSigns
import OneReturn

namespace SignedReturns

open SignedBallot Equiv
open scoped BigOperators Classical

noncomputable def closedSelections (m n : ℕ) : Finset (Selection m n) :=
  Finset.univ.filter fun S => closed S.val

theorem closed_selection_count (m n : ℕ) : (closedSelections m n).card =
    if m%2 ≤ (m+n)%2 then ((m+n)/2).choose (m/2) else 0 := by
  by_cases hp : m%2 ≤ (m+n)%2
  · rw [if_pos hp]
    calc
      _ = ((lower (m+n)).powersetCard (m/2)).card := by
        apply Finset.card_bij (fun S _ => S.val ∩ lower (m+n))
        · intro S hS
          have hs := (Finset.mem_filter.mp hS).2
          exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, (closed_sizes _ hs S.property).1⟩
        · intro S hS T hT he
          apply Subtype.ext
          simpa only [repack _ (Finset.mem_filter.mp hS).2 S.property,
            repack _ (Finset.mem_filter.mp hT).2 T.property] using congrArg (includeMiddle m) he
        · intro A hA
          obtain ⟨ha, hc⟩ := Finset.mem_powersetCard.mp hA
          let S : Selection m n := ⟨includeMiddle m A, pack_card A ha hc hp⟩
          exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pack_closed m A⟩, pack_lower m A ha⟩
      _ = _ := by rw [Finset.card_powersetCard, lower_card]
  · rw [if_neg hp, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    exact hp (closed_sizes _ (Finset.mem_filter.mp hS).2 S.property).2.2

private theorem forward_closed {N : ℕ} (A : Finset (Fin N)) :
    closed A ↔ ∀ i ∈ A, i.rev ∈ A := by
  constructor
  · exact fun h i => (h i).mpr
  · intro h i
    exact ⟨fun hi => Fin.rev_rev i ▸ h i.rev hi, h i⟩

theorem restricted_symmetry {N k : ℕ} (x : Fin N → ℝ) (hx : StrictMono x) (hs : symmetric x)
    (A : Finset (Fin N)) (f : Fin k ↪o Fin N) (hf : Set.range f = (A : Set (Fin N))) :
    symmetric (x ∘ f) ↔ closed A := by
  rw [mirror_iff_closed _ (hx.comp f.strictMono), forward_closed]
  have mem (i : Fin N) : i ∈ A ↔ ∃ j, f j = i := by
    change i ∈ (A : Set (Fin N)) ↔ _
    rw [← hf]
    rfl
  constructor
  · intro h i hi
    obtain ⟨j, rfl⟩ := (mem i).mp hi
    obtain ⟨k, hk⟩ := h j
    exact (mem _).mpr ⟨k, hx.injective (hk.trans (hs _).symm)⟩
  · intro hc i
    obtain ⟨j, hj⟩ := (mem _).mp (hc (f i) ((mem _).mpr ⟨i,rfl⟩))
    exact ⟨j, (congrArg x hj).trans (hs (f i))⟩

theorem left_range {m n : ℕ} (S : Selection m n) :
    Set.range (leftOrder S) = (S.val : Set (Fin (m+n))) := Finset.range_orderEmbOfFin _ _

theorem right_range {m n : ℕ} (S : Selection m n) :
    Set.range (rightOrder S) = (S.valᶜ : Finset _) := Finset.range_orderEmbOfFin _ _

theorem whole_symmetric {m n : ℕ} (x : Fin (m+n) → ℝ) (hx : StrictMono x) (S : Selection m n)
    (hl : symmetric (x ∘ leftOrder S)) (hr : symmetric (x ∘ rightOrder S)) : symmetric x := by
  apply (mirror_iff_closed x hx).mpr
  intro i
  by_cases hi : i ∈ S.val
  · have hm : i ∈ Set.range (leftOrder S) := left_range S ▸ hi
    obtain ⟨j, rfl⟩ := hm
    exact ⟨leftOrder S j.rev, hl j⟩
  · have hm : i ∈ Set.range (rightOrder S) := right_range S ▸ Finset.mem_compl.mpr hi
    obtain ⟨j, rfl⟩ := hm
    exact ⟨rightOrder S j.rev, hr j⟩

end SignedReturns
