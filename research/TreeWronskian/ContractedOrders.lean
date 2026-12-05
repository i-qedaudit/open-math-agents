import DominoPairs

namespace TreeWronskian.ParentTree

open Equiv Finset
open scoped BigOperators Classical

/-- A rank on contracted vertices, constant precisely on matched pairs and weakly
increasing on the original parent edges. Its distinct ranks are the successive positions. -/
noncomputable def contractedOrders {m : ℕ} (T : ParentTree m) (M : Fin (m+1) → Fin (m+1)) :=
  univ.filter fun f : Fin (m+1) → Fin ((m+1)/2) =>
    (∀ v, f (M v)=f v) ∧ (∀ u v, f u=f v → u=v ∨ u=M v) ∧ ∀ j, f (T.parent j)≤f j.succ

def pairRank {n : ℕ} (hn : n%2=0) (σ : Perm (Fin n)) (v : Fin n) := pairIndex hn (σ.symm v)

def slotFor {n : ℕ} (M : Fin n → Fin n) (f : Fin n → Fin (n/2)) (v : Fin n) : Fin n :=
  if v<M v then leftSlot (f v) else rightSlot (f v)

theorem index_slotFor {n : ℕ} (hn : n%2=0) (M : Fin n → Fin n) (f : Fin n → Fin (n/2)) (v : Fin n) :
    pairIndex hn (slotFor M f v)=f v := by unfold slotFor; split <;> simp

theorem mate_slotFor {n : ℕ} (hn : n%2=0) {M : Fin n → Fin n} (hi : Function.Involutive M)
    (he : ∀ v, v≠M v) {f : Fin n → Fin (n/2)} (hf : ∀ v, f (M v)=f v) (v : Fin n) :
    slotFor M f (M v)=slotPartner hn (slotFor M f v) := by
  rcases lt_or_gt_of_ne (he v) with h|h <;> simp [slotFor,hi v,h,h.not_gt,hf v]

theorem rank_mem {m : ℕ} (T : ParentTree m) (hn : (m+1)%2=0) {M : Fin (m+1) → Fin (m+1)}
    (hi : Function.Involutive M) (ha : ∀ v, T.graph.Adj v (M v)) {σ : Perm (Fin (m+1))}
    (hs : σ ∈ T.dominoPerms) : pairRank hn σ ∈ T.contractedOrders M := by
  have hm (v) : σ.symm (M v)=slotPartner hn (σ.symm v) := by
    have h := T.consecutive_mate hn M hi ha hs (σ.symm v)
    simpa using congrArg σ.symm h
  refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
  · intro v
    simp only [pairRank,hm,index_slotPartner]
  · intro u v h
    rcases same_pair hn h with h₁|h₁
    · exact Or.inl (σ.symm.injective h₁)
    · exact Or.inr (σ.symm.injective (h₁.trans (hm v).symm))
  · intro j
    have h := (T.extension_order σ).mp (mem_filter.mp hs).1 j
    change (σ.symm (T.parent j)).val/2 ≤ (σ.symm j.succ).val/2
    exact Nat.div_le_div_right (Fin.le_iff_val_le_val.mp h.le)

theorem slot_rank {m : ℕ} (T : ParentTree m) (hn : (m+1)%2=0) {M : Fin (m+1) → Fin (m+1)}
    (hi : Function.Involutive M) (ha : ∀ v, T.graph.Adj v (M v)) {σ : Perm (Fin (m+1))}
    (hs : σ ∈ T.dominoPerms) (v : Fin (m+1)) : slotFor M (pairRank hn σ) v=σ.symm v := by
  obtain ⟨k,rfl⟩ := σ.surjective v
  obtain ⟨j,h|h⟩ : ∃ j, k=leftSlot j ∨ k=rightSlot j := ⟨_,slot_cases hn k⟩
  · subst k
    have hm := T.consecutive_mate hn M hi ha hs (leftSlot j)
    simp only [partner_left] at hm
    simp [slotFor,hm,T.domino_increasing hs j,pairRank]
  · subst k
    have hm := T.consecutive_mate hn M hi ha hs (rightSlot j)
    simp only [partner_right] at hm
    simp [slotFor,hm,(T.domino_increasing hs j).not_gt,pairRank]

theorem expand_rank {m : ℕ} (T : ParentTree m) (hn : (m+1)%2=0) {M : Fin (m+1) → Fin (m+1)}
    (hi : Function.Involutive M) (ha : ∀ v, T.graph.Adj v (M v)) {f : Fin (m+1) → Fin ((m+1)/2)}
    (hf : f ∈ T.contractedOrders M) : ∃ σ ∈ T.dominoPerms, pairRank hn σ=f := by
  obtain ⟨hconst,hsep,hord⟩ := (mem_filter.mp hf).2
  have hne (v) : v≠M v := (ha v).ne
  have hinj : Function.Injective (slotFor M f) := by
    intro u v h
    have he := congrArg (pairIndex hn) h
    simp only [index_slotFor] at he
    rcases hsep u v he with hv|hv
    · exact hv
    · subst u
      rcases lt_or_gt_of_ne (hne v) with hlt|hlt
      · simp only [slotFor,hi v,hlt,hlt.not_gt,if_false,if_true,hconst] at h
        exact ((left_lt_right _).ne h.symm).elim
      · simp only [slotFor,hi v,hlt,hlt.not_gt,if_false,if_true,hconst] at h
        exact ((left_lt_right _).ne h).elim
  let σ := (Equiv.ofBijective (slotFor M f) (Finite.injective_iff_bijective.mp hinj)).symm
  have hr (v) : σ.symm v=slotFor M f v := rfl
  have hx : σ ∈ T.extensionPerms := by
    rw [T.extension_order σ]
    intro j
    rw [hr,hr]
    rcases (hord j).lt_or_eq with h|h
    · have H {k l : Fin (m+1)} (hh : pairIndex hn k<pairIndex hn l) : k<l := by
        change k.val/2<l.val/2 at hh
        change k.val<l.val
        omega
      apply H
      simpa only [index_slotFor] using h
    · obtain h'|h' := hsep _ _ h
      · exact ((T.before j).ne h').elim
      · have hh : M (T.parent j)=j.succ := by rw [h',hi]
        have hlt := T.before j
        have hgt : ¬j.succ<M j.succ := by rw [←h']; exact hlt.not_gt
        simp only [slotFor,hh,hlt,if_true,hgt,if_false,h]
        exact left_lt_right _
  have hd : T.badPairs σ=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hp : slotFor M f (σ (leftSlot j))=leftSlot j := σ.symm_apply_apply _
    have he : σ (rightSlot j)=M (σ (leftSlot j)) := by
      apply σ.symm.injective
      rw [symm_apply_apply,hr,mate_slotFor hn hi hne hconst,hp,partner_left]
    exact ((T.mem_badPairs σ j).mp hj) (he ▸ ha _)
  exact ⟨σ,mem_filter.mpr ⟨hx,hd⟩,funext (fun v => index_slotFor hn M f v)⟩

theorem domino_card {m : ℕ} (T : ParentTree m) (hn : (m+1)%2=0) (M : Fin (m+1) → Fin (m+1))
    (hi : Function.Involutive M) (ha : ∀ v, T.graph.Adj v (M v)) :
    T.dominoPerms.card=(T.contractedOrders M).card := by
  apply card_bij (fun σ _ => pairRank hn σ)
  · exact fun _ hs => T.rank_mem hn hi ha hs
  · intro σ hs τ ht he
    have hh : σ.symm=τ.symm := by
      ext v
      rw [←T.slot_rank hn hi ha hs,he,T.slot_rank hn hi ha ht]
    exact congrArg Equiv.symm hh
  · intro f hf
    obtain ⟨σ,hs,he⟩ := T.expand_rank hn hi ha hf
    exact ⟨σ,hs,he⟩

end TreeWronskian.ParentTree
