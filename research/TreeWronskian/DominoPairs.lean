import DominoCancellation

namespace TreeWronskian.ParentTree

open Equiv Finset
open scoped BigOperators Classical

def pairIndex {n : ℕ} (hn : n%2=0) (k : Fin n) : Fin (n/2) := ⟨k.val/2,by have := k.isLt; omega⟩

@[simp] theorem pairIndex_left {n : ℕ} (hn : n%2=0) (j : Fin (n/2)) : pairIndex hn (leftSlot j)=j := by
  apply Fin.ext
  change (2*j.val)/2=j.val
  omega

@[simp] theorem pairIndex_right {n : ℕ} (hn : n%2=0) (j : Fin (n/2)) : pairIndex hn (rightSlot j)=j := by
  apply Fin.ext
  change (2*j.val+1)/2=j.val
  omega

theorem slot_cases {n : ℕ} (hn : n%2=0) (k : Fin n) :
    k=leftSlot (pairIndex hn k) ∨ k=rightSlot (pairIndex hn k) := by
  by_cases h : k.val%2=0
  · left; apply Fin.ext; change k.val=2*(k.val/2); omega
  · right; apply Fin.ext; change k.val=2*(k.val/2)+1; omega

theorem exists_slot {n : ℕ} (hn : n%2=0) (k : Fin n) : ∃ j, k=leftSlot j ∨ k=rightSlot j :=
  ⟨_,slot_cases hn k⟩

def slotPartner {n : ℕ} (hn : n%2=0) (k : Fin n) :=
  if k.val%2=0 then rightSlot (pairIndex hn k) else leftSlot (pairIndex hn k)

@[simp] theorem partner_left {n : ℕ} (hn : n%2=0) (j : Fin (n/2)) : slotPartner hn (leftSlot j)=rightSlot j := by
  rw [slotPartner,if_pos (show (leftSlot j).val%2=0 by change (2*j.val)%2=0; omega),pairIndex_left]

@[simp] theorem partner_right {n : ℕ} (hn : n%2=0) (j : Fin (n/2)) : slotPartner hn (rightSlot j)=leftSlot j := by
  rw [slotPartner,if_neg (show ¬(rightSlot j).val%2=0 by change ¬(2*j.val+1)%2=0; omega),pairIndex_right]

theorem slotPartner_involutive {n : ℕ} (hn : n%2=0) : Function.Involutive (slotPartner hn) := by
  intro k
  obtain ⟨j,h|h⟩ := exists_slot hn k <;> subst k <;> simp

theorem index_slotPartner {n : ℕ} (hn : n%2=0) (k : Fin n) : pairIndex hn (slotPartner hn k)=pairIndex hn k := by
  unfold slotPartner
  split <;> simp

theorem same_pair {n : ℕ} (hn : n%2=0) {k l : Fin n} (h : pairIndex hn k=pairIndex hn l) :
    k=l ∨ k=slotPartner hn l := by
  obtain ⟨i,hi|hi⟩ := exists_slot hn k <;> obtain ⟨j,hj|hj⟩ := exists_slot hn l
  all_goals subst k; subst l; simp only [pairIndex_left,pairIndex_right] at h; subst j; simp

theorem domino_adj {m : ℕ} (T : ParentTree m) {σ : Perm (Fin (m+1))} (hσ : σ ∈ T.dominoPerms)
    (j : Fin ((m+1)/2)) : T.graph.Adj (σ (leftSlot j)) (σ (rightSlot j)) := by
  by_contra h
  have h' := (T.mem_badPairs σ j).mpr h
  rw [(mem_filter.mp hσ).2] at h'
  exact notMem_empty _ h'

theorem consecutive_mate {m : ℕ} (T : ParentTree m) (hn : (m+1)%2=0) (M : Fin (m+1) → Fin (m+1))
    (hi : Function.Involutive M) (ha : ∀ v, T.graph.Adj v (M v))
    {σ : Perm (Fin (m+1))} (hσ : σ ∈ T.dominoPerms) (k : Fin (m+1)) :
    M (σ k)=σ (slotPartner hn k) := by
  let A (v) := σ (slotPartner hn (σ.symm v))
  have hI : Function.Involutive A := by intro v; simp [A,slotPartner_involutive hn _]
  have hE : ∀ v, T.graph.Adj v (A v) := by
    intro v
    obtain ⟨k,rfl⟩ := σ.surjective v
    change T.graph.Adj (σ k) (σ (slotPartner hn (σ.symm (σ k))))
    rw [symm_apply_apply]
    obtain ⟨j,h|h⟩ := exists_slot hn k <;> subst k
    · rw [partner_left]; exact T.domino_adj hσ _
    · rw [partner_right]; exact (T.domino_adj hσ _).symm
  have he := T.matching_unique hi hI ha hE
  rw [he]
  simp [A]

theorem domino_increasing {m : ℕ} (T : ParentTree m) {σ : Perm (Fin (m+1))}
    (hσ : σ ∈ T.dominoPerms) (j : Fin ((m+1)/2)) : σ (leftSlot j)<σ (rightSlot j) := by
  obtain ⟨i,⟨hl,hr⟩|⟨hr,hl⟩⟩ := T.domino_adj hσ j
  · rw [hl,hr]; exact T.before i
  · have h := (T.extension_order σ).mp (mem_filter.mp hσ).1 i
    rw [←hl,←hr,symm_apply_apply,symm_apply_apply] at h
    exact ((left_lt_right j).asymm h).elim

end TreeWronskian.ParentTree
