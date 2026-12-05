import ExtensionOrder

namespace TreeWronskian.ParentTree

open Equiv Finset
open scoped BigOperators Classical

def leftSlot {n : ℕ} (j : Fin (n/2)) : Fin n := ⟨2*j.val,by have := j.isLt; omega⟩
def rightSlot {n : ℕ} (j : Fin (n/2)) : Fin n := ⟨2*j.val+1,by have := j.isLt; omega⟩

theorem left_lt_right {n : ℕ} (j : Fin (n/2)) : leftSlot j < rightSlot j := by
  change 2*j.val < 2*j.val+1
  omega

theorem slots_disjoint {n : ℕ} {i j : Fin (n/2)} (h : i≠j) :
    leftSlot i ≠ leftSlot j ∧ leftSlot i ≠ rightSlot j ∧ rightSlot i ≠ leftSlot j ∧ rightSlot i ≠ rightSlot j := by
  have hn : i.val≠j.val := fun he => h (Fin.ext he)
  simp only [leftSlot,rightSlot,ne_eq,Fin.mk.injEq]
  omega

def move {n : ℕ} (σ : Perm (Fin n)) (j : Fin (n/2)) := σ * Equiv.swap (leftSlot j) (rightSlot j)

noncomputable def badPairs {m : ℕ} (T : ParentTree m) (σ : Perm (Fin (m+1))) :=
  univ.filter fun j => ¬T.graph.Adj (σ (leftSlot j)) (σ (rightSlot j))

noncomputable def dominoPerms {m : ℕ} (T : ParentTree m) :=
  T.extensionPerms.filter fun σ => T.badPairs σ=∅

theorem mem_badPairs {m : ℕ} (T : ParentTree m) (σ : Perm (Fin (m+1))) (j : Fin ((m+1)/2)) :
    j ∈ T.badPairs σ ↔ ¬T.graph.Adj (σ (leftSlot j)) (σ (rightSlot j)) := by
  simp [badPairs]

theorem badPairs_move {m : ℕ} (T : ParentTree m) (σ : Perm (Fin (m+1))) (j : Fin ((m+1)/2)) :
    T.badPairs (move σ j)=T.badPairs σ := by
  ext i
  rw [mem_badPairs,mem_badPairs]
  simp only [move,Perm.mul_apply]
  by_cases h : i=j
  · subst i
    simp only [swap_apply_left,swap_apply_right]
    exact not_congr (T.graph.adj_comm _ _)
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := slots_disjoint h
    rw [swap_apply_of_ne_of_ne h₁ h₂,swap_apply_of_ne_of_ne h₃ h₄]

private theorem swap_lt {n : ℕ} {a b r s : Fin n} (hab : b.val=a.val+1) (hrs : r<s)
    (h : ¬(r=a ∧ s=b)) : swap a b r < swap a b s := by
  simp only [swap_apply_def]
  split_ifs <;> omega

theorem move_extension {m : ℕ} (T : ParentTree m) (σ : Perm (Fin (m+1))) (hs : σ ∈ T.extensionPerms)
    {j : Fin ((m+1)/2)} (hj : j ∈ T.badPairs σ) : move σ j ∈ T.extensionPerms := by
  rw [extension_order] at hs ⊢
  intro i
  change (swap (leftSlot j) (rightSlot j)).symm (σ.symm (T.parent i)) <
    (swap (leftSlot j) (rightSlot j)).symm (σ.symm i.succ)
  rw [symm_swap]
  apply swap_lt rfl (hs i)
  rintro ⟨hl,hr⟩
  have hn := (mem_filter.mp hj).2
  apply hn
  have hp := congrArg σ hl
  have hc := congrArg σ hr
  simp only [apply_symm_apply] at hp hc
  rw [←hp,←hc]
  exact ⟨i,Or.inl ⟨rfl,rfl⟩⟩

theorem move_sign {n : ℕ} (σ : Perm (Fin n)) (j : Fin (n/2)) :
    (Perm.sign (move σ j) : ℤ) = -(Perm.sign σ : ℤ) := by
  simp [move,Perm.sign_swap (left_lt_right j).ne]

theorem move_twice {n : ℕ} (σ : Perm (Fin n)) (j : Fin (n/2)) : move (move σ j) j=σ := by
  simp [move,mul_assoc]

/-- The sign-reversing adjacent swap at the first nonedge cancels all other orders. -/
theorem imbalance_domino {m : ℕ} (T : ParentTree m) : T.imbalance =
    ∑ σ ∈ T.dominoPerms, (Perm.sign σ : ℤ) := by
  classical
  let B := T.extensionPerms.filter fun σ => T.badPairs σ≠∅
  have hn (σ) (h : σ ∈ B) : (T.badPairs σ).Nonempty := nonempty_iff_ne_empty.mpr (mem_filter.mp h).2
  let j (σ) (h : σ ∈ B) := (T.badPairs σ).min' (hn σ h)
  have hj (σ) (h : σ ∈ B) : j σ h ∈ T.badPairs σ := min'_mem _ _
  have hm (σ) (h : σ ∈ B) : move σ (j σ h) ∈ B := by
    refine mem_filter.mpr ⟨T.move_extension σ (mem_filter.mp h).1 (hj σ h),?_⟩
    rw [badPairs_move]
    exact (mem_filter.mp h).2
  have hzero : (∑ σ ∈ B, (Perm.sign σ : ℤ))=0 := by
    refine sum_involution (fun σ h => move σ (j σ h)) ?_ ?_ hm ?_
    · intro σ h
      rw [move_sign,add_neg_cancel]
    · intro σ h hne he
      have hflip := move_sign σ (j σ h)
      rw [he] at hflip
      omega
    · intro σ h
      have hidx : j (move σ (j σ h)) (hm σ h)=j σ h := by
        have he {s t : Finset (Fin ((m+1)/2))} (h : s=t) (hs : s.Nonempty) (ht : t.Nonempty) :
            s.min' hs=t.min' ht := by subst t; rfl
        exact he (T.badPairs_move σ _) _ _
      rw [hidx,move_twice]
  have h := sum_filter_add_sum_filter_not T.extensionPerms (fun σ => T.badPairs σ=∅) (fun σ => (Perm.sign σ : ℤ))
  change (∑ σ ∈ T.dominoPerms, (Perm.sign σ : ℤ)) + (∑ σ ∈ B, (Perm.sign σ : ℤ))=T.imbalance at h
  simpa [hzero] using h.symm

end TreeWronskian.ParentTree
