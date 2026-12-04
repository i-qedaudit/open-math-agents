import SixFoldState

/-! An admissible prefix has legal columns, overlapping occupied neighbours and no closed short row run. -/
namespace SixFoldSteps
open SixFoldColumns SixFoldWords SixFoldState SixFoldLines

def allowed (m : ℕ) := m ∈ 0::palette
def touch (a b : ℕ) := ∃ i : Fin 6,a.testBit i=true ∧ b.testBit i=true
def bridge (a b : ℕ) := a=0 ∨ touch a b
def joined (a : ℕ) : List ℕ → Prop
  | [] => True
  | m::l => bridge a m ∧ joined m l

theorem small {m : ℕ} (h : allowed m) : m<64 := by
  simp only [allowed,palette,List.mem_cons,List.not_mem_nil,or_false] at h
  omega

theorem row_member (i : ℕ) : i ∈ rows ↔ i<6 := by simp [rows]; omega

theorem overlap_iff (l : List ℕ) (m : ℕ) : overlaps (state l) m=true ↔ touch (lastMask l) m := by
  simp only [overlaps,List.any_eq_true,Bool.and_eq_true,row_member,touch]
  constructor
  · rintro ⟨i,hi,w,c⟩
    exact ⟨⟨i,hi⟩,(last_white l ⟨i,hi⟩) ▸ w,c⟩
  · rintro ⟨i,a,b⟩
    exact ⟨i,i.isLt,(last_white l i).symm ▸ a,b⟩

theorem closed_iff (l : List ℕ) (m : ℕ) : closed (state l) m=true ↔
    ∀ i : Fin 6,m.testBit i=false → long (tailAge 0 (row i l)) := by
  simp only [closed,List.all_eq_true,row_member,Bool.or_eq_true,beq_iff_eq]
  have endEq (i : Fin 6) : (age (state l) i=0 ∨ age (state l) i=3) ↔ long (tailAge 0 (row i l)) := by
    rw [age_suffix]
    unfold long
    omega
  constructor
  · intro h i black
    have e := h i i.isLt
    exact (endEq i).mp (e.resolve_right (by simp [black]))
  · intro h i hi
    cases white : m.testBit i with
    | true => exact Or.inr rfl
    | false => exact Or.inl ((endEq ⟨i,hi⟩).mpr (h ⟨i,hi⟩ white))

theorem move {l : List ℕ} (bound : ∀ m ∈ l,m<64) (m : ℕ) :
    possible (state l) m=true ↔ allowed m ∧ bridge (lastMask l) m ∧
      ∀ i : Fin 6,m.testBit i=false → long (tailAge 0 (row i l)) := by
  rw [←closed_iff]
  by_cases z : m=0
  · subst m
    have zt : ¬touch (lastMask l) 0 := by simp [touch]
    simp only [possible,if_true,beq_iff_eq,allowed,List.mem_cons_self,bridge,zt,or_false,true_and]
    have eq := state_empty l bound
    refine ⟨fun zero => ⟨eq.mp zero,?_⟩,fun h => eq.mpr h.1⟩
    simp [zero,closed,age]
  · simp [possible,z,allowed,bridge,state_empty l bound,overlap_iff,and_assoc]

theorem join_snoc (p : ℕ) (l : List ℕ) (m : ℕ) : joined p (l++[m]) ↔ joined p l ∧ bridge (l.getLast?.getD p) m := by
  induction l generalizing p with
  | nil => simp [joined]
  | cons a l ih =>
    simp only [List.cons_append,joined,ih]
    cases l <;> simp [and_assoc,List.getLast?_cons]

theorem prefix_iff (l : List ℕ) (bound : ∀ m ∈ l,m<64) : scans 0 l ↔
    (∀ m ∈ l,allowed m) ∧ joined 0 l ∧ ∀ i : Fin 6, passed 0 (row i l) := by
  induction l using List.reverseRecOn with
  | nil => simp [scans,joined,row,passed]
  | append_singleton l m ih =>
    have old : ∀ x ∈ l,x<64 := fun x h => bound x (by simp [h])
    rw [append_scan]
    change (_ ∧ possible (state l) m=true ∧ True) ↔ _
    rw [and_true,move old,ih old,join_snoc]
    have rowsOk (i : Fin 6) : passed 0 (row i (l++[m])) ↔ passed 0 (row i l) ∧
        (m.testBit i=false → long (tailAge 0 (row i l))) := by
      rw [show row i (l++[m])=row i l++[m.testBit i] by simp [row],passed_append]
      cases m.testBit i <;> simp [passed]
    simp only [List.mem_append,List.mem_singleton,rowsOk,forall_and]
    change ((_ ∧ _ ∧ _) ∧ _ ∧ bridge (lastMask l) m ∧ _) ↔
      (∀ x, x ∈ l ∨ x=m → allowed x) ∧ (_ ∧ bridge (lastMask l) m) ∧ _ ∧ _
    constructor
    · rintro ⟨⟨masks,chain,rows⟩,mask,link,ends⟩
      exact ⟨fun x h => h.elim (masks x) (fun e => e.symm ▸ mask),⟨chain,link⟩,rows,ends⟩
    · rintro ⟨masks,⟨chain,link⟩,rows,ends⟩
      exact ⟨⟨fun x hx => masks x (Or.inl hx),chain,rows⟩,masks m (Or.inr rfl),link,ends⟩

end SixFoldSteps
