import SixFoldWords
import SixFoldLineScore

/-! The transfer state stores the trailing white run in each row, capped at three. -/
namespace SixFoldState
open SixFoldColumns SixFoldWords SixFoldLines

def state (l : List ℕ) := l.foldl successor 0
def lastMask (l : List ℕ) := l.getLast?.getD 0
def scans (s : ℕ) : List ℕ → Prop
  | [] => True
  | m::l => possible s m=true ∧ scans (successor s m) l

theorem append_scan (s : ℕ) (l r : List ℕ) : scans s (l++r) ↔ scans s l ∧ scans (l.foldl successor s) r := by
  induction l generalizing s with
  | nil => simp [scans]
  | cons a l ih => simp only [List.cons_append,scans,List.foldl_cons,ih,and_assoc]

theorem advance_small (s m i : ℕ) : advanceAge s m i<4 := by
  unfold advanceAge
  split <;> omega

def written (v : Fin 6 → Fin 4) := (List.ofFn (fun i => (v i).val * 4^i.val)).sum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem digits : ∀ v : Fin 6 → Fin 4, ∀ i : Fin 6, age (written v) i=(v i).val := by decide +kernel

theorem age_updated (s m : ℕ) (i : Fin 6) : age (successor s m) i=advanceAge s m i :=
  digits (fun j => ⟨advanceAge s m j,advance_small ..⟩) i

theorem age_suffix (l : List ℕ) (i : Fin 6) : age (state l) i=min 3 (tailAge 0 (row i l)) := by
  induction l using List.reverseRecOn with
  | nil => simp [state,age,row,tailAge]
  | append_singleton l m ih =>
    rw [show state (l++[m])=successor (state l) m by simp [state],age_updated]
    simp only [row,List.map_append,List.map_cons,List.map_nil,age_append]
    unfold advanceAge
    rw [ih]
    unfold row
    cases m.testBit i <;> simp only [tailAge,Bool.false_eq_true,if_false,if_true] <;> omega

theorem last_white (l : List ℕ) (i : Fin 6) : white (state l) i=(lastMask l).testBit i := by
  induction l using List.reverseRecOn with
  | nil => simp [lastMask,state,white,age]
  | append_singleton l m _ =>
    rw [show state (l++[m])=successor (state l) m by simp [state]]
    simp only [white,age_updated,advanceAge]
    have eq : lastMask (l++[m])=m := by simp [lastMask]
    rw [eq]
    cases m.testBit i <;> simp

theorem state_small (l : List ℕ) : state l<4096 := by
  induction l using List.reverseRecOn with
  | nil => decide
  | append_singleton l m _ =>
    rw [show state (l++[m])=successor (state l) m by simp [state]]
    have bound := advance_small (state l) m
    have h0 := bound 0
    have h1 := bound 1
    have h2 := bound 2
    have h3 := bound 3
    have h4 := bound 4
    have h5 := bound 5
    norm_num [successor,rows,List.sum_cons]
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state_empty (l : List ℕ) (bounds : ∀ m ∈ l,m<64) : state l=0 ↔ lastMask l=0 := by
  have test : ∀ s : Fin 4096, s.val=0 ↔ ∀ i : Fin 6,white s i=false := by decide +kernel
  have b : lastMask l<64 := by
    cases eq : l.getLast? with
    | none => simp [lastMask,eq]
    | some z => simpa [lastMask,eq] using bounds z (List.mem_of_getLast? eq)
  have masks : ∀ z : Fin 64, z.val=0 ↔ ∀ i : Fin 6,z.val.testBit i=false := by decide +kernel
  rw [show state l=0 ↔ _ from test ⟨_,state_small l⟩,show lastMask l=0 ↔ _ from masks ⟨_,b⟩]
  exact forall_congr' fun i => by rw [last_white]

theorem last_color (l : List ℕ) (i : ℕ) : SixFoldLineScore.last false (row i l)=(lastMask l).testBit i := by
  induction l using List.reverseRecOn with
  | nil => simp [SixFoldLineScore.last,row,lastMask]
  | append_singleton l m _ => simp [row,SixFoldLineScore.last_append,SixFoldLineScore.last,lastMask]

end SixFoldState
