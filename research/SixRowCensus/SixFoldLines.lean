import SixRowTriples

/-! A row split at the centre. An unfinished run in either half is tested exactly at the seam. -/
namespace SixFoldLines

def long (a : ℕ) := a=0 ∨ 3 ≤ a
def tailAge (a : ℕ) : List Bool → ℕ
  | [] => a
  | true::r => tailAge (a+1) r
  | false::r => tailAge 0 r
def passed (a : ℕ) : List Bool → Prop
  | [] => True
  | true::r => passed (a+1) r
  | false::r => long a ∧ passed 0 r
def legal (a : ℕ) (l : List Bool) := passed a l ∧ long (tailAge a l)

theorem age_append (a : ℕ) (l r : List Bool) :
    tailAge a (l++r)=tailAge (tailAge a l) r := by
  induction l generalizing a with
  | nil => rfl
  | cons v l ih => cases v <;> exact ih _

theorem passed_append (a : ℕ) (l r : List Bool) :
    passed a (l++r) ↔ passed a l ∧ passed (tailAge a l) r := by
  induction l generalizing a with
  | nil => simp [tailAge,passed]
  | cons v l ih =>
    cases v <;> simp only [List.cons_append,passed,tailAge,ih,and_assoc]

theorem legal_append (a : ℕ) (l r : List Bool) :
    legal a (l++r) ↔ passed a l ∧ legal (tailAge a l) r := by
  simp only [legal,passed_append,age_append,and_assoc]

theorem reverse_seam (l : List Bool) (b : ℕ) :
    legal b l.reverse ↔ passed 0 l ∧ long (tailAge 0 l+b) := by
  induction l using List.reverseRecOn generalizing b with
  | nil => simp [legal,passed,tailAge]
  | append_singleton l v ih =>
    rw [List.reverse_append]
    cases v with
    | true =>
      change legal (b+1) l.reverse ↔ _
      rw [ih,passed_append,age_append]
      simp only [passed,tailAge,and_true]
      rw [show tailAge 0 l+(b+1)=(tailAge 0 l+1)+b by omega]
    | false =>
      change (long b ∧ passed 0 l.reverse) ∧ long (tailAge 0 l.reverse) ↔ _
      rw [and_assoc]
      change long b ∧ legal 0 l.reverse ↔ _
      rw [ih,passed_append,age_append]
      simp only [passed,tailAge,Nat.zero_add,Nat.add_zero,and_true]
      tauto

theorem even_seam (l r : List Bool) : legal 0 (l++r.reverse) ↔
    passed 0 l ∧ passed 0 r ∧ long (tailAge 0 l+tailAge 0 r) := by
  rw [legal_append,reverse_seam,Nat.add_comm]

theorem odd_seam (l r : List Bool) (m : Bool) : legal 0 (l++m::r.reverse) ↔
    passed 0 l ∧ passed 0 r ∧ (if m then 3 ≤ tailAge 0 l+1+tailAge 0 r
      else long (tailAge 0 l) ∧ long (tailAge 0 r)) := by
  rw [legal_append]
  cases m with
  | true =>
    change (_ ∧ legal (tailAge 0 l+1) r.reverse) ↔ _
    rw [reverse_seam]
    simp only [if_true,long]
    constructor <;> rintro ⟨a,b,h⟩ <;> exact ⟨a,b,by omega⟩
  | false =>
    change (_ ∧ (long _ ∧ passed 0 r.reverse) ∧ long (tailAge 0 r.reverse)) ↔ _
    rw [and_assoc (a:=long _)]
    change (_ ∧ long _ ∧ legal 0 r.reverse) ↔ _
    rw [reverse_seam]
    simp only [Nat.add_zero,Bool.false_eq_true,if_false]
    tauto

theorem cap_long (a : ℕ) : long (min 3 a) ↔ long a := by unfold long; omega
theorem cap_both (a b : ℕ) : long (min 3 a+min 3 b) ↔ long (a+b) := by unfold long; omega
theorem cap_center (a b : ℕ) : 3 ≤ min 3 a+1+min 3 b ↔ 3 ≤ a+1+b := by omega

def begins : ℕ → List Bool → Prop
  | 0, _ => True
  | _+1, [] => False
  | n+1, v::l => v=true ∧ begins n l

def checked (prev : Bool) : List Bool → Prop
  | [] => True
  | v::r => (prev=false → v=true → begins 2 r) ∧ checked v r

theorem from_left (a : ℕ) (l : List Bool) : legal a l ↔
    (if a=0 then True else begins (3-a) l) ∧ checked (decide (0<a)) l := by
  induction l generalizing a with
  | nil =>
    match a with
    | 0 | 1 | 2 | _+3 => simp [legal,passed,tailAge,long,begins,checked]
  | cons v l ih =>
    cases v with
    | true =>
      change legal (a+1) l ↔ _
      rw [ih]
      match a with
      | 0 | 1 | 2 | _+3 => simp [begins,checked]
    | false =>
      change (long a ∧ passed 0 l) ∧ long (tailAge 0 l) ↔ _
      rw [and_assoc]
      change long a ∧ legal 0 l ↔ _
      rw [ih]
      match a with
      | 0 | 1 | 2 | _+3 => simp [long,begins,checked]

end SixFoldLines
