import SixFoldRead

/-! Color changes in a half row count Across clues after rotation about the center. -/
namespace SixFoldLineScore
open SixFoldRead

def toggle (v w : Bool) := if v=w then 0 else 1
def bit (v : Bool) := if v then 1 else 0
def last (p : Bool) : List Bool → Bool
  | [] => p
  | v::l => last v l
def changes (p : Bool) : List Bool → ℕ
  | [] => 0
  | v::l => toggle p v+changes v l
def between (p : Bool) (l : List Bool) (q : Bool) := changes p l+toggle (last p l) q

theorem toggle_comm (v w : Bool) : toggle v w=toggle w v := by cases v <;> cases w <;> rfl

theorem changes_append (v : Bool) (l r : List Bool) : changes v (l++r)=changes v l+changes (last v l) r := by
  induction l generalizing v with
  | nil => simp [changes,last]
  | cons u l ih => simp only [List.cons_append,changes,last,ih,Nat.add_assoc]

theorem last_append (v : Bool) (l r : List Bool) : last v (l++r)=last (last v l) r := by
  induction l generalizing v with
  | nil => rfl
  | cons u l ih => exact ih u

theorem between_append (v w : Bool) (l r : List Bool) :
    between v (l++r) w=changes v l+between (last v l) r w := by
  simp only [between,changes_append,last_append,Nat.add_assoc]

theorem reverse (p q : Bool) (l : List Bool) : between p l.reverse q=between q l p := by
  induction l generalizing p q with
  | nil => simpa [between,changes,last] using toggle_comm p q
  | cons v l ih =>
    rw [List.reverse_cons,between_append]
    change changes p l.reverse+(toggle (last p l.reverse) v+0+toggle v q)=
      toggle q v+changes v l+toggle (last v l) p
    have h := ih p v
    unfold between at h
    rw [toggle_comm v q]
    omega

theorem closed_pair (p q : Bool) (l r : List Bool) :
    between p (l++r.reverse) q=changes p l+changes q r+toggle (last p l) (last q r) := by
  rw [between_append,reverse,between,toggle_comm (last q r) (last p l),Nat.add_assoc]

theorem closed_center (p q m : Bool) (l r : List Bool) :
    between p (l++m::r.reverse) q=changes p l+changes q r+toggle (last p l) m+toggle (last q r) m := by
  rw [between_append]
  change changes p l+(toggle (last p l) m+changes m r.reverse+toggle (last m r.reverse) q)=_
  have h := reverse m q r
  unfold between at h
  omega

theorem up_down (p : Bool) (l : List Bool) : 2*entries p l+bit p=changes p l+bit (last p l) := by
  induction l generalizing p with
  | nil => simp [entries,changes,last]
  | cons v l ih =>
    have h := ih v
    have edge (a b : Bool) : 2*(if a=false ∧ b=true then 1 else 0)+bit a=toggle a b+bit b := by
      cases a <;> cases b <;> decide
    have e := edge p v
    change 2*((if p=false ∧ v=true then 1 else 0)+entries v l)+bit p=toggle p v+changes v l+bit (last v l)
    omega

theorem twice_count (l : List Bool) : 2*WeakLines.count l.length (cell l)=between false l false := by
  rw [←SixFoldRead.count]
  have eq := up_down false l
  unfold between
  cases h : last false l <;> simp [h,bit,toggle] at eq ⊢ <;> exact eq

end SixFoldLineScore
