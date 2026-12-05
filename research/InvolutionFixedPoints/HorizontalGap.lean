import Mathlib

/-! Reversible decomposition of a U/D word at its compulsory downs. True is
an up step. The score counts weak peaks when horizontal separators close
each word. -/

namespace HorizontalGap

abbrev Word := List Bool

def block (k : ℕ) (w : Word) : Word := List.replicate k true ++ false :: w

def pack : List ℕ → Word → Word
  | [], w => w
  | k :: ks, w => block k (pack ks w)

def cutOne : Word → Option (ℕ × Word)
  | [] => none
  | false :: w => some (0,w)
  | true :: w => (cutOne w).map (fun p => (p.1+1,p.2))

theorem cutOne_block (k : ℕ) (w : Word) : cutOne (block k w) = some (k,w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (cutOne (block k w)).map _ = _
    rw [ih]; rfl

theorem uncut {w : Word} {k : ℕ} {s : Word} (h : cutOne w = some (k,s)) : w = block k s := by
  induction w generalizing k s with
  | nil => simp [cutOne] at h
  | cons b w ih =>
    cases b with
    | false => simpa [cutOne,block] using congrArg (fun x => (x.map (fun p => block p.1 p.2))) h
    | true =>
      cases he : cutOne w with
      | none => simp [cutOne,he] at h
      | some a =>
        rcases a with ⟨j,t⟩
        simp [cutOne,he] at h
        obtain ⟨rfl,rfl⟩ := h
        simpa [block,List.replicate_succ] using congrArg (List.cons true) (ih he)

def cut : ℕ → Word → Option (List ℕ × Word)
  | 0, w => some ([],w)
  | i+1, w => do
    let (k,t) ← cutOne w
    let (ks,s) ← cut i t
    return (k :: ks,s)

theorem cut_pack (ks : List ℕ) (w : Word) : cut ks.length (pack ks w) = some (ks,w) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [cut,pack,cutOne_block,ih]

theorem cut_spec {i : ℕ} {w : Word} {ks : List ℕ} {s : Word} (h : cut i w = some (ks,s)) :
    ks.length = i ∧ w = pack ks s := by
  induction i generalizing w ks s with
  | zero =>
    simp [cut] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨rfl,rfl⟩
  | succ i ih =>
    cases he : cutOne w with
    | none => simp [cut,he] at h
    | some a =>
      obtain ⟨k,t⟩ := a
      cases hj : cut i t with
      | none => simp [cut,he,hj] at h
      | some b =>
        obtain ⟨ks',s'⟩ := b
        simp [cut,he,hj] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hl,hw⟩ := ih hj
        exact ⟨by simp [hl], by rw [uncut he,hw]; rfl⟩

def downs (w : Word) := w.count false

theorem downs_block (k : ℕ) (w : Word) : downs (block k w) = downs w+1 := by
  simp [downs,block,List.count_append,List.count_replicate]

theorem cutOne_exists {w : Word} (h : 0 < downs w) : ∃ k s, cutOne w = some (k,s) := by
  induction w with
  | nil => simp [downs] at h
  | cons b w ih =>
    cases b with
    | false => exact ⟨0,w,rfl⟩
    | true =>
      obtain ⟨k,s,hc⟩ := ih (by simpa [downs] using h)
      exact ⟨k+1,s,by simp [cutOne,hc]⟩

theorem cut_exists {i : ℕ} {w : Word} (h : i ≤ downs w) : ∃ ks s, cut i w = some (ks,s) := by
  induction i generalizing w with
  | zero => exact ⟨[],w,rfl⟩
  | succ i ih =>
    obtain ⟨k,t,hc⟩ := cutOne_exists (by omega : 0 < downs w)
    rw [uncut hc,downs_block] at h
    obtain ⟨ks,s,he⟩ := ih (by omega : i ≤ downs t)
    exact ⟨k::ks,s,by simp [cut,hc,he]⟩

def feasible : ℕ → Word → Prop
  | _, [] => True
  | i, true :: w => feasible (i+1) w
  | i, false :: w => 0 < i ∧ feasible (i-1) w

theorem feasible_block (k i : ℕ) (w : Word) :
    feasible i (block k w) ↔ 0 < i+k ∧ feasible (i+k-1) w := by
  induction k generalizing i with
  | zero => simp [block,feasible]
  | succ k ih =>
    change feasible (i+1) (block k w) ↔ _
    rw [ih, show i+1+k = i+(k+1) by omega]

theorem feasible_pack (ks : List ℕ) (w : Word) (i : ℕ) :
    feasible (ks.length+i) (pack ks w) ↔ feasible (ks.sum+i) w := by
  induction ks generalizing i with
  | nil => simp [pack]
  | cons k ks ih =>
    rw [pack, feasible_block]
    simp only [List.length_cons,List.sum_cons]
    have h : ks.length+1+i+k-1 = ks.length+(k+i) := by omega
    rw [h,ih]; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

inductive Previous where | horiz | up | down deriving DecidableEq

def score : Previous → Word → ℕ
  | a, [] => if a = .up then 1 else 0
  | _, true :: w => score .up w
  | a, false :: w => (if a = .down then 0 else 1) + score .down w

theorem score_up_block (k : ℕ) (w : Word) : score .up (block k w) = 1+score .down w := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem score_block (a : Previous) (k : ℕ) (w : Word) :
    score a (block k w) = (if a = .down ∧ k = 0 then 0 else 1)+score .down w := by
  cases k with
  | zero => simp [block,score]
  | succ k =>
    change score .up (block k w) = _
    simpa using score_up_block k w

def active (ks : List ℕ) : ℕ := (ks.filter (· != 0)).length

theorem score_down_pack (ks : List ℕ) (w : Word) :
    score .down (pack ks w) = active ks+score .down w := by
  induction ks with
  | nil => simp [active,pack]
  | cons k ks ih =>
    rw [pack,score_block,ih]
    by_cases hk : k = 0 <;> simp [active,hk]; omega

theorem score_good_prefix (k : ℕ) (ks : List ℕ) (w : Word) :
    score .horiz (pack (k :: ks) w) = 1+active ks+score .down w := by
  simp [pack,score_block,score_down_pack,Nat.add_assoc]

end HorizontalGap
