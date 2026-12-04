import Mathlib

/-! Four-neighbor white-cell paths, with interval and coordinate-map lemmas. -/
namespace FerlandWalks

abbrev Point := ℕ × ℕ

def Adj (p q : Point) : Prop :=
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2)) ∨
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1))

inductive Walk (white : Point → Prop) : Point → Point → Prop where
  | start (p) (hp : white p) : Walk white p p
  | step {p q r} (path : Walk white p q) (edge : Adj q r) (hr : white r) : Walk white p r

def Connected (white : Point → Prop) : Prop := ∀ p q, white p → white q → Walk white p q

theorem adjacent_symm {p q : Point} (h : Adj p q) : Adj q p := by
  unfold Adj at *
  tauto

theorem adjacent_swap {p q : Point} (h : Adj p q) : Adj p.swap q.swap := by
  unfold Adj at *
  simpa only [Prod.fst_swap,Prod.snd_swap,or_comm] using h

theorem Walk.finish {w : Point → Prop} {p q : Point} (h : Walk w p q) : w q := by
  cases h with
  | start hp => exact hp
  | step _ _ hq => exact hq

theorem Walk.append {w : Point → Prop} {p q r : Point} (first : Walk w p q) (last : Walk w q r) :
    Walk w p r := by
  induction last with
  | start => exact first
  | step _ edge hr ih => exact .step ih edge hr

theorem Walk.reverse {w : Point → Prop} {p q : Point} (h : Walk w p q) : Walk w q p := by
  induction h with
  | start hp => exact .start _ hp
  | @step q r previous edge hr ih =>
    exact (Walk.step (.start r hr) (adjacent_symm edge) previous.finish).append ih

theorem Walk.map {w v : Point → Prop} {p q : Point} (path : Walk w p q) (f : Point → Point)
    (live : ∀ a, w a → v (f a)) (edge : ∀ a b, Adj a b → Adj (f a) (f b)) : Walk v (f p) (f q) := by
  induction path with
  | start hp => exact .start _ (live _ hp)
  | step _ e hr ih => exact .step ih (edge _ _ e) (live _ hr)

theorem connected_of_anchor {w : Point → Prop} (p : Point) (all : ∀ q, w q → Walk w p q) :
    Connected w := fun x y hx hy => (all x hx).reverse.append (all y hy)

theorem segment {w : Point → Prop} (f : ℕ → Point) (edge : ∀ t, Adj (f t) (f (t+1)))
    (a b : ℕ) (live : ∀ t, min a b ≤ t → t ≤ max a b → w (f t)) : Walk w (f a) (f b) := by
  have forward (lo n : ℕ) (holds : ∀ t, lo ≤ t → t ≤ lo+n → w (f t)) : Walk w (f lo) (f (lo+n)) := by
    induction n with
    | zero => exact Walk.start _ (holds lo (by omega) (by omega))
    | succ n ih =>
      exact .step (ih (fun t low hi => holds t low (by omega))) (edge (lo+n)) (holds _ (by omega) (by omega))
  rcases le_total a b with h|h
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    exact forward _ _ (fun t lo hi => live _ (by omega) (by omega))
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (forward _ _ (fun t lo hi => live _ (by omega) (by omega))).reverse

theorem horizontal {w : Point → Prop} {r a b : ℕ}
    (live : ∀ t, min a b ≤ t → t ≤ max a b → w (r,t)) : Walk w (r,a) (r,b) :=
  segment (fun t => (r,t)) (fun _ => Or.inl ⟨rfl,Or.inl rfl⟩) a b live

theorem vertical {w : Point → Prop} {c a b : ℕ}
    (live : ∀ t, min a b ≤ t → t ≤ max a b → w (t,c)) : Walk w (a,c) (b,c) :=
  segment (fun t => (t,c)) (fun _ => Or.inr ⟨rfl,Or.inl rfl⟩) a b live

end FerlandWalks
