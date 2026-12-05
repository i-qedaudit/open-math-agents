import WalkCode

/-! The signed excursions of the free bridge record which of the two
meanders supplies each excursion removed by a middle letter. -/

namespace MarkSplit
open WalkCode

@[ext] structure Raw where
  middle : Word
  left : List Exc
  right : List Exc
  deriving DecidableEq

@[ext] structure Packed where
  bridge : Bridge
  left : List Exc
  right : List Exc
  deriving DecidableEq

def pushRaw (s : Bool) (t : Exc) (v : Raw) : Raw :=
  if s then ⟨s::v.middle,v.left,t::v.right⟩ else ⟨s::v.middle,t::v.left,v.right⟩

def restoreAux (l r : List Exc) : Bridge → Raw
  | [] => ⟨[],l,r⟩
  | (s,t)::bs => pushRaw s t (restoreAux l r bs)

def restore (v : Packed) := restoreAux v.left v.right v.bridge

def push (s : Bool) (t : Exc) (v : Packed) : Packed := {v with bridge := (s,t)::v.bridge}

def peelAux : Word → List Exc → List Exc → Packed
  | false::w, t::l, r => push false t (peelAux w l r)
  | true::w, l, t::r => push true t (peelAux w l r)
  | _,l,r => ⟨[],l,r⟩

def peel (v : Raw) := peelAux v.middle v.left v.right

theorem restore_push (s : Bool) (t : Exc) (v : Packed) :
    restore (push s t v) = pushRaw s t (restore v) := rfl

theorem peel_push (s : Bool) (t : Exc) (v : Raw) :
    peel (pushRaw s t v) = push s t (peel v) := by cases s <;> rfl

theorem peel_restore (v : Packed) : peel (restore v) = v := by
  rcases v with ⟨b,l,r⟩
  induction b with
  | nil => rfl
  | cons k b ih =>
    rcases k with ⟨s,t⟩
    change peel (pushRaw s t (restore ⟨b,l,r⟩)) = _
    rw [peel_push,ih]; rfl

theorem restore_peel (v : Raw) (hl : v.middle.count false ≤ v.left.length)
    (hr : v.middle.count true ≤ v.right.length) : restore (peel v) = v := by
  rcases v with ⟨w,l,r⟩
  induction w generalizing l r with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | false =>
      cases l with
      | nil => simp at hl
      | cons t l =>
        change restore (push false t (peel ⟨w,l,r⟩)) = _
        rw [restore_push,ih l r (by simpa using hl) (by simpa using hr)]; rfl
    | true =>
      cases r with
      | nil => simp at hr
      | cons t r =>
        change restore (push true t (peel ⟨w,l,r⟩)) = _
        rw [restore_push,ih l r (by simpa using hl) (by simpa using hr)]; rfl

theorem restored_sizes (v : Packed) :
    (restore v).middle.length = v.bridge.length ∧
    (restore v).left.length = v.left.length+(restore v).middle.count false ∧
    (restore v).right.length = v.right.length+(restore v).middle.count true ∧
    total (restore v).left+total (restore v).right =
      total (v.bridge.map Prod.snd)+total v.left+total v.right := by
  rcases v with ⟨b,l,r⟩
  induction b with
  | nil => simp [restore,restoreAux,total]
  | cons k b ih =>
    rcases k with ⟨s,t⟩
    rcases ih with ⟨h₁,h₂,h₃,h₄⟩
    change (pushRaw s t (restore ⟨b,l,r⟩)).middle.length = _ ∧ _
    cases s <;> simp [restore,restoreAux,pushRaw,total_cons] at * <;> omega

def valid (r : ℕ) (v : Raw) : Prop :=
  v.left.length = r+1+v.middle.count false ∧ v.right.length = r+1+v.middle.count true

def balanced (r : ℕ) (v : Packed) : Prop := v.left.length=r+1 ∧ v.right.length=r+1

theorem valid_restore (r : ℕ) (v : Packed) : valid r (restore v) ↔ balanced r v := by
  obtain ⟨_,hl,hr,_⟩ := restored_sizes v
  simp [valid,balanced,hl,hr]

theorem restore_valid {r : ℕ} {v : Raw} (h : valid r v) : restore (peel v) = v := by
  obtain ⟨hl,hr⟩ := h
  exact restore_peel v (by omega) (by omega)

theorem balanced_peel {r : ℕ} {v : Raw} (h : valid r v) : balanced r (peel v) := by
  rw [← valid_restore,restore_valid h]; exact h

def span (v : Raw) :=
  total v.left+total v.right+v.left.length+v.right.length+v.middle.length

theorem span_restore (v : Packed) :
    span (restore v) = (bridgeWord v.bridge).length+total v.left+total v.right+
      v.left.length+v.right.length := by
  obtain ⟨hm,hl,hr,hw⟩ := restored_sizes v
  have hc := count_letters (restore v).middle
  rw [span,hw,hl,hr,hm,bridge_length]
  omega

end MarkSplit
