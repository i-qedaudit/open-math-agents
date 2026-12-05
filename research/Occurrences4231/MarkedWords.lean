import FreeEndpoint
import Meanders

/-! Two horizontal separators are placed between three ordinary walks.
The arithmetic difference specifying the number of common arcs is signed.
At positive values it equals the actual number of common arcs. -/

namespace MarkedWords
open WalkCode MarkSplit Meanders

@[ext] structure Triple where
  before : Word
  middle : Word
  after : Word
  deriving DecidableEq

def whole (t : Triple) := t.after ++ (t.middle ++ t.before)
def size (t : Triple) := t.before.length+t.middle.length+t.after.length+2

def good (r : ℕ) (t : Triple) : Prop :=
  walk 0 (whole t)=some 0 ∧ net t.before - t.middle.count false = (r:ℤ)

theorem good_iff (r : ℕ) (t : Triple) :
    good r t ↔ walk 0 t.before=some (r+t.middle.count false) ∧
      walk 0 (flip t.after)=some (r+t.middle.count true) := by
  constructor
  · rintro ⟨hc,hn⟩
    cases hb : walk 0 t.before with
    | none => simp [whole,walk_append,hb] at hc
    | some i =>
      have hi := walk_net hb
      have eq : i=r+t.middle.count false := by omega
      subst i
      have ha : walk (r+t.middle.count true) t.after=some 0 := by
        simpa only [whole,walk_append,hb,Option.bind_some,walk_high] using hc
      exact ⟨rfl,walk_reverse ha⟩
  · rintro ⟨hb,he⟩
    have ha := walk_reverse he
    rw [Meanders.flip_flip] at ha
    have hn := walk_net hb
    exact ⟨by simp only [whole,walk_append,hb,Option.bind_some,walk_high,ha], by omega⟩

def getM (w : Word) := (parse w).getD base
def fromBlocks : List Exc → M
  | [] => base
  | t::ts => ⟨t,ts⟩

theorem get_walk {w : Word} {i : ℕ} (h : walk 0 w=some i) :
    Meanders.emit (getM w)=w ∧ (getM w).below.length=i := by
  rw [← parse_height] at h
  cases he : parse w with
  | none => simp [he] at h
  | some v =>
    simp [he] at h
    simpa only [getM,he,Option.getD_some] using And.intro (emit_parse he) h

theorem from_blocks (v : M) : fromBlocks (blocks v)=v := by cases v; rfl

theorem blocks_from {ts : List Exc} (h : ts ≠ []) : blocks (fromBlocks ts)=ts := by
  cases ts with
  | nil => exact (h rfl).elim
  | cons t ts => rfl

theorem get_emit (v : M) : getM (Meanders.emit v)=v := by simp [getM,parse_emit]

def pack (t : Triple) : Raw := ⟨t.middle,blocks (getM t.before),blocks (getM (flip t.after))⟩
def unpack (v : Raw) : Triple :=
  ⟨Meanders.emit (fromBlocks v.left),v.middle,flip (Meanders.emit (fromBlocks v.right))⟩

theorem unpack_pack {r : ℕ} {t : Triple} (h : good r t) : unpack (pack t)=t := by
  obtain ⟨hl,hr⟩ := (good_iff r t).mp h
  obtain ⟨el,_⟩ := get_walk hl
  obtain ⟨er,_⟩ := get_walk hr
  ext <;> simp [unpack,pack,from_blocks,el,er,Meanders.flip_flip]

theorem valid_pack {r : ℕ} {t : Triple} (h : good r t) : valid r (pack t) := by
  obtain ⟨hl,hr⟩ := (good_iff r t).mp h
  obtain ⟨_,el⟩ := get_walk hl
  obtain ⟨_,er⟩ := get_walk hr
  simp [valid,pack,blocks,el,er,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem valid_ne {r : ℕ} {v : Raw} (h : valid r v) : v.left ≠ [] ∧ v.right ≠ [] := by
  obtain ⟨hl,hr⟩ := h
  constructor
  · intro he; rw [he] at hl; simp at hl; omega
  · intro he; rw [he] at hr; simp at hr; omega

theorem pack_unpack {r : ℕ} {v : Raw} (h : valid r v) : pack (unpack v)=v := by
  obtain ⟨hl,hr⟩ := valid_ne h
  ext <;> simp [pack,unpack,get_emit,Meanders.flip_flip,blocks_from hl,blocks_from hr]

theorem good_unpack {r : ℕ} {v : Raw} (h : valid r v) : good r (unpack v) := by
  obtain ⟨hl,hr⟩ := valid_ne h
  obtain ⟨el,er⟩ := h
  have len (ts : List Exc) (hs : ts ≠ []) : (fromBlocks ts).below.length+1=ts.length := by
    rw [← blocks_from hs]; simp [blocks,fromBlocks]
  have ll := len v.left hl
  have lr := len v.right hr
  rw [good_iff]
  simp only [unpack,Meanders.flip_flip,walk_emit,Option.some.injEq]
  omega

theorem size_unpack {r : ℕ} {v : Raw} (h : valid r v) : size (unpack v)=span v := by
  obtain ⟨hl,hr⟩ := valid_ne h
  have hl' := congrArg List.length (blocks_from hl)
  have hr' := congrArg List.length (blocks_from hr)
  simp only [blocks,List.length_cons] at hl' hr'
  simp [size,unpack,Meanders.flip,emit_length,blocks_from hl,blocks_from hr,span]; omega

def markedPaths (m r : ℕ) := { t : Triple // good r t ∧ size t=2*m+2 }

def encoding (m r : ℕ) : markedPaths m r ≃ FreeEndpoint.marked m r where
  toFun t := ⟨pack t.val,valid_pack t.property.1,by
    rw [← size_unpack (valid_pack t.property.1),unpack_pack t.property.1,t.property.2]⟩
  invFun v := ⟨unpack v.val,good_unpack v.property.1,by rw [size_unpack v.property.1,v.property.2]⟩
  left_inv t := Subtype.ext (unpack_pack t.property.1)
  right_inv v := Subtype.ext (pack_unpack v.property.1)

def bijection (m r : ℕ) (hr : r ≤ m) : markedPaths m r ≃ FreeEndpoint.endpoint m r :=
  (encoding m r).trans (FreeEndpoint.equivalence m r hr)

end MarkedWords
