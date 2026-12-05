import BinomialWalks

/-! Constant fibers for deleting fixed points. None marks a newly inserted
fixed point and some b preserves a letter of the retained word. -/

namespace MarkProjection
open WalkCode BinomialWalks
abbrev Colored := List (Option Bool)

def mask (w : Colored) := w.map Option.isSome
def content (w : Colored) := w.filterMap id

def insert : Word → Word → Colored
  | [],_ => []
  | false::m,w => none::insert m w
  | true::m,x::w => some x::insert m w
  | true::_,[] => []

theorem insert_back (w : Colored) : insert (mask w) (content w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simpa [mask,content,insert] using ih

theorem insert_spec (m w : Word) (h : m.count true=w.length) :
    mask (insert m w)=m ∧ content (insert m w)=w := by
  induction m generalizing w with
  | nil => cases w <;> simp_all [insert,mask,content]
  | cons b m ih =>
    cases b with
    | false =>
      obtain ⟨hm,hw⟩ := ih w (by simpa using h)
      simpa [insert,mask,content] using And.intro hm hw
    | true =>
      cases w with
      | nil => simp at h
      | cons x w =>
        obtain ⟨hm,hw⟩ := ih w (by simpa using h)
        simpa [insert,mask,content] using And.intro hm hw

theorem mask_counts (w : Colored) :
    (mask w).count false=w.count none ∧ (mask w).count true=(content w).length := by
  induction w with
  | nil => simp [mask,content]
  | cons b w ih => cases b <;> simp [mask,content] at * <;> omega

def extensions (w : Word) (d : ℕ) :=
  { V : Colored // content V=w ∧ V.length=w.length+d ∧ V.count none=d }

def fiberEquiv (w : Word) (d : ℕ) :
    extensions w d ≃ ↥(words (w.length+d) d) where
  toFun v := ⟨mask v.val,(words_mem _ _ _).mpr
    ⟨by simpa [mask] using v.property.2.1,(mask_counts v.val).1.trans v.property.2.2⟩⟩
  invFun z := ⟨insert z.val w,by
    obtain ⟨hl,hc⟩ := (words_mem _ _ _).mp z.property
    have letters := count_letters z.val
    obtain ⟨hm,hw⟩ := insert_spec z.val w (by omega)
    refine ⟨hw,?_,?_⟩
    · have := congrArg List.length hm
      simpa [mask,hl] using this
    · rw [← (mask_counts _).1,hm,hc]⟩
  left_inv v := Subtype.ext (by
    change insert (mask v.val) w=v.val
    exact (congrArg (insert (mask v.val)) v.property.1.symm).trans (insert_back v.val))
  right_inv z := Subtype.ext (by
    obtain ⟨hl,hc⟩ := (words_mem _ _ _).mp z.property
    have letters := count_letters z.val
    exact (insert_spec z.val w (by omega)).1)

theorem fiber_count (w : Word) (d : ℕ) :
    Nat.card (extensions w d) = (w.length+d).choose d := by
  rw [Nat.card_congr (fiberEquiv w d),Nat.card_eq_fintype_card,Fintype.card_coe,card_words]

def full (v : Colored) := v.map (fun x => x.getD true)
def keptFlags : Colored → Word
  | [] => []
  | none::v => false::keptFlags v
  | some true::v => true::keptFlags v
  | some false::v => keptFlags v

def label : Word → Word → Colored
  | [],_ => []
  | false::v,f => some false::label v f
  | true::v,true::f => some true::label v f
  | true::v,false::f => none::label v f
  | true::_,[] => []

theorem label_back (v : Colored) : label (full v) (keptFlags v)=v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b with
    | none => simpa [label,full,keptFlags] using ih
    | some b => cases b <;> simpa [label,full,keptFlags] using ih

theorem label_spec (v f : Word) (h : v.count true=f.length) :
    full (label v f)=v ∧ keptFlags (label v f)=f := by
  induction v generalizing f with
  | nil => cases f <;> simp_all [label,full,keptFlags]
  | cons b v ih =>
    cases b with
    | false =>
      obtain ⟨hv,hf⟩ := ih f (by simpa using h)
      simpa [label,full,keptFlags] using And.intro hv hf
    | true =>
      cases f with
      | nil => simp at h
      | cons b f =>
        obtain ⟨hv,hf⟩ := ih f (by simpa using h)
        cases b <;> simpa [label,full,keptFlags] using And.intro hv hf

end MarkProjection
