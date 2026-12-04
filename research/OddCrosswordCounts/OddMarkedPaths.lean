import OddDiagrams

/-! Splitting a rectangular lattice path at a marked vertex. -/
namespace OddMarkedPaths
open OddDiagrams

def Words (x y : ℕ) := {l : List Bool // l.count true=x ∧ l.count false=y}

theorem length_counts (l : List Bool) : l.length=l.count true+l.count false := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp <;> omega

instance {x y : ℕ} : Finite (Words x y) := by
  let f (w : Words x y) : List.Vector Bool (x+y) :=
    ⟨w.val,by rw [length_counts, w.prop.1,w.prop.2]⟩
  exact Finite.of_injective f fun _ _ eq => Subtype.ext (congrArg (fun v : List.Vector Bool (x+y) => v.toList) eq)

noncomputable instance {x y : ℕ} : Fintype (Words x y) := Fintype.ofFinite _

theorem monochrome {l : List Bool} {b : Bool} (none : l.count (!b)=0) :
    l=List.replicate l.length b := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    by_cases same : c=b
    · subst c
      have h : l.count (!b)=0 := by cases b <;> simpa [List.count_cons] using none
      simpa only [List.length_cons, List.replicate_succ] using congrArg (List.cons b) (ih h)
    · cases b <;> cases c <;> simp_all

def splitWord (x y : ℕ) : Words (x+1) (y+1) ≃ Words x (y+1) ⊕ Words (x+1) y := by
  let forward : Words (x+1) (y+1) → Words x (y+1) ⊕ Words (x+1) y
    | ⟨[],h⟩ => False.elim (by simpa using h.1)
    | ⟨true::l,h⟩ => .inl ⟨l, by simpa [List.count_cons] using h⟩
    | ⟨false::l,h⟩ => .inr ⟨l, by simpa [List.count_cons] using h⟩
  let back : Words x (y+1) ⊕ Words (x+1) y → Words (x+1) (y+1)
    | .inl ⟨l,h⟩ => ⟨true::l, by simp [h.1,h.2]⟩
    | .inr ⟨l,h⟩ => ⟨false::l, by simp [h.1,h.2]⟩
  refine ⟨forward,back,?_,?_⟩
  · rintro ⟨_|⟨b,l⟩,h⟩
    · simp at h
    · cases b <;> rfl
  · rintro (⟨l,h⟩|⟨l,h⟩) <;> rfl

theorem word_card (x y : ℕ) : Fintype.card (Words x y) = (x+y).choose x := by
  induction x generalizing y with
  | zero =>
    let deflt : Words 0 y := ⟨List.replicate y false,by simp [List.count_replicate]⟩
    let one : Unique (Words 0 y) := {
      default := deflt
      uniq := by
        intro w
        have mono := monochrome (b:=false) (l:=w.val) w.prop.1
        have len : w.val.length=y := by rw [length_counts,w.prop.1,w.prop.2,zero_add]
        apply Subtype.ext
        simpa only [len] using mono }
    simp
  | succ x ih =>
    induction y with
    | zero =>
      let deflt : Words (x+1) 0 := ⟨List.replicate (x+1) true,by simp [List.count_replicate]⟩
      let one : Unique (Words (x+1) 0) := {
        default := deflt
        uniq := by
          intro w
          have mono := monochrome (b:=true) (l:=w.val) w.prop.2
          have len : w.val.length=x+1 := by rw [length_counts,w.prop.1,w.prop.2,add_zero]
          apply Subtype.ext
          simpa only [len] using mono }
      simp
    | succ y prev =>
      rw [Fintype.card_congr (splitWord x y),Fintype.card_sum,ih,prev]
      rw [show x+1+y=x+(y+1) by omega,show x+1+(y+1)=x+(y+1)+1 by omega,
        Nat.choose_succ_succ]

noncomputable def diagramWords (x y : ℕ) : Shape y x ≃ Words x y :=
  Fintype.equivOfCardEq (by rw [OddDiagrams.card,word_card,Nat.choose_symm_add,Nat.add_comm])

def Splits (x y : ℕ) := {p : List Bool × List Bool //
  (p.1++p.2).count true=x ∧ (p.1++p.2).count false=y}

def marked (x y : ℕ) : Splits x y ≃ Words x y × Fin (x+y+1) := by
  let forward (p : Splits x y) : Words x y × Fin (x+y+1) :=
    (⟨p.val.1++p.val.2,p.prop⟩,⟨p.val.1.length,by
      have h := length_counts (p.val.1++p.val.2)
      rw [p.prop.1,p.prop.2,List.length_append] at h
      omega⟩)
  let back (w : Words x y × Fin (x+y+1)) : Splits x y :=
    ⟨(w.1.val.take w.2.val,w.1.val.drop w.2.val),by simpa using w.1.prop⟩
  refine ⟨forward,back,?_,?_⟩
  · rintro ⟨⟨l,r⟩,p⟩
    apply Subtype.ext
    simp [forward,back]
  · rintro ⟨w,i⟩
    apply Prod.ext
    · apply Subtype.ext
      simp [forward,back]
    · apply Fin.ext
      have l : w.val.length=x+y := by rw [length_counts,w.prop.1,w.prop.2]
      change (w.val.take i.val).length = i.val
      rw [List.length_take,l,min_eq_left (by omega)]

theorem split_card (x y : ℕ) : Nat.card (Splits x y) = (x+y+1)*(x+y).choose x := by
  rw [Nat.card_congr (marked x y),Nat.card_prod,Nat.card_eq_fintype_card,word_card,Nat.card_fin,
    Nat.mul_comm]

end OddMarkedPaths
