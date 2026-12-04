import Mathlib

/-! A certificate checker for reverse unit propagation on clauses stored as two natural-number bitsets. -/
namespace RigidityRup

abbrev Mask := ℕ × ℕ
abbrev Hint := ℕ × ℕ
abbrev Record := Mask × List Hint

def Holds (a : ℕ → Bool) (c : Mask) : Prop :=
  (∃ i, c.1.testBit i=true ∧ a i=true) ∨ (∃ i, c.2.testBit i=true ∧ a i=false)
def Known (a : ℕ → Bool) (t f : ℕ) : Prop :=
  (∀ i, t.testBit i=true → a i=true) ∧ (∀ i, f.testBit i=true → a i=false)
def sub (a b : ℕ) : Bool := (a &&& b)==a

theorem subset_bit {a b i : ℕ} (h : sub a b=true) (ha : a.testBit i=true) : b.testBit i=true := by
  have eq : a &&& b=a := beq_iff_eq.mp h
  have val := congrArg (fun k : ℕ => k.testBit i) eq
  simpa [ha] using val

theorem start {a : ℕ → Bool} {c : Mask} (bad : ¬Holds a c) : Known a c.2 c.1 := by
  constructor
  · intro i bit
    cases val : a i with
    | false => exact False.elim (bad (Or.inr ⟨i,bit,val⟩))
    | true => rfl
  · intro i bit
    cases val : a i with
    | false => rfl
    | true => exact False.elim (bad (Or.inl ⟨i,bit,val⟩))

theorem forced {a : ℕ → Bool} {c : Mask} {t f i : ℕ} (ok : Holds a c) (state : Known a t f)
    (pos : sub c.1 (f ||| 2^i)=true) (neg : sub c.2 t=true) : a i=true := by
  rcases ok with ⟨j,hj,white⟩|⟨j,hj,black⟩
  · have bit := subset_bit pos hj
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at bit
    rcases bit with old|same
    · have := state.2 j old; simp_all
    · simpa [of_decide_eq_true same] using white
  · have := state.1 j (subset_bit neg hj); simp_all

theorem forced_neg {a : ℕ → Bool} {c : Mask} {t f i : ℕ} (ok : Holds a c) (state : Known a t f)
    (pos : sub c.1 f=true) (neg : sub c.2 (t ||| 2^i)=true) : a i=false := by
  rcases ok with ⟨j,hj,white⟩|⟨j,hj,black⟩
  · have := state.2 j (subset_bit pos hj); simp_all
  · have bit := subset_bit neg hj
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at bit
    rcases bit with old|same
    · have := state.1 j old; simp_all
    · simpa [of_decide_eq_true same] using black

theorem add_known {a : ℕ → Bool} {t f i : ℕ} (state : Known a t f) (h : a i=true) :
    Known a (t ||| 2^i) f := by
  refine ⟨?_,state.2⟩
  intro j bit
  rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at bit
  rcases bit with old|same
  · exact state.1 j old
  · simpa [of_decide_eq_true same] using h

theorem add_false {a : ℕ → Bool} {t f i : ℕ} (state : Known a t f) (h : a i=false) :
    Known a t (f ||| 2^i) := by
  refine ⟨state.1,?_⟩
  intro j bit
  rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at bit
  rcases bit with old|same
  · exact state.2 j old
  · simpa [of_decide_eq_true same] using h

theorem contradiction_of {a : ℕ → Bool} {c : Mask} {t f : ℕ} (ok : Holds a c)
    (state : Known a t f) (pos : sub c.1 f=true) (neg : sub c.2 t=true) : False := by
  rcases ok with ⟨j,hj,white⟩|⟨j,hj,black⟩
  · have := state.2 j (subset_bit pos hj); simp_all
  · have := state.1 j (subset_bit neg hj); simp_all

/-- Zero requests a conflict. The positive and negative unit codes for variable i are 2i+1 and 2i+2. -/
def chain (db : Array Mask) (t f : ℕ) : List Hint → Bool
  | [] => false
  | (index,literal)::rest =>
    if h : index<db.size then
      let c := db[index]
      if literal=0 then sub c.1 f && sub c.2 t
      else
        let bit := 2^((literal-1)/2)
        if literal%2=1 then sub c.1 (f ||| bit) && sub c.2 t && chain db (t ||| bit) f rest
        else sub c.1 f && sub c.2 (t ||| bit) && chain db t (f ||| bit) rest
    else false

theorem chain_sound {db : Array Mask} {a : ℕ → Bool} (valid : ∀ c ∈ db, Holds a c)
    {t f : ℕ} (state : Known a t f) {steps : List Hint} (checked : chain db t f steps=true) : False := by
  induction steps generalizing t f with
  | nil => simp [chain] at checked
  | cons step steps ih =>
    obtain ⟨ix,l⟩ := step
    by_cases inDb : ix<db.size
    · have ok := valid (db[ix]) (Array.getElem_mem inDb)
      simp only [chain,dif_pos inDb] at checked
      by_cases final : l=0
      · simp only [if_pos final,Bool.and_eq_true] at checked
        exact contradiction_of ok state checked.1 checked.2
      · simp only [if_neg final] at checked
        by_cases hi : l%2=1
        · simp only [if_pos hi,Bool.and_eq_true] at checked
          exact ih (add_known state (forced ok state checked.1.1 checked.1.2)) checked.2
        · simp only [if_neg hi,Bool.and_eq_true] at checked
          exact ih (add_false state (forced_neg ok state checked.1.1 checked.1.2)) checked.2
    · simp [chain,inDb] at checked

def verify (db : Array Mask) : List Record → Bool
  | [] => false
  | (c,steps)::rest => chain db c.2 c.1 steps &&
      (if c=(0,0) then true else verify (db.push c) rest)

theorem verify_sound {db : Array Mask} {trace : List Record} (checked : verify db trace=true)
    (a : ℕ → Bool) (inputs : ∀ c ∈ db, Holds a c) : False := by
  induction trace generalizing db with
  | nil => simp [verify] at checked
  | cons rec rest ih =>
    obtain ⟨c,steps⟩ := rec
    simp only [verify,Bool.and_eq_true] at checked
    have derived : Holds a c := by
      by_contra bad
      exact chain_sound inputs (start bad) checked.1
    by_cases last : c=(0,0)
    · subst c
      simp [Holds] at derived
    · exact ih (by simpa [last] using checked.2) (fun x hx => by
        rcases Array.mem_push.mp hx with old|rfl
        · exact inputs x old
        · exact derived)

end RigidityRup
