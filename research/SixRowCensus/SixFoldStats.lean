import Mathlib

/-! Highest path score and the histogram of black-square pairs among paths with that score. -/
namespace SixFoldStats

abbrev Histogram := List ℕ
abbrev Result := Option (ℕ × Histogram)

def coefficient (p : Histogram) (j : ℕ) := p[j]?.getD 0

def add : Histogram → Histogram → Histogram
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: add p q

def pad (b : ℕ) (p : Histogram) := List.replicate b 0 ++ p

def merge : Result → Result → Result
  | none, v => v
  | v, none => v
  | some (a,p), some (b,q) =>
      if a<b then some (b,q) else if b<a then some (a,p) else some (a,add p q)

def travel (g b : ℕ) : Result → Result
  | none => none
  | some (a,p) => some (g+a,pad b p)

def weight : Result → ℕ → ℕ
  | none, _ => 0
  | some (_,p), j => coefficient p j

def height : Result → ℕ
  | none => 0
  | some (a,_) => a+1

theorem coefficient_add (p q : Histogram) (j : ℕ) :
    coefficient (add p q) j=coefficient p j+coefficient q j := by
  induction p generalizing q j with
  | nil => simp [add,coefficient]
  | cons a p ih =>
    cases q with
    | nil => simp [add,coefficient]
    | cons b q => cases j with
      | zero => rfl
      | succ j => exact ih q j

theorem coefficient_pad (b : ℕ) (p : Histogram) (j : ℕ) :
    coefficient (pad b p) j=if j<b then 0 else coefficient p (j-b) := by
  induction b generalizing j with
  | zero => simp [pad]
  | succ b ih =>
    cases j with
    | zero => simp [pad,List.replicate_succ,coefficient]
    | succ j =>
      change coefficient (pad b p) j=_
      simpa using ih j

theorem pad_comm (a b : ℕ) (p : Histogram) : pad a (pad b p)=pad b (pad a p) := by
  simp only [pad,←List.append_assoc,←List.replicate_add,Nat.add_comm a b]

/-- Three consecutive terms of one parity. Four extra board columns increase the
total score by ten and translate the black-square-pair histogram by three. -/
inductive Aligned : Result → Result → Result → Prop
  | empty : Aligned none none none
  | paths (a : ℕ) {p q r : Histogram}
      (line : ∀ j, coefficient (pad 6 p) j+coefficient r j=2*coefficient (pad 3 q) j) :
      Aligned (some (a,p)) (some (a+10,q)) (some (a+20,r))

theorem travel_aligned (g b : ℕ) {x y z : Result} (h : Aligned x y z) :
    Aligned (travel g b x) (travel g b y) (travel g b z) := by
  cases h with
  | empty => exact .empty
  | @paths a p q r line =>
    simp only [travel,←Nat.add_assoc]
    apply Aligned.paths
    intro j
    rw [pad_comm 6 b p,pad_comm 3 b q]
    simp only [coefficient_pad b]
    split_ifs with small
    · simp
    · exact line (j-b)

theorem merge_aligned {x y z u v w : Result} (h : Aligned x y z) (k : Aligned u v w) :
    Aligned (merge x u) (merge y v) (merge z w) := by
  cases h with
  | empty => simpa [merge] using k
  | @paths a p q r line =>
    cases k with
    | empty => exact .paths _ line
    | @paths b P Q R other =>
      rcases lt_trichotomy a b with ab|rfl|ba
      · simp only [merge,if_pos ab,if_pos (show a+10<b+10 by omega),if_pos (show a+20<b+20 by omega)]
        exact .paths _ other
      · simp only [merge,lt_self_iff_false,if_false]
        apply Aligned.paths
        intro j
        have h₁ := line j
        have h₂ := other j
        simp only [coefficient_pad,coefficient_add] at *
        split_ifs at * <;> omega
      · simp only [merge,if_neg (by omega : ¬a<b),if_pos ba,
          if_neg (by omega : ¬a+10<b+10),if_pos (by omega : b+10<a+10),
          if_neg (by omega : ¬a+20<b+20),if_pos (by omega : b+20<a+20)]
        exact .paths _ line

def certifies : Result → Result → Result → Bool
  | none, none, none => true
  | some (a,p), some (b,q), some (c,r) =>
    b==a+10 && c==a+20 && add (pad 6 p) r==add (pad 3 q) (pad 3 q)
  | _, _, _ => false

theorem certifies_sound {x y z : Result} (h : certifies x y z=true) : Aligned x y z := by
  cases x with
  | none => cases y <;> cases z <;> simp [certifies] at h; exact .empty
  | some x =>
    obtain ⟨a,p⟩ := x
    cases y with
    | none => cases z <;> simp [certifies] at h
    | some y =>
      obtain ⟨b,q⟩ := y
      cases z with
      | none => simp [certifies] at h
      | some z =>
        obtain ⟨c,r⟩ := z
        obtain ⟨⟨rfl,rfl⟩,eq⟩ := (show (b=a+10 ∧ c=a+20) ∧ _ from by simpa [certifies] using h)
        apply Aligned.paths
        intro j
        simpa [coefficient_add,two_mul] using congrArg (fun l => coefficient l j) eq

end SixFoldStats
