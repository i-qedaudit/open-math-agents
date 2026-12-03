import research.PrimitiveThreeSquares.ClassNumbers
import Mathlib

/-! Explicit lower bounds on class numbers from distinct reduced primitive forms. -/

namespace ThreeSquareFormWitnesses
open ThreeSquareOrders

/-- The first coefficient and signed middle coefficient determine the last. -/
def unpack (D code : ℕ) : Form :=
  let a := code / 512
  let b : ℤ := (code % 512 : ℕ) - (256:ℤ)
  (a,b,(b.natAbs^2+D)/(4*a))

def valid (D : ℕ) (t : Form) : Bool := decide
  (0<t.1 ∧ t.1≤t.2.2 ∧ t.2.1.natAbs≤t.1 ∧
    ((t.2.1.natAbs=t.1 ∨ t.1=t.2.2) → 0≤t.2.1) ∧
    t.1.gcd (t.2.1.natAbs.gcd t.2.2)=1 ∧ t.2.1.natAbs^2+D=4*t.1*t.2.2)

theorem valid_iff (D : ℕ) (t : Form) : valid D t=true ↔ t∈reducedForms D := by
  simp only [valid,decide_eq_true_eq,reducedForms,Set.mem_ofPred_eq]

def enough (k D : ℕ) (codes : List ℕ) : Bool :=
  let forms := codes.map (unpack D)
  decide (k≤forms.length) && decide forms.Nodup && forms.all (valid D)

theorem enough_correct {k D : ℕ} {codes : List ℕ} (h : enough k D codes=true) :
    k≤classNumber D := by
  let forms := codes.map (unpack D)
  have hs : k≤forms.length ∧ forms.Nodup ∧ ∀ t∈forms,t∈reducedForms D := by
    simpa only [enough,forms,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,valid_iff,
      and_assoc] using h
  obtain ⟨small,nodup,all⟩ := hs
  have sub : (↑forms.toFinset : Set Form) ⊆ reducedForms D := by
    intro t ht
    exact all t (List.mem_toFinset.mp ht)
  have le := Set.ncard_le_ncard sub (forms_finite D)
  rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup nodup] at le
  exact small.trans le

def row (k n : ℕ) (codes : List ℕ) : Bool :=
  if n%4=1 ∨ n%4=2 then enough k (4*n) codes else true

def batch (k : ℕ) : ℕ → List (List ℕ) → Bool
  | _,[] => true
  | n,codes::rows => row k n codes && batch k (n+1) rows

theorem batch_correct {k : ℕ} (n : ℕ) (rows : List (List ℕ))
    (verified : batch k n rows=true) (m : ℕ) (lo : n ≤ m) (hi : m < n + rows.length)
    (res : m%4=1 ∨ m%4=2) : k≤classNumber (4*m) := by
  induction rows generalizing n with
  | nil => simp at hi; omega
  | cons codes rows ih =>
    obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp verified
    by_cases same : m=n
    · subst m
      simp only [row,if_pos res] at first
      exact enough_correct first
    · apply ih (n+1) later (by omega)
      simp only [List.length_cons] at hi
      omega

theorem join_bounds {P : ℕ → Prop} {lo mid hi : ℕ}
    (left : ∀ n, lo ≤ n → n ≤ mid → P n) (right : ∀ n, mid+1 ≤ n → n ≤ hi → P n) :
    ∀ n, lo ≤ n → n ≤ hi → P n := by
  intro n a b
  by_cases h : n ≤ mid
  · exact left n a h
  · exact right n (by omega) b

end ThreeSquareFormWitnesses
