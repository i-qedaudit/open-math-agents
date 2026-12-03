import OMAStatements.S_oeis_a223734
import Mathlib

/-! Check explicit primitive three-square witnesses in a finite interval. -/

namespace ThreeSquareWitnesses
open OMA.S_oeis_a223734

abbrev T := ℕ × ℕ × ℕ

def unpack (n code : ℕ) : T :=
  let x := code/128
  let y := code%128
  (x,y,(n-x^2-y^2).sqrt)

def valid (n : ℕ) (t : T) : Bool := decide
  (0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧
   t.1^2+t.2.1^2+t.2.2^2=n ∧ t.1.gcd (t.2.1.gcd t.2.2)=1)

theorem valid_iff (n : ℕ) (t : T) : valid n t=true ↔ t ∈ reps n := by
  simp [valid,reps]

def enough (k n : ℕ) (codes : List ℕ) : Bool :=
  let ts := codes.map (unpack n)
  decide (k<ts.length) && decide ts.Nodup && ts.all (valid n)

theorem enough_correct {k n : ℕ} {codes : List ℕ} (h : enough k n codes=true) :
    (reps n).encard≠(k:ℕ∞) := by
  let ts := codes.map (unpack n)
  have hs : k<ts.length ∧ ts.Nodup ∧ ∀ t ∈ ts, t ∈ reps n := by
    simpa only [enough,ts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,valid_iff,
      and_assoc] using h
  obtain ⟨small,nodup,all⟩ := hs
  have sub : (↑ts.toFinset : Set T) ⊆ reps n := by
    intro t ht
    exact all t (List.mem_toFinset.mp ht)
  have bound := Set.encard_le_encard sub
  rw [Set.encard_coe_eq_coe_finsetCard,List.toFinset_card_of_nodup nodup] at bound
  intro eq
  rw [eq] at bound
  have := ENat.natCast_le_natCast.mp bound
  omega

/-- Standard obstructions: a sum of three primitive squares is neither
zero modulo four nor seven modulo eight. -/
theorem empty_of_residue {n : ℕ} (bad : n%4=0 ∨ n%8=7) : reps n=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y,z⟩ ⟨_,_,_,sum,coprime⟩
  rcases bad with four|eight
  · have table : ∀ a b c : Fin 4, (a.val^2+b.val^2+c.val^2)%4=0 →
        a.val%2=0 ∧ b.val%2=0 ∧ c.val%2=0 := by decide +kernel
    have e : ((x%4)^2+(y%4)^2+(z%4)^2)%4=0 := by
      simpa only [←sum,Nat.add_mod,Nat.pow_mod,Nat.mod_mod] using four
    obtain ⟨a,b,c⟩ := table ⟨x%4,Nat.mod_lt _ (by decide)⟩
      ⟨y%4,Nat.mod_lt _ (by decide)⟩ ⟨z%4,Nat.mod_lt _ (by decide)⟩ e
    have dx : 2∣x := Nat.dvd_of_mod_eq_zero (by simpa using a)
    have dy : 2∣y := Nat.dvd_of_mod_eq_zero (by simpa using b)
    have dz : 2∣z := Nat.dvd_of_mod_eq_zero (by simpa using c)
    have no : 2∣1 := by rw [←coprime]; exact Nat.dvd_gcd dx (Nat.dvd_gcd dy dz)
    norm_num at no
  · have table : ∀ a b c : Fin 8, (a.val^2+b.val^2+c.val^2)%8≠7 := by decide +kernel
    apply table ⟨x%8,Nat.mod_lt _ (by decide)⟩ ⟨y%8,Nat.mod_lt _ (by decide)⟩
      ⟨z%8,Nat.mod_lt _ (by decide)⟩
    simpa only [←sum,Nat.add_mod,Nat.pow_mod,Nat.mod_mod] using eight

def row (k n : ℕ) (codes : List ℕ) : Bool :=
  decide (n%4=0 ∨ n%8=7) || enough k n codes

theorem row_correct {k n : ℕ} (hk : 0<k) {codes : List ℕ} (h : row k n codes=true) :
    (reps n).encard≠(k:ℕ∞) := by
  rcases Bool.or_eq_true_iff.mp h with bad|good
  · rw [empty_of_residue (of_decide_eq_true bad),Set.encard_empty]
    exact (Nat.cast_ne_zero.mpr hk.ne').symm
  · exact enough_correct good

def batch (k : ℕ) : ℕ → List (List ℕ) → Bool
  | _,[] => true
  | n,codes::rows => row k n codes && batch k (n+1) rows

theorem batch_correct {k : ℕ} (hk : 0<k) (n : ℕ) (rows : List (List ℕ))
    (h : batch k n rows=true) (m : ℕ) (lo : n ≤ m) (hi : m < n + rows.length) :
    (reps m).encard≠(k:ℕ∞) := by
  induction rows generalizing n with
  | nil => simp at hi; omega
  | cons codes rows ih =>
    obtain ⟨this,later⟩ := Bool.and_eq_true_iff.mp h
    by_cases same : m=n
    · subst m; exact row_correct hk this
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

end ThreeSquareWitnesses
