import FixedTransport
import DyadicCycleCuts

/-! Symmetric weighted pairs and their motion during steps with one top core digit. -/
namespace DyadicSparseCore
open LiftCore LiftBags LiftFamily LiftTail FixedTransport

abbrev Weights := List (ℤ × ℕ)
def pair (B : ℕ) (d : ℤ) : Bag := {rep B d}+{rep B (-d)}

def atoms (B : ℕ) (q : ℤ) : Weights → Bag
  | [] => 0
  | (d,w)::xs => w • pair B (q*d)+atoms B q xs

def state (B : ℕ) (q : ℤ) (xs : Weights) := baseCounts B+atoms B q xs

theorem pair_neg (B : ℕ) (d : ℤ) : pair B (-d)=pair B d := by simp [pair,add_comm]
theorem pair_congr {B : ℕ} {a d : ℤ} (h : a ≡ d [ZMOD B]) : pair B a=pair B d := by
  simp only [pair,rep_congr h,rep_congr h.neg]

theorem pair_inside {B : ℕ} {d : ℤ} (lo : 1≤d) (hi : d<(B:ℤ)) :
    pair B d={d}+{(B:ℤ)-d} := by rw [pair,rep_same ⟨lo,hi.le⟩,rep_neg ⟨lo,hi⟩]

theorem pair_zero {B : ℕ} (hb : 0<B) : pair B 0={(B:ℤ)}+{(B:ℤ)} := by
  simp only [pair,neg_zero,rep_zero (by exact_mod_cast hb : (0:ℤ)<B)]

theorem pair_sym (B : ℕ) (d : ℤ) : (pair B d).map (negDigit B)=pair B d := by
  simp only [pair,Multiset.map_add,Multiset.map_singleton,negDigit,
    rep_congr (rep_mod B d).neg,rep_congr (rep_mod B (-d)).neg,neg_neg,add_comm]

theorem pair_move (B : ℕ) (d : ℤ) : (pair B d).map (move B)=pair B (2*d) := by
  have h (z : ℤ) : move B (rep B z)=rep B (-2*z) := rep_congr ((rep_mod B z).mul_left (-2))
  simp only [pair,Multiset.map_add,Multiset.map_singleton,h,neg_mul,mul_neg,neg_neg,add_comm]

theorem atoms_sym (B : ℕ) (q : ℤ) (xs : Weights) : (atoms B q xs).map (negDigit B)=atoms B q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [atoms,Multiset.map_add,Multiset.map_nsmul,pair_sym,ih]

theorem atoms_move (B : ℕ) (q : ℤ) (xs : Weights) : (atoms B q xs).map (move B)=atoms B (2*q) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [atoms,Multiset.map_add,Multiset.map_nsmul,pair_move,ih,mul_assoc]

theorem base_sym {B : ℕ} (hb : 0<B) : symmetric B (baseCounts B) := by
  have h := interior_sym hb
  change (bag (lower B)).map (negDigit B)=bag (lower B) at h
  simp only [symmetric,baseCounts,uniform,Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,h,neg_top hb]

theorem basal {B : ℕ} (hb : 0<B) (d : ℤ) :
    (baseCounts B).count d=(if 1≤d ∧ d<(B:ℤ) then 2 else 0)+(if d=(B:ℤ) then 1 else 0) := by
  have ct : (bag (lower B)).count d=if 1≤d ∧ d<(B:ℤ) then 1 else 0 := by
    by_cases yes : 1≤d ∧ d<(B:ℤ)
    · rw [if_pos yes,Multiset.coe_count]
      exact List.count_eq_one_of_mem ((labels_order 1 (B-1)).imp ne_of_lt) ((lower_mem hb _).mpr yes)
    · exact (Multiset.count_eq_zero_of_notMem (fun hd => yes ((lower_mem hb _).mp hd))).trans (if_neg yes).symm
  simp only [baseCounts,uniform,Multiset.count_add,Multiset.count_nsmul,ct,Multiset.count_singleton]
  split_ifs <;> omega

theorem state_sym {B : ℕ} (hb : 0<B) (q : ℤ) (xs : Weights) : symmetric B (state B q xs) := by
  change (baseCounts B+_).map _=baseCounts B+_
  rw [Multiset.map_add,(base_sym hb : (baseCounts B).map (negDigit B)=baseCounts B),atoms_sym]

theorem supported {B : ℕ} (hb : 0<B) (q : ℤ) (xs : Weights) :
    ∀ d∈atoms B q xs, 1≤d ∧ d≤(B:ℤ) := by
  induction xs with
  | nil => simp [atoms]
  | cons x xs ih =>
    intro d hd
    rcases Multiset.mem_add.mp hd with term|tail
    · rcases Multiset.mem_add.mp (Multiset.mem_nsmul.mp term).2 with a|a
      all_goals obtain rfl := Multiset.mem_singleton.mp a; exact rep_bound (by exact_mod_cast hb) _
    · exact ih d tail

theorem step {B : ℕ} (hb : 2≤B) (even : B%2=0) (q : ℤ) (xs : Weights)
    (miss : (B:ℤ)∉atoms B q xs) : ready B (state B q xs) ∧ advance B (state B q xs)=state B (2*q) xs := by
  have loc (d : ℤ) (hd : d∈atoms B q xs) : 1≤d ∧ d<(B:ℤ) := by
    have bd := supported (by omega) q xs d hd
    refine ⟨bd.1,lt_of_le_of_ne bd.2 ?_⟩
    exact fun e => miss (e ▸ hd)
  obtain ⟨r,h⟩ := tail_rule hb even loc (state_sym (by omega) q xs)
  exact ⟨r,h.trans (congrArg _ (atoms_move B q xs))⟩

theorem proper_unit {B : ℕ} (hb : 0<B) (q : ℤ) (xs : Weights) (miss : (B:ℤ)∉atoms B q xs) :
    LiftRegular.properCore B (state B q xs) := by
  have top : (state B q xs).count (B:ℤ)=1 := by simp only [state,Multiset.count_add,base_top hb,Multiset.count_eq_zero_of_notMem miss,Nat.add_zero]
  constructor
  · intro j lo hi
    by_cases same : j=B
    · subst j; omega
    · rw [state,Multiset.count_add,basal hb,if_pos ⟨by exact_mod_cast lo,by exact_mod_cast (lt_of_le_of_ne hi same)⟩]
      omega
  · intro d divs
    have h := divs B hb le_rfl
    rw [top] at h
    exact Nat.eq_one_of_dvd_one h

end DyadicSparseCore
