import OddFixedPrefix
import FixedCounter

/-! The histogram version of each cumulative range is its count in the ordinary digit expansion. -/
namespace CumulativeDigitView
open KaprekarDigits OddFixedFrame DyadicFixedNatural TwentyOneFixedInequality

theorem copies (B n j : ℕ) : count B n j=(Nat.digits (B+1) n).count j := by
  rw [count,hist,Multiset.coe_count]
  exact List.count_map_of_injective _ _ Nat.cast_injective j

private theorem at_zero (ds : List ℕ) :
    ds.countP (fun d => decide (d ≤ 0))=ds.count 0 := by
  induction ds with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.countP_cons,List.count_cons,decide_eq_true_eq,beq_iff_eq,ih]
    split_ifs <;> omega

private theorem low_next (ds : List ℕ) (i : ℕ) :
    ds.countP (fun d => decide (d ≤ i+1))=ds.countP (fun d => decide (d ≤ i))+ds.count (i+1) := by
  induction ds with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.countP_cons,List.count_cons,decide_eq_true_eq,beq_iff_eq,ih]
    split_ifs <;> omega

private theorem at_top {B : ℕ} (ds : List ℕ) (bd : ∀ d ∈ ds, d ≤ B) :
    ds.countP (fun d => decide (B ≤ d))=ds.count B := by
  induction ds with
  | nil => rfl
  | cons a xs ih =>
    have hi := bd a List.mem_cons_self
    have tail := ih (fun d hd => bd d (List.mem_cons_of_mem a hd))
    simp only [List.countP_cons,List.count_cons,decide_eq_true_eq,beq_iff_eq,tail]
    split_ifs <;> omega

private theorem high_next (ds : List ℕ) (i : ℕ) :
    ds.countP (fun d => decide (i ≤ d))=ds.countP (fun d => decide (i+1 ≤ d))+ds.count i := by
  induction ds with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.countP_cons,List.count_cons,decide_eq_true_eq,beq_iff_eq,ih]
    split_ifs <;> omega

theorem low_mass (B n i : ℕ) :
    prefixMass (count B n) i=(Nat.digits (B+1) n).countP (fun d => decide (d ≤ i)) := by
  induction i with
  | zero => rw [prefixMass,copies,at_zero]
  | succ i ih => rw [prefixMass,ih,copies,low_next]

theorem suffix {B : ℕ} (hb : 0 < B) (n h : ℕ) (lim : h ≤ B) :
    prefixMass (fun d => count B n (B-d)) h=(Nat.digits (B+1) n).countP (fun d => decide (B-h ≤ d)) := by
  induction h with
  | zero =>
    rw [prefixMass,Nat.sub_zero,copies,at_top]
    intro d hd
    exact Nat.le_of_lt_succ (Nat.digits_lt_base (by omega : 1 < B+1) hd)
  | succ h ih =>
    rw [prefixMass,ih (by omega),copies,high_next _ (B-(h+1)),show B-(h+1)+1=B-h by omega]

theorem inequality_iff {B : ℕ} (hb : 0 < B) (n : ℕ) :
    inequality B (count B n) ↔ FixedCounter.inequality (B+1) n := by
  constructor
  · intro ok i j sep eq
    apply ok i.val j.val sep (by omega)
    rw [low_mass,suffix hb n (B-j.val) (Nat.sub_le _ _),Nat.sub_sub_self (by omega : j.val ≤ B)]
    exact eq
  · intro ok i j sep hi eq
    apply ok ⟨i,by omega⟩ ⟨j,by omega⟩ sep
    rw [low_mass,suffix hb n (B-j) (Nat.sub_le _ _),Nat.sub_sub_self hi] at eq
    exact eq

end CumulativeDigitView
