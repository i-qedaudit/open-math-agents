import Mathlib

/-! Octal Kaprekar iteration on integers, including the optional fixed-width convention. -/
namespace OctalWords

def fromDigits (ds : List ℕ) : ℕ := ds.foldl (fun n d => 8*n+d) 0

def digitLoop : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => if n=0 then [] else n%8 :: digitLoop k (n/8)

theorem digitLoop_eq (k n : ℕ) (h : n ≤ k) : digitLoop k n = Nat.digits 8 n := by
  induction k generalizing n with
  | zero => have : n=0 := by omega
            simp [this,digitLoop]
  | succ k ih =>
    by_cases hn : n=0
    · simp [hn,digitLoop]
    · rw [digitLoop,if_neg hn,Nat.digits_def' (by decide : 1<8) (Nat.pos_of_ne_zero hn)]
      congr 1
      exact ih _ (by have := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide : 1<8); omega)

def sortedStep (ds : List ℕ) : ℕ :=
  let a := (List.range 8).flatMap (fun i => List.replicate (ds.count i) i)
  fromDigits a.reverse - fromDigits a

def atWidth (w n : ℕ) : ℕ :=
  let ds := digitLoop n n
  sortedStep (ds ++ List.replicate (w-ds.length) 0)

def ordinary (n : ℕ) : ℕ := sortedStep (digitLoop n n)

/-- A return with no positive earlier return determines the least period. -/
theorem firstReturn (f : ℕ → ℕ) (x k : ℕ) (pos : 0<k) (ret : f^[k] x=x)
    (early : ∀ j : Fin k, 0<j.val → f^[j.val] x ≠ x) : Function.minimalPeriod f x = k := by
  have pt : Function.IsPeriodicPt f k x := ret
  apply Nat.le_antisymm (pt.minimalPeriod_le pos)
  by_contra! lt
  exact early ⟨_,lt⟩ (pt.minimalPeriod_pos pos) (Function.isPeriodicPt_minimalPeriod _ _)

/-- Octal 07, 61 and 43 give the width-two orbit omitted from the 2024 list. -/
theorem width_two_cycle :
    atWidth 2 7=49 ∧ atWidth 2 49=35 ∧ atWidth 2 35=7 := by decide +kernel

theorem width_two_three : Function.minimalPeriod (atWidth 2) 7=3 :=
  firstReturn _ _ _ (by decide) (by decide +kernel) (by decide +kernel)

theorem width_two_fixed : Function.minimalPeriod (atWidth 2) 21=1 :=
  firstReturn _ _ _ (by decide) (by decide +kernel) (by decide +kernel)

theorem losing_width : ordinary 7 = 0 := by decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem actual_ordinary_periods :
    Function.minimalPeriod ordinary 0 = 1 ∧
    Function.minimalPeriod ordinary 17892 = 2 ∧
    Function.minimalPeriod ordinary 1589 = 3 ∧
    Function.minimalPeriod ordinary 21483 = 4 ∧
    Function.minimalPeriod ordinary 1022 = 5 ∧
    Function.minimalPeriod ordinary 7034104602 = 6 ∧
    Function.minimalPeriod ordinary 1445787 = 7 ∧
    Function.minimalPeriod ordinary 467364965130 = 9 ∧
    Function.minimalPeriod ordinary 29921040357642 = 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    exact firstReturn _ _ _ (by decide) (by decide +kernel) (by decide +kernel)

end OctalWords
