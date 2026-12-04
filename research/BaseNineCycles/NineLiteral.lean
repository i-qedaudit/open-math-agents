import NineOrbit

/-! Identify the first violating integer of the 35-digit base-nine example. -/
namespace NineLiteral
open LiftCore LiftBags LiftOrbit NineTable

/-- The ordinary integer written 87665432220888888888888876665432211 in base nine. -/
def n35 : ℕ := 2464472918782857477562011802418320

def digits35 : List ℕ := [1,1,2,2,3,4,5,6,6,6,7,8,8,8,8,8,8,8,8,8,8,8,8,8,0,2,2,2,3,4,5,6,6,7,8]

theorem expansion : Nat.digits 9 n35=digits35 := by
  have value : n35=Nat.ofDigits 9 digits35 := by decide
  rw [value]
  apply Nat.digits_ofDigits _ (by decide)
  · decide
  · intro _
    change 8 ≠ 0
    decide

theorem identifies : numeral 8 (fifth 1)=n35 := by
  let u : Word := [1,1,1,2,2,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,6,6,7,7,7,8]
  have ord : u.Pairwise (· ≤ ·) := by decide
  have cnt : bag u=fifth 1 := by decide
  rw [numeral,word,ordered_repr ord cnt]
  decide +kernel

end NineLiteral
