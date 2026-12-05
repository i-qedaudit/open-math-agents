import Mathlib

/-! A binary node (a,b) represents U a D b. The list records the starting
heights of all down steps, in order. -/

namespace DyckStatistics
open BinaryTree
abbrev Tree := BinaryTree Unit

def falls : Tree → List ℕ
  | .nil => []
  | .node _ a b => (falls a).map (·+1) ++ [1] ++ falls b

theorem falls_length (a : Tree) : (falls a).length = a.numNodes := by
  induction a using BinaryTree.unitRecOn <;> simp_all [falls,BinaryTree.numNodes]
  omega

def oddSum (l : List ℕ) := (l.map (·%2)).sum
def exponent (j : ℕ) := j/2 + if j%2=0 then 1 else 0

theorem odd_append (l t : List ℕ) : oddSum (l++t) = oddSum l+oddSum t := by
  simp [oddSum,List.sum_append]

theorem sum_shift (l : List ℕ) : (l.map (·+1)).sum = l.sum+l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]; omega

theorem odd_shift (l : List ℕ) : oddSum (l.map (·+1))+oddSum l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (a+1)%2+oddSum (List.map (·+1) l)+(a%2+oddSum l) = l.length+1
    omega

theorem exponent_shift (j : ℕ) : 2*exponent (j+1) = j+3*(j%2) := by
  unfold exponent
  split <;> omega

theorem primitive_exponent (l : List ℕ) :
    2*(l.map (fun j => exponent (j+1))).sum = l.sum+3*oddSum l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change 2*(exponent (a+1)+(l.map (fun j => exponent (j+1))).sum) = a+l.sum+3*(a%2+oddSum l)
    have := exponent_shift a
    omega

theorem node_height (a b : Tree) :
    (falls (a △ b)).sum = 1+a.numNodes+(falls a).sum+(falls b).sum := by
  simp [falls,List.sum_append,falls_length]; omega

theorem node_odd (a b : Tree) :
    oddSum (falls (a △ b))+oddSum (falls a) = 1+a.numNodes+oddSum (falls b) := by
  rw [falls,odd_append,odd_append]
  have h := odd_shift (falls a)
  rw [falls_length] at h
  change _ + 1 + _ + _ = _
  omega

end DyckStatistics
