import PoleCircle

/-! Exact Schur recursion for the degree-23 boundary polynomial. -/

namespace SchurCount

open ContourAlgebra

/-- Primitive coefficients after cancelling the constant term and dividing by z. -/
def deflate (p : Poly) (a b : ℤ) : Poly :=
  let q := (p.zipWith (fun x y => b*x-a*y) p.reverse).tail
  let g := q.foldl (fun d x => Nat.gcd d x.natAbs) 0
  q.map (fun x => x / (g : ℤ))

/-- A reversal replaces the count k by deg-k. A deflation adds one zero. -/
def count : ℕ → Poly → Option ℕ
  | 0, _ => none
  | _+1, [] => none
  | _+1, [a] => if a = 0 then none else some 0
  | fuel+1, p@(a :: _ :: _) =>
    let b := p.getLast!
    if a = 0 ∨ b = 0 ∨ a.natAbs = b.natAbs then none
    else if a.natAbs < b.natAbs then
      (count fuel (deflate p a b)).map (·+1)
    else (count fuel p.reverse).map (p.length-1-·)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem two_interior : count 50 PoleCircle.qFour = some 2 := by decide +kernel

theorem tail_gap :
    let r : ℚ := 18/25
    let g := (1-r^2)^2-2*r^9*(1+r^2)
    0 < g ∧ 1/g < 16 ∧ r^18/g < 1/25 ∧ 16/(r-69/100) < 600 ∧
      r/(1+r^2) = 450/949 ∧ (1+r^2)^2+r^3*(1+r^2) < 3 ∧
      1/(69/100)-r > 7/10 ∧ (2*(33+10/25)*3000+200 : ℚ) < 201000 := by norm_num

end SchurCount
