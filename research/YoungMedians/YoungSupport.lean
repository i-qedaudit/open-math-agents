import YoungWitnesses

/-! Finite support of the three-line incidence determinant. -/

namespace YoungSupport

open YoungWitnesses

abbrev Exponent := Fin 6 → ℤ

def negativeEnds (x y : Exponent) : List Exponent :=
  [-x, -y, -(y + coordinate 5)]

def positiveEnds (x y : Exponent) : List Exponent :=
  [x, y, y + coordinate 5]

def mixedEnds (x y : Exponent) : List Exponent :=
  [x-y, x-(y+coordinate 5), y-x, y+coordinate 5-x]

def block (a b c : List Exponent) : List Exponent :=
  a.flatMap fun u => b.flatMap fun v => c.map fun w => u+v+w

def terms : List Exponent :=
  let xs : Fin 3 → Exponent := ![0, coordinate 0, coordinate 1]
  let ys : Fin 3 → Exponent := ![coordinate 2, coordinate 3, coordinate 4]
  let part := fun (i j k : Fin 3) =>
    block (negativeEnds (xs i) (ys i)) (positiveEnds (xs j) (ys j)) (mixedEnds (xs k) (ys k))
  part 0 1 2 ++ part 0 2 1 ++ part 1 0 2 ++ part 1 2 0 ++ part 2 0 1 ++ part 2 1 0

def entries (v : Exponent) : List ℤ := [v 0,v 1,v 2,v 3,v 4,v 5]

def gramValue (v : Exponent) : ℤ :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let e := v 4
  let t := v 5
  a*(72*a+36*b+26*c+46*d+36*e) + b*(36*a+72*b+26*c+36*d+46*e) +
    c*(26*a+26*b+43*c+29*d+29*e-6*t) + d*(46*a+36*b+29*c+63*d+39*e-6*t) +
    e*(36*a+46*b+29*c+39*d+63*e-6*t) + t*(-6*c-6*d-6*e+12*t)

set_option maxRecDepth 40000 in
theorem expanded_length : terms.length = 216 := by decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem distinct_exponents : (terms.map entries).eraseDups.length = 144 := by decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem support_gram_bound : terms.all (fun v => decide (gramValue v ≤ 115)) = true := by decide

end YoungSupport
