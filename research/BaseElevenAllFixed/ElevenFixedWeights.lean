import KaprekarBoxCertificate

/-! Digit weights and nested shapes for the base-eleven fixed-point certificate. -/
namespace ElevenFixedWeights
open NestedKaprekarBands NestedKaprekarGeometry KaprekarBoxCertificate

def rows : Weights := [
  [1,1,1,1,1,0,-1,-1,-1,0,0],
  [0,0,-1,-1,-1,-1,0,0,0,0,0],
  [0,0,0,-1,-1,0,0,0,-1,-1,0],
  [0,-1,0,0,0,0,0,0,0,0,0],
  [0,0,-1,0,0,0,0,-1,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,-1],
  [-1,0,0,0,0,0,0,0,0,0,0],
  [0,0,-1,0,0,0,-1,0,0,-1,0],
  [0,0,0,0,-1,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,-1,0],
  [0,-1,0,1,1,0,-1,-1,-1,0,0],
  [0,0,0,0,0,0,0,-1,0,0,0],
  [0,0,0,0,0,1,0,0,0,0,0],
  [0,0,0,1,0,0,0,-1,0,0,0],
  [0,0,-1,-1,-1,0,0,0,1,0,0],
  [0,-1,0,-1,-1,-1,0,0,-1,0,0],
  [0,0,0,0,0,0,-1,0,0,0,0],
  [0,0,-1,0,0,0,0,0,0,0,0],
  [1,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,-1,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,1,1,1,1,0],
  [0,1,0,0,0,0,0,0,0,-1,0],
  [0,0,0,0,0,0,0,0,0,1,0],
  [0,0,0,0,1,0,0,0,0,0,0]]

def catalog : List Shape := [
  ([(0,10),(1,10),(1,9),(2,9),(2,8),(3,8),(3,7),(4,7),(4,6),(5,6)], some 5),
  ([(0,10),(1,10),(1,9),(2,9),(3,8),(3,7),(4,7),(5,6)], some 5),
  ([(0,10),(1,10),(1,9),(2,9),(3,8),(3,7),(4,7),(5,7),(5,6)], some 5),
  ([(1,8),(2,8),(3,7),(4,7),(4,6)], none),
  ([(1,8),(3,7),(4,7),(4,6)], none),
  ([(1,10),(2,9),(3,8),(5,7)], some 5),
  ([(3,7)], none)]

theorem catalog_ordered (s) (mem : s ∈ catalog) : s.1.Pairwise strict := by
  have tested : catalog.all (fun row => decide (row.1.Pairwise strict))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tested s mem)

end ElevenFixedWeights
