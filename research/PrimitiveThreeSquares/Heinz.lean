import research.PrimitiveThreeSquares.ClassNumbers
import research.PrimitiveThreeSquares.InitialCount
import research.PrimitiveThreeSquares.Through16384

/-!
# Heinz's largest-term conjecture for OEIS A223734

The four propositions in the main theorem are standard number-theoretic
inputs: Gauss's primitive three-square formula, Euler's primitive two-square
formula, divisibility of an order class number by its genus number, and two
bounds from the Watkins–Klaise classification. Their statements and sources
are in the imported ClassNumbers file. The remaining deductions, the finite
enumeration, and the three representations of 4075 are checked by Lean.

The genus argument was previously used for the one-representation problem
A223732 in desk note 1051382 by @loisperrigon and in our reduction in
https://github.com/lefttosolve2/open-math-agents/pull/187689 . That
reduction gave h(-4n)≤8P. Keeping the power of two improves the bound
from 24 to 20 when P=3.

Write P for the number of sorted positive primitive triples. Write R and B
for the signed, ordered primitive three-square and two-square counts. For
n>3, the nonzero signed triples number R-3B. Whenever P=3 this difference
is positive and at most 144, since each positive triple gives at most six
permutations and eight choices of sign.

If n=3 mod 8 then B=0, so Gauss gives 24 h(-n)≤144. The largest absolute
order discriminant with class number at most six is 4075. For n=1 or 2
mod 4, Gauss gives R=12 h(-4n). When B=0, the class number is at most
12. Otherwise B=4g with g a power of two dividing h(-4n), hence
0<h(-4n)-g≤12. The positive difference is a multiple of g. Therefore
g≤8 and h(-4n)≤20. The largest absolute order discriminant with class
number at most twenty is 58843, giving n≤14710. All other residues have
R=0. The finite interval proof extends through 16384.
-/

namespace ThreeSquareHeinz
open ThreeSquareOrders ThreeSquareRanges OMA.S_oeis_a223734

theorem largest (gauss : GaussPrimitive) (euler : EulerBinary)
    (genera : GenusDivisibility) (table : OrderTable) :
    IsGreatest {n : ℕ | IsTerm n} 4075 := by
  refine ⟨endpoint_term,?_⟩
  intro n term
  have bound := cutoff gauss euler genera table term
  by_contra! above
  exact no_terms_through_16384 n above (by omega) term

theorem heinz (gauss : GaussPrimitive) (euler : EulerBinary)
    (genera : GenusDivisibility) (table : OrderTable) :
    type_of% @OMA.S_oeis_a223734.main := by
  exact ⟨endpoint_term,exactly_185_through_4075,(largest gauss euler genera table).2⟩

theorem sequence_cardinality (gauss : GaussPrimitive) (euler : EulerBinary)
    (genera : GenusDivisibility) (table : OrderTable) :
    {n : ℕ | IsTerm n}.ncard=185 := by
  have eq : {n : ℕ | IsTerm n}={n : ℕ | n≤4075 ∧ IsTerm n} := by
    ext n
    constructor
    · intro hn
      exact ⟨(largest gauss euler genera table).2 hn,hn⟩
    · exact fun h ↦ h.2
  rw [eq,exactly_185_through_4075]

end ThreeSquareHeinz
