import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_10160_10191 : census 10160 10191=0 :=
  certify 10160 10191 100 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10192_10223 : census 10192 10223=0 :=
  certify 10192 10223 101 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10224_10255 : census 10224 10255=0 :=
  certify 10224 10255 101 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10256_10287 : census 10256 10287=0 :=
  certify 10256 10287 101 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
