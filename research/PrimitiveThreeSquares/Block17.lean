import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_8320_8383 : census 8320 8383=0 :=
  certify 8320 8383 91 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_8384_8447 : census 8384 8447=0 :=
  certify 8384 8447 91 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_8448_8511 : census 8448 8511=0 :=
  certify 8448 8511 92 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_8512_8575 : census 8512 8575=0 :=
  certify 8512 8575 92 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
