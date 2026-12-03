import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_8112_8175 : census 8112 8175=0 :=
  certify 8112 8175 90 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_8176_8191 : census 8176 8191=0 :=
  certify 8176 8191 90 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_8192_8255 : census 8192 8255=0 :=
  certify 8192 8255 90 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_8256_8319 : census 8256 8319=0 :=
  certify 8256 8319 91 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
