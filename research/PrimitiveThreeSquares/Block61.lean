import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_14768_14799 : census 14768 14799=0 :=
  certify 14768 14799 121 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14800_14831 : census 14800 14831=0 :=
  certify 14800 14831 121 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14832_14863 : census 14832 14863=0 :=
  certify 14832 14863 121 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14864_14895 : census 14864 14895=0 :=
  certify 14864 14895 122 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
