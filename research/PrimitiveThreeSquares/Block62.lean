import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_14896_14927 : census 14896 14927=0 :=
  certify 14896 14927 122 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14928_14959 : census 14928 14959=0 :=
  certify 14928 14959 122 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14960_14991 : census 14960 14991=0 :=
  certify 14960 14991 122 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14992_15023 : census 14992 15023=0 :=
  certify 14992 15023 122 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
