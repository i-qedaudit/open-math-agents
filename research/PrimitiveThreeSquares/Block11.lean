import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_6832_6895 : census 6832 6895=0 :=
  certify 6832 6895 83 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_6896_6959 : census 6896 6959=0 :=
  certify 6896 6959 83 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_6960_7023 : census 6960 7023=0 :=
  certify 6960 7023 83 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_7024_7087 : census 7024 7087=0 :=
  certify 7024 7087 84 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
