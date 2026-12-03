import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_12080_12111 : census 12080 12111=0 :=
  certify 12080 12111 110 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12112_12143 : census 12112 12143=0 :=
  certify 12112 12143 110 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12144_12175 : census 12144 12175=0 :=
  certify 12144 12175 110 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12176_12207 : census 12176 12207=0 :=
  certify 12176 12207 110 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
