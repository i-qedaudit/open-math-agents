import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_5100_5163 : census 5100 5163=0 :=
  certify 5100 5163 71 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_5164_5227 : census 5164 5227=0 :=
  certify 5164 5227 72 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_5228_5291 : census 5228 5291=0 :=
  certify 5228 5291 72 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_5292_5355 : census 5292 5355=0 :=
  certify 5292 5355 73 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
