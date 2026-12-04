import SixFoldOddLayers

namespace SixFoldOddSeed
open SixFoldTable SixFoldLayers SixFoldOddLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed : agreement (level true 10) (level true 12) (level true 14) := by
  rw [level10,level12,level14]
  exact checked_sound (by decide +kernel)

end SixFoldOddSeed
