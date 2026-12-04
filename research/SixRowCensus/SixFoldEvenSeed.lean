import SixFoldEvenLayers

namespace SixFoldEvenSeed
open SixFoldTable SixFoldLayers SixFoldEvenLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed : agreement (level false 15) (level false 17) (level false 19) := by
  rw [level15,level17,level19]
  exact checked_sound (by decide +kernel)

end SixFoldEvenSeed
