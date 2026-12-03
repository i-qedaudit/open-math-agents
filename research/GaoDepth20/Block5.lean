import research.CollatzNeighborPrefixes

namespace GaoFiniteCertificate
open CollatzNeighbors

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem entries_38 : treeCount 15 (2,2) (1,2) (2,2) = 12450 :=
  by decide +kernel

theorem entries_39 : treeCount 15 (2,1) (17,3) (2,1) = 3053 :=
  by decide +kernel

theorem entries_41 : treeCount 15 (4,2) (10,3) (4,2) = 5540 :=
  by decide +kernel

theorem entries_42 : treeCount 15 (26,3) (71,4) (26,3) = 2990 :=
  by decide +kernel

end GaoFiniteCertificate
