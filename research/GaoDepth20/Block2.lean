import research.CollatzNeighborPrefixes

namespace GaoFiniteCertificate
open CollatzNeighbors

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem entries_14 : treeCount 15 (20,4) (2,2) (20,4) = 3260 :=
  by decide +kernel

theorem entries_15 : treeCount 15 (20,3) (20,3) (20,3) = 32768 :=
  by decide +kernel

theorem entries_17 : treeCount 15 (40,4) (13,3) (40,4) = 17917 :=
  by decide +kernel

theorem entries_18 : treeCount 15 (242,5) (80,4) (242,5) = 17685 :=
  by decide +kernel

end GaoFiniteCertificate
