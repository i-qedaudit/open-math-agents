import research.CollatzNeighborPrefixes

namespace GaoFiniteCertificate
open CollatzNeighbors

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem entries_45 : treeCount 15 (1,1) (20,4) (1,1) = 366 :=
  by decide +kernel

theorem entries_46 : treeCount 15 (8,2) (20,3) (8,2) = 4009 :=
  by decide +kernel

theorem entries_48 : treeCount 15 (2,1) (40,4) (2,1) = 261 :=
  by decide +kernel

theorem entries_49 : treeCount 15 (1,0) (242,5) (1,0) = 51 :=
  by decide +kernel

end GaoFiniteCertificate
