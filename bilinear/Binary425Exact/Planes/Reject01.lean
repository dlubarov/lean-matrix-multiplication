import Binary425Exact.PlaneBlock
import Binary425Exact.PlaneData

set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 16384
namespace PlanePairs425.Data

/-! Two explicit sums of corners rule out each of these 2 representatives. -/

def omit2_6 : ℕ :=
  0x1000808822002000b08822

theorem omit2_6_failed : reject level2 6 2 omit2_6 = true := by decide +kernel

end PlanePairs425.Data
