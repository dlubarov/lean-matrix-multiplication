import Binary425Exact.Products
import Binary425Exact.Separators

/-!
# Sizes of the lists consumed by the final searches

Check each list separately. The first system is the exceptional
fifth-column case. The remaining lists have at most 113 entries.
-/

set_option autoImplicit false
namespace ProductCounts425
open Truth425 Products425

def sizes := Separators425.residual.map fun z => (products z).length

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 8192 in
theorem counts : sizes =
    [925,110,77,76,112,97,66,98,78,71,54,62,78,77,67,48,78,51,49,78,99,68,113,67,113] := by
  -- Reduce one list at a time to limit memory during independent replays.
  iterate 25
    refine congrArg₂ List.cons ?_ ?_
    · decide +kernel
  rfl

theorem total : sizes.sum = 2812 := by rw [counts]; decide +kernel

end ProductCounts425
