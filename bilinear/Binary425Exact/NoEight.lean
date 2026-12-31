import Binary425Exact.Planes.Peak10
import Binary425Exact.Planes.Peak11
import Binary425Exact.Planes.Peak12
import Binary425Exact.Planes.Peak13
import Binary425Exact.Planes.Peak14
import Binary425Exact.Planes.Peak15

/-!
# No eight independent crosses

The final 44 representatives are ruled out as maximum quadruples.
Every arrangement has a maximum quadruple, and the covering maps
preserve that condition. This discharges the first projection hypothesis.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
noncomputable section
namespace PlanePairs425
open Data Projection425

def lastMask : ℕ := 0x20000000000000000000000000000001000000010000002000000080000000000000000000000000000000000381c03045400000000000007000efe000000000004001c0f000000600000000000000000000000000000000000000040000000000025

theorem excluded_maxima : MarkedOut lastMask := by
  exact peak1_excluded.join (
    peak2_excluded.join (
    peak3_excluded.join (
    peak4_excluded.join (
    peak5_excluded.join (
    peak6_excluded.join (
    peak7_excluded.join (
    peak8_excluded.join (
    peak9_excluded.join (
    peak10_excluded.join (
    peak11_excluded.join (
    peak12_excluded.join (
    peak13_excluded.join (
    peak14_excluded.join (
    peak15_excluded))))))))))))))

theorem all_marked : shortList.all lastMask.testBit = true := by decide +kernel

theorem noEight : NoEight := noEight_of_marked excluded_maxima all_marked

end PlanePairs425
end
