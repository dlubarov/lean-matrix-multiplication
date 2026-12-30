import Binary425Exact.Adapted
import Binary425Exact.BinaryGrowth
import Binary425Exact.Bounds
import Binary425Exact.CommonPlane
import Binary425Exact.CrossRank
import Binary425Exact.CrossRows
import Binary425Exact.Cubic
import Binary425Exact.CubicWords
import Binary425Exact.Elimination
import Binary425Exact.Endpoint
import Binary425Exact.EqualRows
import Binary425Exact.FiniteReduction
import Binary425Exact.FirstProduct
import Binary425Exact.Generator
import Binary425Exact.LastDimension
import Binary425Exact.LiftRank
import Binary425Exact.Minimal
import Binary425Exact.Moments
import Binary425Exact.Multiplier
import Binary425Exact.NextProduct
import Binary425Exact.PolynomialLine
import Binary425Exact.Projection
import Binary425Exact.Reduction
import Binary425Exact.ResidualLine
import Binary425Exact.ResidualRank
import Binary425Exact.Ring425
import Binary425Exact.Small
import Binary425Exact.ThreeTargets
import Binary425Exact.Transfer
import Binary425Exact.TwoLabels
import Binary425Exact.Upper425

/-!
# The 4 × 2 by 2 × 5 product

`Ring425.matrix_multiplication` gives a signed 33-product formula over every ring.
`Binary425.matrix_multiplication` gives a lower bound of 32 over the two-element field.
`Binary425Exact.integer_bounds` puts both ranks between 32 and 33, and
`Binary425Exact.rank_eq_33_iff` identifies the remaining condition over the binary field.
`FiniteReduction425.exact_ranks` gives both ranks equal to 33 under the
three projection exclusions and `Shapes425.Excluded`. The four hypotheses
are finite. Their search replays and coverage arguments remain external.
-/
