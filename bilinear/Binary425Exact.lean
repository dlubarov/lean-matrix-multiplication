import Binary425Exact.Adapted
import Binary425Exact.BinaryGrowth
import Binary425Exact.Bounds
import Binary425Exact.CanonicalCuts
import Binary425Exact.ColorPoints
import Binary425Exact.ColorReduction
import Binary425Exact.CommonPlane
import Binary425Exact.Coverage
import Binary425Exact.CrossRank
import Binary425Exact.CrossRows
import Binary425Exact.Cubic
import Binary425Exact.CubicWords
import Binary425Exact.CutReuse
import Binary425Exact.CutSearch
import Binary425Exact.Elimination
import Binary425Exact.Endpoint
import Binary425Exact.EqualRows
import Binary425Exact.Exceptional
import Binary425Exact.FinalSearch
import Binary425Exact.FiniteReduction
import Binary425Exact.FirstProduct
import Binary425Exact.ForcedSupport
import Binary425Exact.FortyOrbit
import Binary425Exact.FortyReduction
import Binary425Exact.FortyTriples
import Binary425Exact.FortyZero
import Binary425Exact.Generator
import Binary425Exact.LastDimension
import Binary425Exact.LiftRank
import Binary425Exact.Minimal
import Binary425Exact.MinimumShape
import Binary425Exact.Moments
import Binary425Exact.Multiplier
import Binary425Exact.NextProduct
import Binary425Exact.NoEight
import Binary425Exact.OrbitReduction
import Binary425Exact.Ordinary
import Binary425Exact.Packing
import Binary425Exact.PlaneLow
import Binary425Exact.PlaneRemaining
import Binary425Exact.PlaneSeeds
import Binary425Exact.PlaneShort
import Binary425Exact.PolynomialLine
import Binary425Exact.ProductCounts
import Binary425Exact.ProductSpan
import Binary425Exact.Projection
import Binary425Exact.ProjectionBound
import Binary425Exact.Reduction
import Binary425Exact.ResidualLine
import Binary425Exact.ResidualRank
import Binary425Exact.Restricted
import Binary425Exact.Ring425
import Binary425Exact.SeparatorReduction
import Binary425Exact.Small
import Binary425Exact.Support
import Binary425Exact.SupportBits
import Binary425Exact.ThreeTargets
import Binary425Exact.Transfer
import Binary425Exact.TwentySupport
import Binary425Exact.TwoLabels
import Binary425Exact.Upper425

/-!
# The 4 × 2 by 2 × 5 product

`Ring425.matrix_multiplication` gives a signed 33-product formula over every ring.
`Binary425.matrix_multiplication` gives a lower bound of 32 over the two-element field.
`Binary425Exact.integer_bounds` puts both ranks between 32 and 33, and
`Binary425Exact.rank_eq_33_iff` identifies the remaining condition over the binary field.
`PlanePairs425.noEight` excludes eight independent crosses.
`Projection425.projection_bounds` gives joint dimension at least 13.
`Binary425Exact.rank_eq_32_iff_narrow` restricts the remaining search to
complete spaces of dimension 12 with sum of projection dimensions at most 14.
`Color425.four` gives dimension at least four for each projection.
`Binary425Exact.rank_eq_32_iff_cases` reduces the remaining question to
the three ordered triples (4,4,5), (4,4,6) and (4,5,5).
`Binary425Exact.rank_eq_33_iff_forms` reduces these to six choices for
the first projection per triple. `Color425.Frame.four_points` describes
all the nonzero simple matrices in each of the six.
`Binary425Exact.exact_ranks` proves both equalities at 33 under the
two remaining projection exclusions. Lean checks the 24 ordinary cubic
systems unconditionally and the exceptional system under those two hypotheses.
-/
