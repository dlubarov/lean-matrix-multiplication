#!/usr/bin/env bash
# Audit Lean proofs and both 33-term witnesses, then replay the main statements
# in Nanoda. The long, external lower-bound searches have their own verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
case "$#:${1-}" in
  0:) bilinear/Binary425Exact/verify.sh --quick ;;
  1:--nanoda) lake build Binary425Exact ;;
  *) echo "usage: $0 [--nanoda]" >&2; exit 2 ;;
esac
modules=(BinaryMM Binary424 Binary425)
roots=(
  Audit43.Binary.matrix_multiplication
  BinaryMM.coefficient_bound
  Binary424.matrix_multiplication
  Binary425.matrix_multiplication
  Ring425.matrix_multiplication
  Upper425.matrix_multiplication
  Binary425Exact.integer_bounds
  Binary425Exact.rank_eq_33_iff
  Binary425Exact.integer_of_binary
  FiniteReduction425.rank_eq_33_iff
  FiniteReduction425.exact_ranks
  Catalog425.count
  Catalog425.distinct
  Coverage425.rank_eq_33_iff
  Coverage425.exact_ranks
  OrbitData425.count
  OrbitReduction425.rank_eq_33_iff
  OrbitReduction425.exact_ranks
  Separators425.count
  Separators425.distinct
  SeparatorReduction425.rank_eq_33_iff
  SeparatorReduction425.exact_ranks
  ProductCounts425.counts
  ProductCounts425.total
  ProductTest425.exact_list
  ProductSpan425.rank_eq_33_iff
  ProductSpan425.exact_ranks
  CutSearch425.rank_eq_33_iff
  CutSearch425.exact_ranks
  CutReuse425.doubling
  CutReuse425.lighter
  CanonicalCuts425.reachable_iff
  ColumnProjection425.kernel_bound
  ColumnProjection425.fifth_bound
  FifthColumn425.pure_bound
  FifthBasis425.required
  FinalSearch425.rank_eq_33_iff
  FinalSearch425.exact_ranks
  FortyReduction425.reduce
  FortyReduction425.Witness.two
  FortyOrbit425.covered
  FortyOrbit425.iff_catalog
  FortyOrbit425.rank_eq_33_iff
  FortyOrbit425.exact_ranks
  FortyTriples425.eleven
  FortyTriples425.representative
  FortyTriples425.rank_eq_33_iff
  FortyTriples425.exact_ranks
  FortySection425.choose_section
  FortySolo425.count
  FortyCharge425.rank_le
  FortyParity425.zero
  FortyZero425.exclude
  FortyZero425.rank_eq_33_iff
  FortyZero425.exact_ranks
  LineRecover425.recover
  LineBudget425.at_most_one
  LineEnum425.checked
  LineMinimum425.reduce
  LineLast425.exclude
  Exceptional425.fifth
  Exceptional425.rank_eq_33_iff
  Exceptional425.exact_ranks
  SupportRank425.rank
  Support425.excluded
  Support425.rank_eq_33_iff
  Support425.exact_ranks
  SupportTree425.force
  ForcedSupport425.excluded
  ForcedSupport425.rank_eq_33_iff
  ForcedSupport425.exact_ranks
  SupportAction425.transport
  Support425.Case1.lower
  Support425.Case4.lower
  TwentySupport425.remaining_iff
  TwentySupport425.rank_eq_33_iff
  TwentySupport425.exact_ranks
  Restricted425.sizes
  Restricted425.remaining_iff
  SupportDecode425.step
  Support425.Case4.Extended.moves_forced
  Ordinary425.first
  Ordinary425.fourth
  Ordinary425.excluded
  Ordinary425.restricted
  Ordinary425.ordinary
  Ordinary425.systems
  Ordinary425.exact_ranks
  Rectangles425.noEight_iff
  Rectangles425.good_iff
  PlanePairs425.noEight_iff
  PlanePairs425.transport
  PlanePairs425.cover
  PlanePairs425.seeds_iff
  PlanePairs425.basis_bound
  PlanePairs425.Extra.hit
  PlanePairs425.quick_sound
  PlanePairs425.twice_sound
  PlanePairs425.excluded
  PlanePairs425.remaining_iff
  PlanePairs425.span_bound
  PlanePairs425.Extra.hit_core
  PlanePairs425.Extra.pattern
  PlanePairs425.patternCheck_sound
  PlanePairs425.branchCheck_sound
  PlanePairs425.exclude_fifteen
  PlanePairs425.low_iff
  PlanePairs425.Extra.equations
  PlanePairs425.Extra.active
  PlanePairs425.follow_sound
  PlanePairs425.pairTest_sound
  PlanePairs425.exclude_fourteen
  PlanePairs425.short_iff
  PlanePairs425.rank_send
  PlanePairs425.chosen_peak
  PlanePairs425.gain_sound
  PlanePairs425.Frame.check_sound
  PlanePairs425.Screen.sound
  PlanePairs425.cliques_cover
  PlanePairs425.PeakTest.sound
  PlanePairs425.excluded_maxima
  PlanePairs425.noEight
  Projection425.noEight
  Projection425.projection_bounds
  Projection425.nine
  Binary425Exact.exact_ranks
  Binary425Exact.rank_eq_33_iff_projections
  Binary425Exact.rank_eq_32_iff_narrow
  Color425.View.target_lower
  Color425.View.widths
  Color425.diagonal
  Color425.Three.impossible
  Color425.View.filled
  Color425.View.at_least_four
  Color425.four
  Color425.ExistsWith.sort
  Color425.cases_iff
  Binary425Exact.rank_eq_32_iff_cases
  Binary425Exact.rank_eq_33_iff_cases
  Binary425Exact.exact_of_cases
)
lake build "${modules[@]}"
lake env lean bilinear/Audit.lean
prefix="$(lean --print-prefix)"
lake env leanexport "${modules[@]}" Binary425Exact -- "${roots[@]}" |
  "$prefix/bin/nanoda_bin" bilinear/nanoda.json
