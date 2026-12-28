# From the manuscript to Lean

The [manuscript](Binary43_book.pdf) and the Lean proof take different routes in a few places. The links below point to the closest formal arguments. The first number in each link is the chapter, the second is the line. Open [ReadingMap.html](ReadingMap.html) locally for the interactive version.

## I. The trace formula and local costs

| Section | Page | Lean entry points |
| --- | ---: | --- |
| 1. Three lists of words | 5 | [C04, 101](../BinaryMM/C04Rulings.lean#L101) `Nineteen.Start18`<br>[C30, 317](../BinaryMM/C30RaisingPlanes.lean#L317) `Eighteen.from_eighteen` |
| 2. The cost of four extra dimensions | 5 | [C23, 1272](../BinaryMM/C23Growth.lean#L1272) `Growth.common5`<br>[C29, 2936](../BinaryMM/C29ExtraRows.lean#L2936) `FrobeniusRows.six_extra`<br>[C29, 2931](../BinaryMM/C29ExtraRows.lean#L2931) `FrobeniusRows.eight_extra`<br>[C24, 3349](../BinaryMM/C24SquareGrowth.lean#L3349) `SquareGrowth.sq22`<br>[C23, 1813](../BinaryMM/C23Growth.lean#L1813) `Formal.cost26`<br>The general growth estimate is a paper result. Lean proves the instances needed for 43. |
| 3. The space off a plane | 11 | [C01, 577](../BinaryMM/C01Foundations.lean#L577) `Audit43.neighbours`<br>[C02, 212](../BinaryMM/C02Equality.lean#L212) `Twenty.to_square` |
| 4. Equality in the four-column bound | 12 | [C01, 1998](../BinaryMM/C01Foundations.lean#L1998) `Costing.shorten`<br>[C01, 1758](../BinaryMM/C01Foundations.lean#L1758) `Expansion.descent` |
| 5. How many positions can a subspace use? | 14 | [C02, 1335](../BinaryMM/C02Equality.lean#L1335) `Costing.local_pays`<br>[C02, 1368](../BinaryMM/C02Equality.lean#L1368) `Costing.support_cost` |

## II. From eighteen positions to twenty-one

| Section | Page | Lean entry points |
| --- | ---: | --- |
| 6. The equality lemma | 16 | [C02, 119](../BinaryMM/C02Equality.lean#L119) `Expansion.classify`<br>[C01, 1801](../BinaryMM/C01Foundations.lean#L1801) `Expansion.one_column` |
| 7. Preserving a test's image line | 17 | [C02, 119](../BinaryMM/C02Equality.lean#L119) `Expansion.classify` |
| 8. The witness of width two | 18 | [C02, 1152](../BinaryMM/C02Equality.lean#L1152) `Costing.flat_blocks`<br>[C02, 1210](../BinaryMM/C02Equality.lean#L1210) `Costing.restore_outputs` |
| 9. Completing the splitting lemma | 19 | [C02, 626](../BinaryMM/C02Equality.lean#L626) `Grid.protects`<br>[C02, 1258](../BinaryMM/C02Equality.lean#L1258) `Costing.splitting` |
| 10. A repeated label in the square | 20 | [C02, 1716](../BinaryMM/C02Equality.lean#L1716) `Twenty.on_double`<br>[C02, 1892](../BinaryMM/C02Equality.lean#L1892) `Twenty.distinct_square` |
| 11. At least four invertible matrices | 20 | [C03, 185](../BinaryMM/C03Square.lean#L185) `Square.regular`<br>[C03, 507](../BinaryMM/C03Square.lean#L507) `Square.full_parity` |
| 12. Six invertibles and eighteen labels | 22 | [C03, 887](../BinaryMM/C03Square.lean#L887) `Square.matrix_hits`<br>[C03, 1043](../BinaryMM/C03Square.lean#L1043) `Pattern.cells` |
| 13. A row of three rank-two matrices | 23 | [C03, 1195](../BinaryMM/C03Square.lean#L1195) `Square.all_twos`<br>[C03, 1639](../BinaryMM/C03Square.lean#L1639) `Square.guard_of_tight` |
| 14. Three image planes are impossible | 24 | [C03, 1427](../BinaryMM/C03Square.lean#L1427) `Pencil.no_triangle`<br>[C03, 1732](../BinaryMM/C03Square.lean#L1732) `Square.no_distinct` |
| 15. From planes to full rulings | 24 | [C01, 2593](../BinaryMM/C01Foundations.lean#L2593) `Binary.no_twenty_seven`<br>[C01, 2696](../BinaryMM/C01Foundations.lean#L2696) `Binary.planes_force_full` |
| 16. Nineteen positions and a local obstruction | 27 | [C04, 668](../BinaryMM/C04Rulings.lean#L668) `Nineteen.before_edge`<br>[C04, 314](../BinaryMM/C04Rulings.lean#L314) `Nineteen.contains_plane`<br>[C04, 797](../BinaryMM/C04Rulings.lean#L797) `Nineteen.no_low_image`<br>[C30, 23](../BinaryMM/C30RaisingPlanes.lean#L23) `Nineteen.six_off` |
| 17. The four-dimensional bound is automatic | 30 | [C05, 24](../BinaryMM/C05Twenty.lean#L24) `Nineteen.can_kill`<br>[C05, 83](../BinaryMM/C05Twenty.lean#L83) `Nineteen.retain_cost` |
| 18. Eighteen positions and the second plane | 32 | [C30, 188](../BinaryMM/C30RaisingPlanes.lean#L188) `Eighteen.upper_six`<br>[C05, 2769](../BinaryMM/C05Twenty.lean#L2769) `Eighteen.label_conflict`<br>[C05, 2912](../BinaryMM/C05Twenty.lean#L2912) `Eighteen.thin_eighteen`<br>[C05, 3098](../BinaryMM/C05Twenty.lean#L3098) `Eighteen.gap_code`<br>[C05, 3141](../BinaryMM/C05Twenty.lean#L3141) `Eighteen.no_second` |
| 19. Recovering the deleted positions | 34 | [C05, 2055](../BinaryMM/C05Twenty.lean#L2055) `Boundary.pivot_identity`<br>[C05, 2087](../BinaryMM/C05Twenty.lean#L2087) `Boundary.global_reduce` |
| 20. The eight positions missing a three-space | 35 | [C05, 934](../BinaryMM/C05Twenty.lean#L934) `Boundary.coordinates`<br>[C05, 1185](../BinaryMM/C05Twenty.lean#L1185) `Boundary.no_rectangle` |
| 21. A space determined by its values | 36 | [C05, 1529](../BinaryMM/C05Twenty.lean#L1529) `Groups.tight`<br>[C05, 1649](../BinaryMM/C05Twenty.lean#L1649) `Groups.reflective` |
| 22. Returning to the original twenty positions | 38 | [C05, 1915](../BinaryMM/C05Twenty.lean#L1915) `Groups.relation`<br>[C05, 1782](../BinaryMM/C05Twenty.lean#L1782) `Boundary.sum_rates` |

## III. Unconditional support bounds

| Section | Page | Lean entry points |
| --- | ---: | --- |
| 23. The first unconditional support bounds | 40 | [C24, 3366](../BinaryMM/C24SquareGrowth.lean#L3366) `SquareGrowth.full_rulings`<br>[C24, 2932](../BinaryMM/C24SquareGrowth.lean#L2932) `Weak.supports` |
| 24. Nine dimensions on a short support | 41 | [C24, 3248](../BinaryMM/C24SquareGrowth.lean#L3248) `Weak.nine27`<br>[C24, 3388](../BinaryMM/C24SquareGrowth.lean#L3388) `WideGrowth.supports27` |
| 25. Ruling triples need seventeen positions | 42 | [C25, 938](../BinaryMM/C25Initial.lean#L938) `Weak.no_fifteen`<br>[C24, 2798](../BinaryMM/C24SquareGrowth.lean#L2798) `Weak.no_sixteen`<br>[C25, 1045](../BinaryMM/C25Initial.lean#L1045) `WideGrowth.rules`<br>[C25, 1048](../BinaryMM/C25Initial.lean#L1048) `WideGrowth.block_table` |
| 26. The two short rulings | 45 | [C01, 577](../BinaryMM/C01Foundations.lean#L577) `Audit43.neighbours`<br>[C28, 1016](../BinaryMM/C28ShortPlanes.lean#L1016) `BroadGrowth.broad30`<br>[C28, 1020](../BinaryMM/C28ShortPlanes.lean#L1020) `BroadGrowth.broad32` |
| 27. Eight dimensions in a three by three square | 48 | [C29, 1250](../BinaryMM/C29ExtraRows.lean#L1250) `SquarePrice.square24` |
| 28. Splitting at seventeen and twenty-two | 49 | [C29, 2272](../BinaryMM/C29ExtraRows.lean#L2272) `Advance.triples18`<br>[C29, 2429](../BinaryMM/C29ExtraRows.lean#L2429) `FullSupport.split22`<br>[C31, 174](../BinaryMM/C31Full.lean#L174) `FullSupport.full23` |
| 29. What a projected word can miss | 51 | [C23, 1961](../BinaryMM/C23Growth.lean#L1961) `Early.flipped_rate` |
| 30. A binary word from nine positions | 53 | [C25, 1298](../BinaryMM/C25Initial.lean#L1298) `Growth.growth6`<br>[C28, 1772](../BinaryMM/C28ShortPlanes.lean#L1772) `Puncture.length33`<br>[C29, 2286](../BinaryMM/C29ExtraRows.lean#L2286) `Advance.small_plane` |
| 31. A full ruling needs twenty-four positions | 54 | [C31, 1686](../BinaryMM/C31Full.lean#L1686) `NextFull.full24` |

## IV. Small planes and the first flag bounds

| Section | Page | Lean entry points |
| --- | ---: | --- |
| 32. Four dimensions inside the full neighbour | 56 | [C31, 2338](../BinaryMM/C31Full.lean#L2338) `ShortFour.four23`<br>[C31, 2388](../BinaryMM/C31Full.lean#L2388) `ShortFour.higher21` |
| 33. The next dimension in the full neighbour | 58 | [C33, 1542](../BinaryMM/C33BlockCases.lean#L1542) `FullFive.five27`<br>[C33, 203](../BinaryMM/C33BlockCases.lean#L203) `Change.compressed` |
| 34. Ruling triples through twenty | 60 | [C31, 3640](../BinaryMM/C31Full.lean#L3640) `Setting.triples19`<br>[C31, 4201](../BinaryMM/C31Full.lean#L4201) `Setting.lower20` |
| 35. Two short arguments at 27 | 63 | [C33, 3161](../BinaryMM/C33BlockCases.lean#L3161) `TableProof.post27` |
| 36. The full neighbour must use all 34 positions | 65 | [C34, 887](../BinaryMM/C34Flags.lean#L887) `FullThirtyThree.length34` |
| 37. Improved bounds in every plane block | 67 | [C33, 3405](../BinaryMM/C33BlockCases.lean#L3405) `Data.table`<br>[C32, 3408](../BinaryMM/C32BlockTable.lean#L3408) `Across.push` |
| 38. The rank-two threshold at eight | 68 | [C34, 1822](../BinaryMM/C34Flags.lean#L1822) `EightCase.rank_test`<br>[C34, 1831](../BinaryMM/C34Flags.lean#L1831) `EightCase.split` |
| 39. The three rows on 34 positions | 70 | [C35, 1405](../BinaryMM/C35Messages.lean#L1405) `EightCase.data`<br>[C35, 1975](../BinaryMM/C35Messages.lean#L1975) `Rows.impossible` |
| 40. Why a four-point entry is impossible | 70 | [C35, 645](../BinaryMM/C35Messages.lean#L645) `Rows.not_four` |
| 41. Charging distinct messages | 72 | [C35, 2506](../BinaryMM/C35Messages.lean#L2506) `Incident.charged` |
| 42. The final count | 73 | [C35, 2532](../BinaryMM/C35Messages.lean#L2532) `Incident.impossible`<br>[C35, 2553](../BinaryMM/C35Messages.lean#L2553) `Ready.plane10` |
| 43. From thirteen to fifteen | 74 | [C36, 2156](../BinaryMM/C36Cuts.lean#L2156) `Strong.lower15` |

## V. Ten, eleven and twelve positions

| Section | Page | Lean entry points |
| --- | ---: | --- |
| 44. Six and seven dimensions with six pivots | 80 | [C37, 70](../BinaryMM/C37TenSupport.lean#L70) `Ready.min_six`<br>[C37, 270](../BinaryMM/C37TenSupport.lean#L270) `Ready.min_seven` |
| 45. Seven dimensions opposite ten or eleven positions | 81 | [C37, 811](../BinaryMM/C37TenSupport.lean#L811) `SevenCase.distance`<br>[C37, 1197](../BinaryMM/C37TenSupport.lean#L1197) `SevenCase.five27` |
| 46. How much can two checks leave? | 83 | [C37, 1729](../BinaryMM/C37TenSupport.lean#L1729) `Checks.tail` |
| 47. The rank-two threshold at ten | 85 | [C37, 1955](../BinaryMM/C37TenSupport.lean#L1955) `TenCase.joint_cap` |
| 48. Distance nine at twelve | 86 | [C38, 2265](../BinaryMM/C38Shortening.lean#L2265) `TwelveCase.distance` |
| 49. Eleven positions are impossible | 89 | [C38, 3896](../BinaryMM/C38Shortening.lean#L3896) `Ready.no_eleven` |
| 50. Excluding ten positions | 92 | [C39, 4285](../BinaryMM/C39TenCases.lean#L4285) `Ready.plane11`<br>[C40, 29](../BinaryMM/C40Twelve.lean#L29) `Ready.planes12` |
| 51. Five dimensions need twenty-eight at twelve | 97 | [C40, 1958](../BinaryMM/C40Twelve.lean#L1958) `TwelveCase.need28` |
| 52. The unused positions at twelve | 100 | [C42, 2260](../BinaryMM/C42LastFlag.lean#L2260) `Wing.run_high`<br>[C42, 2500](../BinaryMM/C42LastFlag.lean#L2500) `Wing.no_twenty` |
| 53. The first two gains five and three | 103 | [C43, 440](../BinaryMM/C43LastCases.lean#L440) `Wing.overlap` |
| 54. The first two gains and the last one | 105 | [C43, 1608](../BinaryMM/C43LastCases.lean#L1608) `Wing.final_checks`<br>[C44, 526](../BinaryMM/C44Conclusion.lean#L526) `PlaneRise.no_twelve` |

## VI. The last short planes and triples

| Section | Page | Lean entry points |
| --- | ---: | --- |
| 55. A projection that preserves input rank | 109 | [C41, 109](../BinaryMM/C41LastPlanes.lean#L109) `Sixteen.support23`<br>[C41, 418](../BinaryMM/C41LastPlanes.lean#L418) `Sixteen.no_sixteen` |
| 56. The last ruling planes and triples | 111 | [C40, 2607](../BinaryMM/C40Twelve.lean#L2607) `Strong.lower16`<br>[C44, 48](../BinaryMM/C44Conclusion.lean#L48) `DualGain.no17`<br>[C44, 63](../BinaryMM/C44Conclusion.lean#L63) `DualGain.planes18`<br>[C44, 408](../BinaryMM/C44Conclusion.lean#L408) `DualGain.triples23` |
| 57. From two ruling bounds to the block estimates | 114 | [C33, 3395](../BinaryMM/C33BlockCases.lean#L3395) `TableProof.complete`<br>[C33, 3417](../BinaryMM/C33BlockCases.lean#L3417) `TableProof.starters`<br>[C33, 3459](../BinaryMM/C33BlockCases.lean#L3459) `Global.rank43_of_rulings`<br>Lean first excludes weights four and five. The manuscript treats weights four through seven together in §60. |

## VII. Short words and the last two planes

| Section | Page | Lean entry points |
| --- | ---: | --- |
| 58. Ruling planes on 21 and 22 positions | 120 | [C06, 32](../BinaryMM/C06TwentyOne.lean#L32) `TwentyOne.four_in_three`<br>[C27, 1672](../BinaryMM/C27ShortBlocks.lean#L1672) `Raise.only_twenty`<br>[C07, 317](../BinaryMM/C07TwentyTwo.lean#L317) `Border.not_three` |
| 59. Counting the unions of three supports | 121 | [C27, 1596](../BinaryMM/C27ShortBlocks.lean#L1596) `Raise.basis_cover`<br>[C27, 1828](../BinaryMM/C27ShortBlocks.lean#L1828) `Raise.mixed`<br>[C27, 1981](../BinaryMM/C27ShortBlocks.lean#L1981) `Raise.plane_both`<br>[C07, 376](../BinaryMM/C07TwentyTwo.lean#L376) `TwentyTwo.row22` |
| 60. No nonzero word has weight below eight | 123 | [C27, 1201](../BinaryMM/C27ShortBlocks.lean#L1201) `Early.six_from_four`<br>[C27, 1981](../BinaryMM/C27ShortBlocks.lean#L1981) `Raise.plane_both`<br>[C26, 3018](../BinaryMM/C26ShortWords.lean#L3018) `Early.eight_from_six`<br>[C27, 2001](../BinaryMM/C27ShortBlocks.lean#L2001) `Early.eight_from_table`<br>The order of the weight and support exclusions differs in the formal proof. |
| 61. The large neighbour at 22 has full width | 131 | [C07, 1963](../BinaryMM/C07TwentyTwo.lean#L1963) `Piece.coords`<br>[C07, 2192](../BinaryMM/C07TwentyTwo.lean#L2192) `Piece.fixed_test` |
| 62. Four dimensions and two checks | 131 | [C07, 568](../BinaryMM/C07TwentyTwo.lean#L568) `WideFour.three_bad`<br>[C07, 875](../BinaryMM/C07TwentyTwo.lean#L875) `Dark.impossible` |
| 63. Two restrictions on the original labels | 133 | [C07, 1304](../BinaryMM/C07TwentyTwo.lean#L1304) `Axes.equal`<br>[C07, 1376](../BinaryMM/C07TwentyTwo.lean#L1376) `Sheet.isolate` |
| 64. The count at full width | 134 | [C07, 1336](../BinaryMM/C07TwentyTwo.lean#L1336) `Sheet.tight_pair`<br>[C07, 1789](../BinaryMM/C07TwentyTwo.lean#L1789) `TwentyThree.sheet22` |

## VIII. A word of weight eight

| Section | Page | Lean entry points |
| --- | ---: | --- |
| 65. Rulings through a light test | 136 | [C30, 388](../BinaryMM/C30RaisingPlanes.lean#L388) `TwentyThree.shortest23` |
| 66. The two neighbours of a weight-eight test | 136 | [C08, 142](../BinaryMM/C08Light.lean#L142) `Setup.high`<br>[C08, 159](../BinaryMM/C08Light.lean#L159) `Setup.middle` |
| 67. At most eleven exceptions | 137 | [C08, 375](../BinaryMM/C08Light.lean#L375) `Setup.long_count` |
| 68. What the parity bit forces | 138 | [C08, 615](../BinaryMM/C08Light.lean#L615) `Quadratic.spectrum`<br>[C08, 714](../BinaryMM/C08Light.lean#L714) `Eight.paddedQuadratic` |
| 69. Four short transform rows | 139 | [C08, 1498](../BinaryMM/C08Light.lean#L1498) `Geo.single_formula`<br>[C08, 925](../BinaryMM/C08Light.lean#L925) `Setup.no_eleven` |
| 70. Counting the lifts | 141 | [C08, 1666](../BinaryMM/C08Light.lean#L1666) `Geo.Chart`<br>[C08, 1013](../BinaryMM/C08Light.lean#L1013) `Rect.entry` |
| 71. The equality forced on eight positions | 142 | [C08, 1132](../BinaryMM/C08Light.lean#L1132) `Eight.line_average`<br>[C08, 1268](../BinaryMM/C08Light.lean#L1268) `Setup.ten_each` |
| 72. Small subspaces of the ten-dimensional neighbour | 142 | [C08, 2941](../BinaryMM/C08Light.lean#L2941) `Setup.triple_count`<br>[C09, 230](../BinaryMM/C09EquationPlanes.lean#L230) `Geo.spread_bound` |
| 73. Testing a specified quadratic | 144 | [C09, 592](../BinaryMM/C09EquationPlanes.lean#L592) `Fixed.common_factor`<br>[C09, 672](../BinaryMM/C09EquationPlanes.lean#L672) `Fixed.necessary` |
| 74. The plane of equations | 144 | [C13, 1407](../BinaryMM/C13Ten.lean#L1407) `Coverage.frequency_all`<br>[C14, 3464](../BinaryMM/C14Charts.lean#L3464) `Coverage.force_atoms` |
| 75. Two ways to use the weights | 147 | [C09, 1046](../BinaryMM/C09EquationPlanes.lean#L1046) `Prices.force_bonus`<br>[C14, 2645](../BinaryMM/C14Charts.lean#L2645) `PriceList.table_valid` |
| 76. Averaging over a few shifts | 148 | [C14, 66](../BinaryMM/C14Charts.lean#L66) `Coverage.shift_check`<br>[C13, 1884](../BinaryMM/C13Ten.lean#L1884) `Coverage.abs_guard` |
| 77. The remaining spectra | 148 | [C09, 841](../BinaryMM/C09EquationPlanes.lean#L841) `Coverage.alternatives`<br>[C12, 2295](../BinaryMM/C12LastRow.lean#L2295) `Coverage.pair_support` |
| 78. The last column tests | 151 | [C15, 5750](../BinaryMM/C15Prices.lean#L5750) `Search.seven_checked`<br>[C15, 5759](../BinaryMM/C15Prices.lean#L5759) `Search.full_cover` |

## IX. Finishing eight and excluding nine

| Section | Page | Lean entry points |
| --- | ---: | --- |
| 79. A pair of invertible tests | 153 | [C11, 1424](../BinaryMM/C11Invertibles.lean#L1424) `InvPair.prescribed`<br>[C11, 1902](../BinaryMM/C11Invertibles.lean#L1902) `InvPair.profile` |
| 80. Counting disjoint invertibles | 154 | [C09, 1618](../BinaryMM/C09EquationPlanes.lean#L1618) `Block.count_pairs` |
| 81. The support of four and five dimensions | 156 | [C11, 917](../BinaryMM/C11Invertibles.lean#L917) `InvPair.four_space`<br>[C11, 1063](../BinaryMM/C11Invertibles.lean#L1063) `InvPair.five_space` |
| 82. Small sets of invertibles | 158 | [C11, 489](../BinaryMM/C11Invertibles.lean#L489) `InvPair.small`<br>[C11, 1902](../BinaryMM/C11Invertibles.lean#L1902) `InvPair.profile` |
| 83. Two counts for the same subspace | 159 | [C18, 1154](../BinaryMM/C18Seven.lean#L1154) `LocalData.loss_fourteen` |
| 84. Using the second moment | 161 | [C09, 1456](../BinaryMM/C09EquationPlanes.lean#L1456) `Block.of_bias`<br>[C09, 1493](../BinaryMM/C09EquationPlanes.lean#L1493) `Block.lower_to_limit` |
| 85. Pairing the fifteen directions | 162 | [C09, 1776](../BinaryMM/C09EquationPlanes.lean#L1776) `Block.least_direction` |
| 86. Excluding a full square | 163 | [C10, 3238](../BinaryMM/C10Rectangles.lean#L3238) `Model.exclude_three`<br>[C11, 2065](../BinaryMM/C11Invertibles.lean#L2065) `Model.no_square` |
| 87. The last type and its three rows | 165 | [C23, 1813](../BinaryMM/C23Growth.lean#L1813) `Formal.cost26`<br>[C22, 2897](../BinaryMM/C22SevenChecks.lean#L2897) `Rect.support33`<br>[C12, 207](../BinaryMM/C12LastRow.lean#L207) `RowEnd.count_rows`<br>[C12, 2200](../BinaryMM/C12LastRow.lean#L2200) `RowEnd.square_chart` |
| 88. Six hits from a single hit | 168 | [C12, 473](../BinaryMM/C12LastRow.lean#L473) `RowEnd.six_hits` |
| 89. A short sum of characters | 168 | [C12, 748](../BinaryMM/C12LastRow.lean#L748) `RowEnd.signal_out`<br>[C12, 870](../BinaryMM/C12LastRow.lean#L870) `RowEnd.mass_bound` |
| 90. No rank-one test has weight nine | 170 | [C16, 1344](../BinaryMM/C16Local.lean#L1344) `Light.skip_nine` |

## X. The last weights and the global count

| Section | Page | Lean entry points |
| --- | ---: | --- |
| 91. One argument for weights ten and eleven | 173 | [C16, 2177](../BinaryMM/C16Local.lean#L2177) `Later.eleven_points`<br>[C22, 3063](../BinaryMM/C22SevenChecks.lean#L3063) `NinePrice.raise_twelve_local` |
| 92. The last two blocks at ten and eleven | 176 | [C22, 2897](../BinaryMM/C22SevenChecks.lean#L2897) `Rect.support33`<br>[C22, 3063](../BinaryMM/C22SevenChecks.lean#L3063) `NinePrice.raise_twelve_local` |
| 93. Twelve and thirteen use the same weights | 176 | [C16, 3339](../BinaryMM/C16Local.lean#L3339) `Later.active_seven`<br>[C16, 3369](../BinaryMM/C16Local.lean#L3369) `Later.seven` |
| 94. Seven dimensions off a rank-one word | 178 | [C17, 6354](../BinaryMM/C17Weighted.lean#L6354) `ShortPair.two_exceptions`<br>[C19, 508](../BinaryMM/C19Covers.lean#L508) `Global.three_atoms` |
| 95. Seven dimensions inside a square | 183 | [C18, 3084](../BinaryMM/C18Seven.lean#L3084) `SquareLate.not_seventeen` |
| 96. One global count | 185 | [C17, 5947](../BinaryMM/C17Weighted.lean#L5947) `Global.local_s`<br>[C30, 566](../BinaryMM/C30RaisingPlanes.lean#L566) `Five.exclude`<br>Five Fourier inequalities give the final contradiction in Chapter 30. |
| 97. The lower bound of 43 | 188 | [C44, 535](../BinaryMM/C44Conclusion.lean#L535) `Binary.rank43`<br>[C44, 573](../BinaryMM/C44Conclusion.lean#L573) `Binary.matrix_multiplication`<br>[Root, 36](../BinaryMM.lean#L36) `BinaryMM.coefficient_bound` |
