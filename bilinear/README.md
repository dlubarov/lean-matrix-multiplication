# Bilinear rank over the two-element field

Every exact bilinear formula for multiplying two $4 \times 4$ matrices over
$\mathbb F_2$ needs **at least 43 products**. The proof also gives tools for
rectangular problems. The following lower bounds are fully formalized.

| Product | Lower bound | Lean theorem | Build command |
| --- | ---: | --- | --- |
| $4 \times 4$ by $4 \times 4$ | 43 | [Audit43.Binary.matrix_multiplication](BinaryMM/C44Conclusion.lean#L575) | `lake build BinaryMM` |
| $4 \times 2$ by $2 \times 5$ | 32 | [Binary425.matrix_multiplication](Binary425.lean#L1536) | `lake build Binary425` |
| $4 \times 2$ by $2 \times 4$ | 26 | [Binary424.matrix_multiplication](Binary424.lean#L1243) | `lake build Binary424` |

## The fifth column and the 33-product construction

For the $4 \times 2$ by $2 \times 5$ product, a [computer-assisted draft](docs/Binary425Exact.pdf)
gives **exactly 33** over $\mathbb F_2$ and $\mathbb Z$.
The [signed formula](Binary425Exact/Ring425.lean) works over every ring,
including noncommutative rings. A [second formula](Binary425Exact/Upper425.lean)
uses binary masks. Lean checks both.

[Bounds.lean](Binary425Exact/Bounds.lean) defines rank by minimizing over
pairs of scalar linear forms. It proves $32 \le R_{\mathbb F_2} \le R_{\mathbb Z} \le 33$
and reduces equality at 33 over $\mathbb F_2$ to the nonexistence of a
particular 12-dimensional subspace. The [second product bounds](Binary425Exact/growth.md)
and [circuit argument](Binary425Exact/circuits.md#lean-proof) give
[Binary425Exact.exact_ranks](Binary425Exact/ProjectionBound.lean)
under [two projection hypotheses](Binary425Exact/#what-lean-proves).
The [eight-cross exclusion](Binary425Exact/NoEight.lean) is unconditional.
The remaining cases have joint dimension 13 or 14 and sum of the
three projection dimensions at most 14. [Color425.four](Binary425Exact/ColorFour.lean)
gives a lower bound of four on each. The [ordered possibilities](Binary425Exact/ColorCases.lean)
are $(4,4,5)$, $(4,4,6)$ and $(4,5,5)$. In each class it suffices to
consider [six explicit first projections](Binary425Exact/ColorSix.lean),
each with [four nonzero simple matrices](Binary425Exact/ColorPoints.lean).
Lean verifies the [scaled-copy reduction](Binary425Exact/scaled/README.md#lean-reduction)
to 25 systems, enumerates the 2,812 products across those systems and
proves the [recursive cut criterion with symmetry pruning](Binary425Exact/CanonicalCuts.lean).
For the 925-product case it proves the [fifth-column basis reduction](Binary425Exact/FifthBasis.lean)
and checks that [four representatives suffice](Binary425Exact/FortyOrbit.lean).
With the projection exclusions, [two cases have too few triples](Binary425Exact/FortyTriples.lean).
The [zero-kernel proof](Binary425Exact/FortyZero.lean) and
[one-dimensional kernel proof](Binary425Exact/LineMinimum.lean) eliminate
the other two. [Independent restrictions](Binary425Exact/scaled/README.md#thirteen-independent-restrictions)
exclude 20 ordinary systems. [Forced supports](Binary425Exact/scaled/README.md#forced-supports)
exclude two more. For the last two, Lean first reduces the search to
[90 and 92 products](Binary425Exact/scaled/README.md#one-support-per-system).
It then checks [two recursive proofs](Binary425Exact/scaled/README.md#closing-the-two-supports)
using 60 and 25 supports respectively. All 24 ordinary exclusions are
unconditional. A [focused replay](Binary425Exact/scaled/README.md#replaying-the-two-short-lists)
checks the two lists independently without symmetry pruning.

```sh
lake build Binary425Exact                 # Lean proofs for this product
bilinear/Binary425Exact/verify.sh --quick # Also audit axioms and check the formulas
bilinear/Binary425Exact/verify.sh         # Also run the lower-bound searches
```

## Reading the four-by-four proof

Start with the [guide](docs/BinaryMM.pdf). Pages 3–4 derive the two
inequalities that turn a small support into constraints on the other
inputs. Pages 23–26 give the final count. For a quick check of the claim
itself, page 27 states it entirely in bits.

| Paper | Pages | Scope |
| --- | ---: | --- |
| [Why 42 products cannot suffice](docs/BinaryMM.pdf) · [TeX](docs/BinaryMM.tex) | 28 | Strategy and selected arguments in full |
| [Binary four-by-four matrix multiplication](docs/Binary43_book.pdf) · [TeX](docs/Binary43_book.tex) | 189 | Detailed proof, with the implications collected in §97 |
| [The cost of four extra dimensions](docs/Binary43_growth.pdf) · [TeX](docs/Binary43_growth.tex) | 10 | The growth estimate from §2 as a separate note |
| [The binary bilinear rank of 4 × 2 by 2 × 5 matrix multiplication](docs/Binary425Exact.pdf) · [TeX](docs/Binary425Exact.tex) | 18 | Rank 33 draft, including the signed construction and replay instructions |
| [The cost of a fifth column](docs/Binary425.pdf) · [TeX](docs/Binary425.tex) | 8 | The 32-product lower bound and a general criterion |
| [The two-row product](docs/Binary424.pdf) · [TeX](docs/Binary424.tex) | 4 | The 26-product lower bound by squaring and differentiation |

### From the manuscript to Lean

The [interactive reading map](https://dlubarov.github.io/lean-matrix-multiplication/ReadingMap.html)
links all 97 sections to the [proof index](https://dlubarov.github.io/lean-matrix-multiplication/ProofIndex.html).
Select a section to open the PDF at that page, or a declaration to see
its Lean source, dependencies and a path from the main theorem.
Start at the [matrix theorem](https://dlubarov.github.io/lean-matrix-multiplication/ProofIndex.html#12076)
or the [last count](https://dlubarov.github.io/lean-matrix-multiplication/ProofIndex.html#9621).

- For offline use, [download the repository](https://github.com/dlubarov/lean-matrix-multiplication/archive/refs/heads/main.zip),
  extract it and open [ReadingMap.html](docs/ReadingMap.html) in a modern browser.
  Keep [ProofIndex.html](docs/ProofIndex.html) and the PDFs beside it.
- For source links on GitHub, use the [section map](docs/Concordance.md)
  or [location table](docs/Locations.tsv).
- The [supplementary ZIP](https://dlubarov.github.io/lean-matrix-multiplication/Binary43-supplement-v0.2.0.zip)
  contains an alternative single-file Lean proof, its verification report
  and the older 122-section audit. Its numbering differs from the manuscript.
  Check the single-file edition separately because it declares the same theorems.

### Scope of the four-by-four verification

The manuscript and Lean reach the same bound by slightly different arguments.
In §§57–60 the manuscript excludes 21 positions before handling weights four
through seven together. Lean raises the minimum to six, excludes 21 positions
and then raises it to eight. Lean proves the instances of §2 that it needs.
The full generality of the growth estimate and the criterion on pages 7–8 of
the fifth-column note are paper results. The formal verification applies to
the Lean statements. The exposition has had spot checks and still awaits
a full independent review.

For comparison, [Jeserigk](https://github.com/Justus42/matmul-rank-n2m)
proves that the rank of the $4 \times 2$ by $2 \times 4$ product is exactly
26 over every field. The short proof here uses characteristic two.

## What to inspect in Lean

In namespace `Audit43.Binary`, the [ordinary matrix version](BinaryMM/C44Conclusion.lean#L575) is

```lean
theorem matrix_multiplication {J : Type} [Fintype J]
    (a b : J → Matrix (Fin 4) (Fin 4) (ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (p : J → Matrix (Fin 4) (Fin 4) (ZMod 2))
    (formula : ∀ A B, A * B = ∑ i, (a i A * b i B) • p i) :
    43 ≤ Fintype.card J
```

Here `A * B` is matrix multiplication. Each term multiplies two scalar linear forms, and the fixed matrix `p i` distributes that scalar to the output. No independence, nonvanishing or minimality hypothesis is imposed.

In namespace `BinaryMM`, the [coefficient version](BinaryMM.lean#L38) is

```lean
theorem coefficient_bound
    (n : ℕ) (a b c : Fin n → Fin 4 → Fin 4 → ZMod 2)
    (coeff : ∀ i j k l u v : Fin 4,
      (∑ t, a t i j * b t k l * c t u v) = if i = u ∧ j = k ∧ l = v then 1 else 0) :
    43 ≤ n
```

Both statements use only Lean and Mathlib vocabulary. The second requires exactly 4,096 equalities of bits. The proof constructs the linear forms and output matrices, expands the sums and applies the first theorem.

## Build and replay

Run the following commands from the **repository root** with Elan installed.
The root toolchain and manifest pin Lean 4.37.0 and Mathlib v4.37.0.

```sh
export LEAN_NUM_THREADS=2
lake exe cache get
bash bilinear/check.sh
```

The [script](check.sh) builds all four libraries, runs the axiom audits
for the [lower bounds](Audit.lean) and [rank 33 project](Audit425Exact.lean),
and checks both 33-term witnesses with Python. It streams the four original
statements and seven rank-33 statements with their transitive dependencies from
`leanexport` to the separate Nanoda kernel. The [configuration](nanoda.json)
rejects any axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
The printed statements omit proof bodies for readability. Nanoda receives
the complete proof terms. There are no native evaluations or external
certificates in these proofs. This script runs in CI. It skips the long
searches for the draft, which can be run separately as shown above.

To build just one library, use the command in the first table. Chapters 15
and 19–22 can run silently for several minutes. Later builds reuse unchanged
chapters.

## Reproduce the calculations and navigation

```sh
python3 -B bilinear/check_book.py
bash bilinear/tools/make_index.sh --check
```

The [first command](check_book.py) uses Python 3.10 or later with assertions
enabled. It runs 16 checks, including the [gains in §57](checks/check_gains.py),
[weight exclusions in §60](checks/check_short.py) and [five character sums in
§96](check_count.py). The last calculation bounds a nonnegative quantity
above by **−104,118**. These checks help the reader verify the paper
calculations. The Lean proof runs independently of them.

The [second command](tools/make_index.sh) compares the four navigation files
against a fresh export from Lean. Omit `--check` to regenerate the files.
[Deps.lean](tools/Deps.lean) extracts references from declaration types and
proof terms. The [index generator](tools/index.py) follows the proof of
`BinaryMM.coefficient_bound`, skipping over intermediate declarations with
no source locations. It records 12,077 entries and 125,816 links. A displayed
path is a shortest path in that graph. The [section choices](tools/Sections.tsv)
are editorial, and sometimes point to a replacement argument.

Each PDF can be built from its companion TeX file, for example with
`tectonic bilinear/docs/BinaryMM.tex`. When manuscript pagination changes,
update the page column of the section table before rebuilding the map.

## How the argument fits together

Chapter 44 proves the last support bounds and applies the reduction from
Chapter 33. Chapter 30 uses the two support thresholds, reduces the final
contradiction to five Fourier inequalities of degrees 1, 2, 3, 40 and 42,
and proves [Five.exclude](BinaryMM/C30RaisingPlanes.lean#L566). The
finite local estimates in Chapters 8–22 account for much of the proof.

## Chapter map

The chapters are in build order. Line counts exclude the import prelude and the root file.

| Chapter | Source | Contents | Lines |
| ---: | --- | --- | ---: |
| 1 | [Foundations](BinaryMM/C01Foundations.lean) | Exact formulas, supports, and elimination | 3,418 |
| 2 | [Equality](BinaryMM/C02Equality.lean) | Equality in the width bound | 1,912 |
| 3 | [Square](BinaryMM/C03Square.lean) | Counting weights in a square | 1,751 |
| 4 | [Rulings](BinaryMM/C04Rulings.lean) | Ruling planes and the two complementary spaces | 875 |
| 5 | [Twenty](BinaryMM/C05Twenty.lean) | Width and equality on twenty positions | 3,180 |
| 6 | [TwentyOne](BinaryMM/C06TwentyOne.lean) | The twenty-one-position case | 2,955 |
| 7 | [TwentyTwo](BinaryMM/C07TwentyTwo.lean) | The twenty-two-position case | 2,783 |
| 8 | [Light](BinaryMM/C08Light.lean) | Light tests and parity | 2,983 |
| 9 | [EquationPlanes](BinaryMM/C09EquationPlanes.lean) | Equation planes in a three-row space | 1,885 |
| 10 | [Rectangles](BinaryMM/C10Rectangles.lean) | Scalar extension and products of words | 3,914 |
| 11 | [Invertibles](BinaryMM/C11Invertibles.lean) | Incidence bounds for invertible matrices | 2,406 |
| 12 | [LastRow](BinaryMM/C12LastRow.lean) | The remaining row of equations | 2,318 |
| 13 | [Ten](BinaryMM/C13Ten.lean) | Checking the ten-dimensional spaces | 2,983 |
| 14 | [Charts](BinaryMM/C14Charts.lean) | Character sums and chart bounds | 4,002 |
| 15 | [Prices](BinaryMM/C15Prices.lean) | Weights and extensions of equation spaces | 6,037 |
| 16 | [Local](BinaryMM/C16Local.lean) | Raising the minimum weight | 3,626 |
| 17 | [Weighted](BinaryMM/C17Weighted.lean) | Weighted counts and the global inequality | 6,789 |
| 18 | [Seven](BinaryMM/C18Seven.lean) | Seven-dimensional neighbours | 3,555 |
| 19 | [Covers](BinaryMM/C19Covers.lean) | The covering argument | 7,936 |
| 20 | [EightCosts](BinaryMM/C20EightCosts.lean) | Arithmetic for eight-dimensional spaces | 11,242 |
| 21 | [EightChecks](BinaryMM/C21EightChecks.lean) | Verifying the eight-dimensional list | 3,406 |
| 22 | [SevenChecks](BinaryMM/C22SevenChecks.lean) | Verifying the seven-dimensional list | 3,167 |
| 23 | [Growth](BinaryMM/C23Growth.lean) | Products after squaring and the two-row bound | 2,452 |
| 24 | [SquareGrowth](BinaryMM/C24SquareGrowth.lean) | Squaring and differentiation in a square | 3,393 |
| 25 | [Initial](BinaryMM/C25Initial.lean) | Initial bounds for blocks and ruling triples | 1,316 |
| 26 | [ShortWords](BinaryMM/C26ShortWords.lean) | Low weights and their neighbours | 3,999 |
| 27 | [ShortBlocks](BinaryMM/C27ShortBlocks.lean) | From local estimates to support bounds | 2,013 |
| 28 | [ShortPlanes](BinaryMM/C28ShortPlanes.lean) | Short planes in each orientation | 2,518 |
| 29 | [ExtraRows](BinaryMM/C29ExtraRows.lean) | Three rows and two successive squares | 2,943 |
| 30 | [RaisingPlanes](BinaryMM/C30RaisingPlanes.lean) | Shortcuts at eighteen and nineteen, support bounds and the five Fourier inequalities | 673 |
| 31 | [Full](BinaryMM/C31Full.lean) | The full ruling bound | 4,584 |
| 32 | [BlockTable](BinaryMM/C32BlockTable.lean) | Strengthening the two-row support table | 3,426 |
| 33 | [BlockCases](BinaryMM/C33BlockCases.lean) | The last entries of the block table | 3,463 |
| 34 | [Flags](BinaryMM/C34Flags.lean) | Flag bounds at eleven positions | 2,011 |
| 35 | [Messages](BinaryMM/C35Messages.lean) | Shortened codes and repeated messages | 3,685 |
| 36 | [Cuts](BinaryMM/C36Cuts.lean) | The restrictions on a flag | 3,057 |
| 37 | [TenSupport](BinaryMM/C37TenSupport.lean) | Dimensions on a ten-position support | 2,614 |
| 38 | [Shortening](BinaryMM/C38Shortening.lean) | Small spaces and the remaining messages | 3,918 |
| 39 | [TenCases](BinaryMM/C39TenCases.lean) | Excluding a ten-position ruling plane | 4,303 |
| 40 | [Twelve](BinaryMM/C40Twelve.lean) | At least twelve positions and the first estimates at equality | 2,918 |
| 41 | [LastPlanes](BinaryMM/C41LastPlanes.lean) | Excluding sixteen positions | 454 |
| 42 | [LastFlag](BinaryMM/C42LastFlag.lean) | The last flag on thirty positions | 2,836 |
| 43 | [LastCases](BinaryMM/C43LastCases.lean) | Paired messages and the last configurations | 1,807 |
| 44 | [Conclusion](BinaryMM/C44Conclusion.lean) | Final plane and triple bounds, the case of twelve and the matrix theorem | 591 |
