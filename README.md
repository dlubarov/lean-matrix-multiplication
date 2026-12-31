# Matrix multiplication bounds and proofs

[![Lean](https://github.com/dlubarov/lean-matrix-multiplication/actions/workflows/lean.yml/badge.svg)](https://github.com/dlubarov/lean-matrix-multiplication/actions/workflows/lean.yml)

How many scalar multiplications does a matrix product require? The answer
depends on what each multiplication can use. This repository collects
papers and Lean proofs for three models.

## Results

| Model | Matrix product | Bound | Read | Check |
| --- | --- | --- | --- | --- |
| Bilinear rank over $\mathbb F_2$ | $4 \times 4$ by $4 \times 4$ | **At least 43** | [Guide](bilinear/docs/BinaryMM.pdf) · [Full proof](bilinear/docs/Binary43_book.pdf) | [Matrix theorem](bilinear/BinaryMM/C44Conclusion.lean#L575) · [Bit equations](bilinear/BinaryMM.lean#L38) |
| Bilinear rank over $\mathbb F_2$ and $\mathbb Z$ | $4 \times 2$ by $2 \times 5$ | **33** (computer-assisted draft) | [Paper](bilinear/docs/Binary425Exact.pdf) · [Searches](bilinear/Binary425Exact/) | [Lean bounds 32–33](bilinear/Binary425Exact/Bounds.lean) · [Signed formula](bilinear/Binary425Exact/Ring425.lean) |
| Bilinear rank over $\mathbb F_2$ | $4 \times 2$ by $2 \times 4$ | **At least 26** | [Squaring and differentiation](bilinear/docs/Binary424.pdf) | [Lean](bilinear/Binary424.lean#L1243) |
| Commutative products over a nonzero commutative ring with identity | $m \times 2$ by $2 \times n$ | **Exactly** $mn+m+n-1$ | [Inner dimension two](commutative/docs/inner_dimension_two.pdf) | [Formal](commutative/Minors/Matrix.lean) · [Pointwise](commutative/Minors/Pointwise.lean) |
| Boolean circuits over $\mathbb F_2$ | $3 \times 2$ by $2 \times 3$ | **Exactly 14 AND gates** | [Proof outline](unrestricted/) | [Lean](unrestricted/Fourteen/Conclusion.lean) |

### Why the model matters

Consider a $4 \times 2$ matrix times a $2 \times 5$ matrix over $\mathbb F_2$.
If each factor may mix entries of both matrices, **28 products suffice and are
necessary**. With one factor from each input, the new draft gives a
minimum of **33**. Lean verifies the construction and rules out 31 or fewer.
The last step, ruling out 32, combines a mathematical argument and
exhaustive searches.

- In a [bilinear formula](bilinear/), the output is a sum of fixed matrices
  $P_i$ scaled by $a_i(A)b_i(B)$, where $a_i$ and $b_i$ are linear.
- In the [commutative model](commutative/), each factor may use both inputs.
  For positive $m,n$, the same $mn+m+n-1$ gives the exact one-layer AND
  count over $\mathbb F_2$ with XOR and constants free.
- In [unrestricted Boolean circuits](unrestricted/), an AND gate may use
  earlier AND outputs. For the $3 \times 3$ output with inner dimension two,
  the optimum stays at 14 at any depth.

## How 33 products give 20 entries

For the $4 \times 2$ by $2 \times 5$ product, start with 13 pairs of
vectors $(x_i,u_i)$. Two products give each scalar $x_i^\top ABu_i$.
Seven triangles among the pairs let us reuse those products to obtain
seven more measurements for **one product each**. The 20 measurements
form an invertible integer change of coordinates with determinant $1$.
The [resulting formula](bilinear/Binary425Exact/proof/425-integer.txt)
uses only additions, subtractions and 33 products, even over noncommutative
rings.

The [18-page draft](bilinear/docs/Binary425Exact.pdf) gives the lower
bound first and the construction in §§15–16. The earlier
[fifth-column proof](bilinear/docs/Binary425.pdf) establishes 32 in
[Lean](bilinear/Binary425.lean#L1536). The new [rank theorems](bilinear/Binary425Exact/Bounds.lean)
prove $32 \le R_{\mathbb F_2} \le R_{\mathbb Z} \le 33$ and identify
the remaining 12-dimensional space to exclude. Lean proves the
[dimension-21 argument](bilinear/Binary425Exact/circuits.md#lean-proof),
the [reduction to 25 cubic systems](bilinear/Binary425Exact/scaled/README.md#lean-reduction),
and the [recursive test with symmetry pruning](bilinear/Binary425Exact/CanonicalCuts.lean).
With the two remaining projection hypotheses, Lean rules out the entire
[925-product system](bilinear/Binary425Exact/scaled/README.md#the-exceptional-925-products),
including the last-column extensions. Lean excludes **all 24 ordinary
systems unconditionally**. The last two use [recursive support certificates](bilinear/Binary425Exact/scaled/README.md#closing-the-two-supports)
on lists of 90 and 92 products. An [independent replay](bilinear/Binary425Exact/scaled/README.md#replaying-the-two-short-lists)
checks both lists without symmetry pruning.

Lean now [rules out eight independent crosses](bilinear/Binary425Exact/NoEight.lean).
The three projections of any complete space must therefore span at least
13 dimensions. [Binary425Exact.exact_ranks](bilinear/Binary425Exact/ProjectionBound.lean)
proves both ranks equal to 33 assuming only [two projection exclusions](bilinear/Binary425Exact/#what-lean-proves).
Equivalently, the binary rank is 32 exactly when a complete space of
dimension 12 exists whose three projection dimensions sum to at most 14.
[Each projection has dimension at least four](bilinear/Binary425Exact/#why-each-projection-needs-four-dimensions).
This leaves just [three dimension patterns](bilinear/Binary425Exact/ColorCases.lean),
$(4,4,5)$, $(4,4,6)$ and $(4,5,5)$. For each pattern Lean proves that
[six choices for the first projection suffice](bilinear/Binary425Exact/#six-choices-for-the-first-projection).
Each contains exactly four nonzero simple matrices. The [18 remaining
families](bilinear/Binary425Exact/ColorReduction.lean) still require
exclusions, covered by the draft's external computations.

## Why 42 products cannot suffice

For two binary $4 \times 4$ matrices, the proof rules out every exact
bilinear formula of length 42 or less. The [28-page guide](bilinear/docs/BinaryMM.pdf)
explains the central counting argument. Write the formula for $\mathrm{tr}(ABC)$
so the three matrices play symmetric roles. If a rank-three matrix in one
slot activates just 12 terms, at least 30 rank-one matrices across the other
two slots must avoid all 12. Counting such pairs from both sides, together
with five Fourier inequalities, gives a contradiction.

[Tomar](https://hexagonmath.org/2611.00372v2) proved a lower bound of 35.
[Wu and Peng](https://hexagonmath.org/2612.00461v1) reached 39 using
disjoint supports. Together with the [47-product construction of Fawzi et al.](https://doi.org/10.1038/s41586-022-05172-4),
the bound here leaves the exact rank between **43 and 47**.
The lower bound concerns exact bilinear rank over the two-element field.
Border rank and arbitrary-depth AND counts are separate questions.

The [interactive reading map](https://dlubarov.github.io/lean-matrix-multiplication/ReadingMap.html)
connects all 97 sections of the [189-page manuscript](bilinear/docs/Binary43_book.pdf)
to the [searchable proof index](https://dlubarov.github.io/lean-matrix-multiplication/ProofIndex.html).
For example, follow [§96](https://dlubarov.github.io/lean-matrix-multiplication/ReadingMap.html#s96)
to the [final inequality](https://dlubarov.github.io/lean-matrix-multiplication/ProofIndex.html#9621).
There is also a [map of source lines](bilinear/docs/Concordance.md) on GitHub.

## Verify the proofs

With [Elan](https://github.com/leanprover/elan) installed, run these commands
from the repository root. The project pins Lean and Mathlib to 4.37.0.

```sh
lake exe cache get
lake build                               # Commutative and unrestricted proofs
lake build BinaryMM Binary424 Binary425  # Bilinear lower bounds
lake build Binary425Exact                # Both formulas, rank bounds and reductions
```

To build one result, use its target alone. The 44-chapter proof of 43 is
the most expensive, so it has a separate CI job. Set `LEAN_NUM_THREADS=2`
to limit concurrency. Each directory describes its checks in detail.

| Proof | Additional checks | Dependencies beyond the Lean kernel |
| --- | --- | --- |
| [Bilinear Lean proofs](bilinear/) | `bash bilinear/check.sh` audits the theorems, checks both witnesses and replays the main statements in Nanoda. | Only `propext`, `Classical.choice` and `Quot.sound`. |
| [Rank 33 draft](bilinear/Binary425Exact/) | `bilinear/Binary425Exact/verify.sh` runs the projection searches and cross-checks the cubic systems. | Three projection exclusions rely on external computations and coverage arguments. |
| [Commutative](commutative/) | `lake env lean commutative/Audit.lean` | The same three standard axioms. |
| [Unrestricted](unrestricted/) | `lake env lean unrestricted/Audit.lean` | Also trusts the Lean native compiler for 14 finite checks with `native_decide`. |

The [workflow](.github/workflows/lean.yml) also runs `lake exe bench` and
`lake env leanchecker -v Minors Fourteen Check14`. Kernel replay preserves
the native evaluation dependencies. The [manuscript calculations](bilinear/check_book.py)
can be repeated separately with Python. CI runs the quick checks for the
rank 33 draft on every push. To reproduce its searches, use the full
replay above or enable them when [running the workflow manually](https://github.com/dlubarov/lean-matrix-multiplication/actions/workflows/lean.yml).

## Credits

Astra 6.3 did most of the work.

Released under the [Apache License 2.0](LICENSE).
