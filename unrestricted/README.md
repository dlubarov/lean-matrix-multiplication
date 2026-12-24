# Fourteen AND gates over F₂

Multiplying a 3 × 2 matrix by a 2 × 3 matrix over the two-element field costs **exactly 14 AND gates**, with arbitrary AND depth, free XORs, constants and fan-out. The [main theorem](Fourteen/Conclusion.lean) is

```lean
Fourteen.Matrix.optimal (n : Nat) : Fourteen.Matrix.achievable n ↔ 14 ≤ n
```

Here [`achievable n`](Fourteen/Matrix.lean) means a budget of at most `n` AND gates. The same module defines the nine entries and proves the upper bound using [Rosowski’s construction](https://arxiv.org/abs/1904.07683). [`Matrix.no_thirteen`](Fourteen/Conclusion.lean) gives the lower bound separately.

The [commutative proof](../commutative/) covers a single AND layer for arbitrary outer dimensions. Here later gates may use earlier AND outputs.

## Running it

In a new checkout, run `lake exe cache get` once for mathlib. Run these commands from the repository root.

```sh
lake build Fourteen
lake env lean unrestricted/Audit.lean
lake exe bench
lake env leanchecker -v Fourteen Check14
```

The first command builds the proof, including the finite checks. The second runs [Audit.lean](Audit.lean). It restates the result using all twelve input coordinates and mathlib’s matrix product, then checks 56 axiom lists. The last two commands are optional. They run the diagnostic enumeration and replay the two libraries in Lean’s kernel. All the finite checks run in Lean.

**Trust boundary.** The finite checks use `native_decide`, which trusts Lean’s native evaluation path, including its compiler. Kernel replay preserves those dependencies. The main theorem uses 14 native checks beyond the three standard axioms. The upper bound and the general circuit and bias arguments use only standard axioms. The soundness proof for the restriction certificates uses one native check that each nonzero twelve-bit mask is nonzero on some coordinate input. There are no proof placeholders or user-declared axioms.

## What the theorems say

* [Model](Fourteen/Model.lean) and [matrix entries](Fourteen/Matrix.lean). A register is an actual function from the input to `ZMod 2`. The available registers form a vector space containing the constant 1 and all 12 bits. A gate adjoins the product of any two available functions. Free operations thus include arbitrary XORs, constants and reuse. `Fourteen.Matrix.achievable n` asks whether all nine entries can be computed with at most n gates.
* [Bounds](Fourteen/Reduction.lean). `Matrix.bounds` combines a 14-gate construction with the lower bound from row deletion. [Substitution](Fourteen/Substitution.lean) and [two-row certificates](Fourteen/LowerTwo.lean) prove the lower bounds of 7 and 10 for two-row products with two and three output columns, following [Obuchi's substitution method](https://github.com/ObuchiYuki/small-open-problems/tree/fcb8223634a64f4a623b0662ed2768268830c3c7/problems/matmul-2x2-by-2xc-and-count). See also [Tulsyan’s proof for two-by-two matrices](https://github.com/xennygrimmato/math/blob/main/docs/mc222-note.pdf). The 4,096 entries of [Certificates](Fourteen/Certificates.lean) are hints indexed by two omitted output masks. [Plans](Fourteen/Plans.lean) checks that each hint pays for the eliminated directions and preserves the required functions.
* [Reduction](Fourteen/Reduction.lean). `Matrix.candidates` produces three independent gates satisfying necessary conditions from any circuit of cost at most 13. [Cuts](Fourteen/Cuts.lean) tracks the residual input to later gates. [Pure](Fourteen/Pure.lean) excludes a pure affine factor at any depth. [Repeat](Fourteen/Repeat.lean) gives the extra witness when both initial gates are confined to the last row and column, after choosing bases.
* [One extra gate](Fourteen/SliceBound.lean). `Matrix.Param.reject` applies to affine parametrizations of the actual matrix entries. It uses the [smallest cell argument](Fourteen/Bias.lean), [quadratic bias bound](Fourteen/Quadratic.lean) and [sixteen possible signed frequencies](Fourteen/Spectrum.lean). Allowing both quadratic parts of the gate inputs to be zero lets the sign test cover affine inputs as well. [Sound](Fourteen/Sound.lean) applies the argument to the selected independent outputs.
* [Binary elimination](Fourteen/Elimination.lean) proves the span and reduction operations correct at arbitrary bit width. [Mask](Fourteen/Mask.lean), [Third](Fourteen/Third.lean) and [Normalize](Fourteen/Normalize.lean) encode functions on twelve bits and normalize the first three gates. [Prices](Fourteen/Prices.lean), [Pair](Fourteen/Pair.lean), [Valid](Fourteen/Valid.lean) and [Compatibility](Fourteen/Compatibility.lean) turn those functions into the masks tested by the enumeration, using the cut bounds below.
* [First-product coverage](Fourteen/Conclusion.lean). `Matrix.covers` verifies that every eligible first product can be taken to a representative. [Routes](Check14/Routes.lean) gives a certificate on all 16,777,216 ordered mask pairs. [Generators](Fourteen/Generators.lean) and [Coverage](Fourteen/Coverage.lean) check the changes of basis and prove termination by strict descent.
* [Homogeneous restrictions](Fourteen/Homogeneous.lean). [Translation](Fourteen/Translate.lean) reduces arbitrary fixed bits to zero. [PairBounds](Fourteen/PairBounds.lean) transports two-cut lower bounds to and from representatives. [OneCut](Fourteen/OneCut.lean) combines [a sparse-plane argument](Fourteen/Thin.lean) with the full two-cut bounds to cover dependent pairs.
* [Three-cut coverage](Fourteen/TripleBounds.lean). A separate [certificate](Check14/Triples.lean) checks each of the 262,144 possible triples of six-bit masks for one input matrix, then the 4,452,100 pairs of canonical sides. [TripleMoves](Fourteen/TripleMoves.lean) verifies the transformations. The proof also handles dependent third forms.
* [Costs of parent restrictions](Fourteen/Parents.lean). [ExtraCut](Fourteen/ExtraCut.lean) extends the sparse-plane argument to arbitrary lists of equations. [PairTests](Fourteen/PairTests.lean) handles the case with no possible plane and proves a direct identity for entry (3,2) on two exceptional pairs. [Leaves](Fourteen/Leaves.lean) proves the sixteen sparse three-cut deductions from the fourth cuts.
* [Finite checks](Fourteen/Checked.lean). `Search.report_correct` checks the diagnostic counts. `Search.exhaustive` and `Search.no_repeat` use [bounded quantification](Check14/Conditions.lean) and [its soundness proof](Fourteen/PrefixProof.lean) to exclude individual encoded triples and constrain individual parities in the repeated case. Both versions use the same [restriction tables](Check14/Tables.lean).

## Certifying the restrictions

An inexpensive search proposes which restrictions to reject. The proof reduces the required costs to [11,028 specific jobs](Check14/Leaves.lean). Each job consists of a list of parities to fix to zero and a gate budget to rule out.

| Restrictions tested | Jobs | Budget ruled out |
| --- | ---: | ---: |
| Full two-cut representatives | 113 | 10 |
| Rejected full three-cut representatives | 2,766 | 10 |
| Children of the sixteen sparse three-cuts | 8,149 | 9 |
| **Total** | **11,028** | |

[Matrix.check_sound](Fourteen/Sound.lean) proves that any certificate accepted by the checker rules out a circuit on the common zeros of the specified parities. [Search.certified](Fourteen/Certified.lean) checks every job. The correctness proof allows arbitrary choices of the proposed parametrization, output labels and decompositions.

1. [Chart](Fourteen/Chart.lean) verifies a linear parametrization inside the cut and identifies every label with a sum of matrix entries up to affine terms. [LabelSpace](Fourteen/LabelSpace.lean) bounds the dimension using independence of the chosen entries.
2. [RankTest](Fourteen/RankTest.lean) checks rows of the polar form directly. A product has rank at most two and a sum of two products has rank at most four. [Signals](Fourteen/Signals.lean) checks a proposed two-pair decomposition and the possible signed frequencies, including the diagonal correction from Boolean squares.
3. [Keys](Check14/Keys.lean) tries every pair of quadratic input labels in the proposed ordinary subspace. [KeySound](Fourteen/KeySound.lean) and [Obstruction](Fourteen/Obstruction.lean) prove that every matching label for fixed gate inputs is assigned to a common key. [Groups](Fourteen/Groups.lean) shows that each such group is confined to a proper subspace. When the two input labels are zero a coarser test can sometimes prove this without signs.

## Diagnostic output

The diagnostic vector groups as follows.

| Entries | Meaning |
| --- | --- |
| 118, 2846 | Two-cut and three-cut orbit counts |
| 2769, 16, 8149, 64 | Full three-cuts, sparse cases, fourth cuts tested, retained three-cuts |
| 25, 5 | Retained full and nonfull two-cuts |
| 94, 3 | First products and those in a block |
| 783, 2636 | Second products passing the cuts for k = 0 and k = 1 |
| 4, 48 | Pairs in a block |
| 52, 432 | Third planes tested before the final compatibility test |
