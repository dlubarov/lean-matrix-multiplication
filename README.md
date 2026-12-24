# Matrix multiplication in Lean

[![Lean](https://github.com/dlubarov/lean-matrix-multiplication/actions/workflows/lean.yml/badge.svg)](https://github.com/dlubarov/lean-matrix-multiplication/actions/workflows/lean.yml)

Multiplying a $3 \times 2$ matrix by a $2 \times 3$ matrix over $\mathbb F_2$
takes **exactly 14 AND gates**, with XOR and constants free. The minimum
is the same whether all AND gates run in one layer or their outputs can
feed later gates.

| Formalization | Result | Main statements |
| --- | --- | --- |
| [Commutative matrix multiplication](commutative/) | For positive $m,n$, inner dimension two costs exactly $mn+m+n-1$ products of linear forms over any nonzero commutative ring with identity. This also gives the one-layer Boolean result. | [Matrix](commutative/Minors/Matrix.lean), [Pointwise](commutative/Minors/Pointwise.lean) |
| [Unrestricted Boolean circuits](unrestricted/) | For the $3 \times 2$ by $2 \times 3$ product over $\mathbb F_2$, 14 AND gates are necessary and sufficient at arbitrary depth. | [Fourteen.Matrix.optimal](unrestricted/Fourteen/Conclusion.lean) |

The [paper on inner dimension two](https://doi.org/10.5281/zenodo.25543647)
covers the first formalization. The two proofs are independent. They share
a Lean toolchain and a pinned mathlib dependency.

## Verify the proofs

From the repository root with elan installed, run

```sh
lake exe cache get
lake build
lake env lean commutative/Audit.lean
lake env lean unrestricted/Audit.lean
```

To build just one proof, use `lake build Minors` or `lake build Fourteen`.
The [commutative proof](commutative/Minors.lean) uses only the standard
Lean axioms. The [unrestricted proof](unrestricted/Audit.lean) also uses
`native_decide` for 14 finite checks, so it trusts Lean's native compiler.
All computations run in Lean.

CI also runs the diagnostic enumeration and replays the compiled declarations
in Lean's kernel. Replay preserves the native evaluation dependencies.

```sh
lake exe bench
LEAN_NUM_THREADS=2 lake env leanchecker -v Minors Fourteen Check14
```

## Credits and license

ChatGPT contributed to proof discovery, formalization and writing.
Claude assisted with review of the commutative argument and formal statements.

Released under the [Apache License 2.0](LICENSE).
