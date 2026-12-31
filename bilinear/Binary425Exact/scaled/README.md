# Excluding the scaled copy when the colon equals C

Use the [word spaces](../growth.md) on a basis of 32 terms or on the
full list of lifts. We prove, with a finite search, that the following two properties cannot hold together.

* There is a nonzero multiplier $\lambda$ with $\lambda Y\subset C$.
* $D:Y=\{w:wY\subseteq D\}=C$.

In particular **dimension 22 for $YD$ is impossible**. The equality
argument in the second product bound gives the multiplier. In its notation
$T=D/u_0$, and $T\cap a^{-1}T=C$ where the inverse denotes preimage.
Every element of $D:Y$ lies in this intersection. This exclusion does
not use the earlier enumeration of triangles.

## A cubic normal form

Put $K=\mathbb F_2(t)$, $\beta=t+t^2$. Use the binary map $P_*$ taking
the word coordinates to the twenty output entries. On a basis its
kernel over $K$ is $D$. On the full list the extra outputs are zero
and $D$ is still defined by binary linear equations, since it has a
binary basis. In either case a successful formula would supply 32
independent products in a list passing the tests below. Write $Y_i=x_i+t y_i$, $C_j=u_j+t v_j$. Directly from the
four matrix-unit identities and the binary entries we have

$$
P_*(Y_i C_j)=0,\quad
P_*(Y_i C_j^2)=P_*(Y_i^2 C_j)=\beta E_{ij},\quad
P_*(y_i C_j)=E_{ij}.
$$

Use a $4\times5$ matrix $G$ to write $\lambda Y_i=\sum_j G_{ij}C_j$.
It has rank four. Indeed if $0\ne w\in Y$ and $\lambda w=0$, then
$w^2(\lambda Y_i)=0$ for every $i$, contradicting injectivity on
$Y^{[2]}\otimes C$ and the fact that some $\lambda Y_i\ne0$.

We have $\lambda Y_i^2\in D$. The linear equations for $D:Y^{[2]}$
are obtained by squaring the entries of those for $D:Y$, using
any fixed binary system defining $D$. Squaring preserves matrix rank by minors, so the five squared
basis words of $C$ give a basis of this kernel, even over the imperfect
field $K$. Consequently

$$
\lambda=\sum_j l_j(t) C_j^2,\qquad
F(t)G(t)^\top=\beta (I_4\otimes l(t)),\quad
F(t)=[P_*C_1,\ldots,P_*C_5].
$$

Here $F$ denotes a $20\times5$ pencil, local to this note. The columns on
the right are $\beta e_i\otimes l$. The combined image of the two binary
coefficient matrices of $F$ has dimension at most ten. It contains all
$e_i\otimes z$ as $z$ ranges over the binary coefficients of a polynomial
representative of $l$, by applying the constant quotient map and comparing
coefficients. Thus these coefficients span at most two dimensions.

No rescaling of $\lambda$ can have derivative zero. Differentiating
$P_*(\lambda Y_iY_j)=0$ gives

$$
P_*(\lambda'Y_iY_j)=e_i\otimes G_{j,*}+e_j\otimes G_{i,*},
$$

nonzero for $i\ne j$, with the corresponding rescaling of $G$. This rules
out a constant projective $l$. Choose independent binary $c,d$ and
rescale to $l=c+f(t)d$. We have $f'\ne0$.

In fact $f$ has degree one. Otherwise a generic fiber contains at least
two distinct points $s,t$ over an algebraic extension. To see this, write
$f=A/B$ in lowest terms and use $A-zB$ for transcendental $z$. It has
degree $\deg f$ and no common root with its derivative, since a repeated
root would annul the nonzero binary polynomial $A'B-AB'$ and hence be
algebraic over the binary field. The roots avoid every fixed pole or zero
of the data. At two such points the images of $F(s)$ and $F(t)$ both
contain the same four-space with second factor $c+zd$. Their sum has
dimension at most six. But this sum is exactly the joint coefficient
image of the pencil, of dimension at least eight. This contradiction
proves the assertion.

Absorb the numerator and denominator of the degree-one function into a
new binary pair $c,d$ and rescale. We now have

$$
l=c+td,\qquad
\lambda=(c+td)\cdot(u+t^2v).
$$

The ten binary words $u_j,v_j$ are independent, since any formula must
separate right inputs. Read the coefficients of $\lambda Y_i$ on these
words with fixed binary dual functionals. Both $G_{ij}$ and $tG_{ij}$
are polynomials of degree at most four. Thus **$G$ is cubic or lower**.

Project the second output factor onto the two coordinates dual to $c,d$.
We obtain two binary $4\times5$ pencils with

$$
(A+tB)G^\top=\beta I,\qquad (J+tL)G^\top=t\beta I.
$$

Then $J+t(L+A)+t^2 B$ annihilates the four-dimensional image of $G^\top$.
Its rank is at most one, so all two-rowed minors of $B$ vanish as well.
For three independent binary $z_i$ in $\ker B^\top$, we have
$GA^\top z_i=\beta z_i$. Changing binary bases in the two outer factors
makes the first three columns of $G$ equal to $\beta e_1,\beta e_2,
\beta e_3$. Also $\beta e_4$ and $t\beta e_4$ are images under $G$ of
vectors with entries of degree at most one.

## Lean reduction

[FiniteReduction425.exclude_scaled](../FiniteReduction.lean) reduces the
scaled-copy case to [Shapes425.Excluded](../Shapes.lean). The latter
quantifies over eight four-bit polynomials, two binary five-vectors and
finite lists of products and coefficients. The proof works directly
over $\mathbb F_2(t)$.

**Squaring.** [Squares.lean](../Squares.lean) writes a rational function
uniquely as $u^2+t v^2$. The output and the extension to all available
products commute with squaring. Thus $\lambda Y_i^2\in D$ implies that
both $uY_i$ and $vY_i$ lie in $D$ for $\lambda=u^2+t v^2$. The colon
condition puts $u,v$ in $C$.

**The degree-one argument.** Write $H=\langle 1,t\rangle_{\mathbb F_2}$.
Call a scalar $c$ attainable if for every binary four-vector $x$,
$cx$ has a preimage $A(x)\in H^5$ under $G$. The output equations
give the attainable values $\beta l_j$, with at least two distinct
nonzero values by differentiation.

Let $c,d$ be two such values and choose preimages $A(x),B(x)$.
If $dH\cap cH=0$, the sixteen vectors $dA(x)-cB(x)$ are distinct
and belong to the kernel line of $G$. A nonzero coordinate on this
line takes all sixteen values of $dH+cH$. The ratio of any other
coordinate to this one preserves that finite set by multiplication.
It must be binary, since a nonconstant rational function is
transcendental. Uniqueness of the decomposition in $dH+cH$ now forces
$A(x)=0$ whenever its chosen coordinate vanishes. That coordinate
vanishes for four of the sixteen pairs, yet $G A(x)=cx$ forces
$x=0$. This contradiction proves [the ratio lemma](../Ratios.lean).

Rescale $G$ so that $c,d$ become two distinct nonzero elements of $H$.
Attainability is additive, so $1,t$ are attainable. For any attainable
$x$, both $x$ and $x+t$ are ratios of linear polynomials. Write
$xu=v$ and $(x+t)p=q$. If both denominators were nonconstant,
$(v+tu)p=qu$ would have degree three on the left and at most two
on the right. Hence $x\in H$. [Normalize.lean](../Normalize.lean)
and [Multiplier.lean](../Multiplier.lean) apply this argument and
restore the factor $\beta$.

**Cubic entries and fixed columns.** [Cubics.lean](../Cubics.lean)
reads $G_{ij}$ and $tG_{ij}$ using the two left input slices,
so both have degree at most four. [ThreeTargets.lean](../ThreeTargets.lean)
takes degree four in the minors on the kernel line to obtain three
independent binary preimages. [OuterBases.lean](../OuterBases.lean)
and [MovePencils.lean](../MovePencils.lean) extend these to bases
and transport the multiplication slices, multiplier and targets.
This yields the prescribed first three columns used in [generate.py](generate.py).

### Coverage by 105 shapes

[Coverage425.covered](../Coverage.lean) proves that a minimal solution
occurs in [Catalog425.catalog](../Catalog.lean). The kernel verifies
that the list has length 105 and has no duplicates. Its elements fit
in four bytes, with the bottom row most significant. [Packing.lean](../Packing.lean)
proves that decoding recovers the original shape.

* [ShapeOrbit.lean](../ShapeOrbit.lean) keeps the two required images
  and the 32 products together while changing bases. [Shears.lean](../Shears.lean)
  changes one row or column at a time. A shear between upper rows
  also changes an anchored column to restore the first three columns.
* [MinimumShape.lean](../MinimumShape.lean) chooses the smallest bottom
  pair, comparing the first digit with zero last. It then minimizes
  total upper row weight, penalizing a nonzero linear coefficient, and
  sorts the upper rows with zeros last. [RowReduction.lean](../RowReduction.lean)
  proves that any single row can be compared with its sum with another
  row, clearing the linear coefficients again when necessary.
* [TargetBits.lean](../TargetBits.lean) reads each image equation in
  five bits. For each bottom pair the Lean enumeration first chooses
  the last two entries of each degree-one preimage of $\beta,t\beta$.
  The same choices must work for all three upper rows modulo
  $\langle\beta,t\beta\rangle$. Only then does it form ordered triples
  and apply the row comparisons. This order avoids enumerating all the
  subspaces in [generate.py](generate.py).

[Coverage425.exclude_scaled](../Coverage.lean) now requires the product
test only for this list. The external computation continues with the
930 ordered pairs of independent five-vectors for each shape.

### Reducing the pairs before testing products

The Lean proof handles symmetries **before** enumerating products.
[Grid.lean](../Grid.lean) allows all twenty cubics to vary in intermediate
steps. [Substitution.lean](../Substitution.lean) proves the two changes
of variable $t\mapsto t+1$ and $t\mapsto 1/t$. Reversal multiplies an
entry of $G$ by $t^3$ after substitution, and a linear form by $t$.
Both sides of each equation acquire the factor $t^4$.

[Moves.lean](../Moves.lean) combines these changes with row and column
additions. [MoveBits.lean](../MoveBits.lean) and [PairBits.lean](../PairBits.lean)
prove that the integer operations implement those changes. The kernel
checks two tables in [OrbitData.lean](../OrbitData.lean).

* Every one of the 105 shapes has a path to one of 16 chosen shapes.
* Each listed operation sequence at a chosen shape returns to the same
  shape, acting on the two five-bit multiplier masks.

For each chosen shape, minimize $32c+d$ over successful pairs of masks.
No listed sequence fixing that shape can lower this value.
[OrbitReduction425.survivor](../OrbitReduction.lean) proves that one of
the 861 surviving cases suffices if a solution exists. Coverage does not
require a proof that all pairs of surviving cases are inequivalent.

### Checking 836 separating equations

[Separators.lean](../Separators.lean) gives one 80-bit linear functional
for each system to eliminate. Write a product in the four blocks
$xu,xv,yu,yv$ and write the functional as

$$
\sum_{i=0}^3 x_i f_i(u,v) + y_i g_i(u,v).
$$

The first 40 bits give the four ten-bit masks of $f_i$ and the last
40 those of $g_i$. In each mask the low five bits act on $u$.
On the desired output $(0,Z,Z,0)$ the two cross blocks add.
A disagreement on one coefficient gives a matrix unit on which the
functional is nonzero.

The [verifier](../Truth.lean) processes all 1,024 choices of $u,v$
simultaneously. Bit $u+32v$ of a truth table refers to the corresponding
right input. For each row, the four choices of $(x_i,y_i)$ allow the
polynomial values $0,\lambda,t\lambda,(1+t)\lambda$ respectively,
where $\lambda=(c+td)\cdot(u+t^2 v)$. Record two sets of right inputs,
according to whether the row can contribute zero or one to the
functional. Both can hold when $\lambda=0$. Combining rows adds their
possible parities modulo two.

[Functional425.excludes_sound](../Functional.lean) proves that an empty
odd-parity set and a disagreement on a cross coefficient preclude a
successful formula. The kernel checks all 836 certificates and the
[reduction to 25 systems](../SeparatorReduction.lean). A zero certificate
retains the case. The remaining pairs use the same ordering as the
external search.

### Exact product lists and the cut criterion

For each of the 25 systems, [Products.lean](../Products.lean) fixes a
nonzero left input and intersects the four truth tables for its rows.
It reads the set bits recursively, skipping empty halves, and discards
the zero right input. [ProductTest425.exact_list](../ProductTest.lean)
proves the membership equivalence. The lists have no repetitions within
a system. [ProductCounts.lean](../ProductCounts.lean) checks the lengths,
which sum to 2,812. The first list has 925 entries and the others have
48 to 113 each.

[ProductSpan425.solves_iff](../ProductSpan.lean) proves that the system
has a solution precisely when some twelve-dimensional defect space $W$
is complete. Here completeness means that the listed products with
defect in $W$ span the entire product of the output space with $W$.

[CutSearch425.reachable_iff](../CutSearch.lean) gives a second equivalent
test. Start with the span of all available defects and require all
twenty outputs. At each step use a nonzero equation on the current
space, test the least weight bound, check its lifts against the earlier
minima and require the surviving products to lose exactly one rank.
A solution exists precisely when a path reaches dimension twelve.
The forward proof uses the hidden solution to select a path. The
tests defining a path use only the current list and recorded history.

* [CutWeight.lean](../CutWeight.lean) double counts the weights on the
  current list. Equations on the ambient space give each restriction
  to the current space the same multiplicity.
* [CutRank.lean](../CutRank.lean) proves the one-rank drop. A second
  equation on the survivors would induce a strictly lighter cut.
* [CutHistory.lean](../CutHistory.lean) permits any fixed numerical
  tie breaker and proves the comparisons for all preceding cuts.
* [CutReuse.lean](../CutReuse.lean) proves the factor-two bound and
  that the preferred lift satisfies the same allowance for caching
  candidate equations.

[CanonicalCuts425.reachable_iff](../CanonicalCuts.lean) further permits
discarding a cut when a symmetry preserving the current space lowers
its mask. At each node, minimize (weight, mask) over all cuts retaining
**some** solution. For every solution in the selected child this cut is
still minimal. We can therefore change which solution we follow at the
next step without invalidating any earlier comparison.

[CutSymmetry.lean](../CutSymmetry.lean) requires invertible binary
linear maps on the full product space and on the defect space. They
must commute with projection to the defects, and the full map must
permute the listed products. Under these conditions, transporting a
solution preserves completeness and the weight of a cut at a fixed node.

[FinalSearch.lean](../FinalSearch.lean) combines the recursive criterion
for 24 systems with the [fifth-column reduction](#the-exceptional-925-products)
for the first system. [Exceptional425.fifth](../Exceptional.lean)
eliminates that first system under the two remaining projection hypotheses.
[Support425.ordinary_iff](../Support.lean) reduces the other 24 systems
to four. [ForcedSupport425.ordinary_iff](../ForcedSupport.lean) eliminates
two more. For the last two, the full search uses the symmetries in
[action.hpp](action.hpp). The [shorter replay](#replaying-the-two-short-lists)
uses only the checked changes of basis in the preceding reduction.

## Thirteen independent restrictions

For 20 of the 24 ordinary systems there is a short alternative to following
the recursive search. Let $W$ be a complete space. A product is active
if its defect belongs to $W$. Completeness implies that the span of
the active products contains every output with zero defect.

For a linear form $L$ on the full product space let its support be the
indices in the product list where $L$ takes value one. If $L$ is nonzero
on some output with zero defect, its support must contain an active
index. Otherwise $L$ vanishes on the entire active span.

Choose thirteen linear forms on defects. For **each of the 8,191 nonempty
sums**, check that its support contains the support of some such $L$.
The sum must take value one on an active defect, so it cannot vanish on
$W$. Thus the thirteen restrictions to $W$ are linearly independent.
This contradicts $\dim W=12$. [SupportRank425.rank](../SupportRank.lean)
proves the general criterion. It applies before any of the three
projection exclusions are assumed.

[SupportData.lean](../SupportData.lean) numbers the entries of $P,Q,R$
and the output from 0 through 79 in row order. A mask has one bit per
product. Lean checks all 80 entry masks against the enumerated products.
Each obstruction records a list of entries, its XOR mask and a matrix unit
on which the output part is one. In systems 5 and 7 the chosen defect forms
include sums of entries, checked by [SupportMixed.lean](../SupportMixed.lean).
The other eighteen use individual entries.

[SupportBits425.sound](../SupportBits.lean) checks all sums in parallel.
Each product supplies an 8,192-bit column marking the subsets of the
thirteen forms that sum to one at that product. Intersecting the columns
of a support gives exactly the sums that contain it. The union over all
obstructions must cover every position except possibly the empty subset.
Lean checks that the column indices recover the support masks and proves
that this calculation implies the original recursive test.

The case files contain the full certificates. The choice of forms and the process of finding obstructions
play no part in the proof.

Number the 25 systems from zero in the order of
[Separators425.residual](../Separators.lean). System 0 is exceptional.
[Support425.split](../Support.lean) checks the partition of the other
24 into systems 1–4 with 375 products in total and the following 20 with
1,512 products. The external replay still tests all 25.

| System and certificate | Products | Output obstructions |
| --- | ---: | ---: |
| [5](../SupportCase5.lean) | 97 | 470 |
| [6](../SupportCase6.lean) | 66 | 274 |
| [7](../SupportCase7.lean) | 98 | 593 |
| [8](../SupportCase8.lean) | 78 | 552 |
| [9](../SupportCase9.lean) | 71 | 362 |
| [10](../SupportCase10.lean) | 54 | 60 |
| [11](../SupportCase11.lean) | 62 | 200 |
| [12](../SupportCase12.lean) | 78 | 132 |
| [13](../SupportCase13.lean) | 77 | 347 |
| [14](../SupportCase14.lean) | 67 | 398 |
| [15](../SupportCase15.lean) | 48 | 39 |
| [16](../SupportCase16.lean) | 78 | 242 |
| [17](../SupportCase17.lean) | 51 | 21 |
| [18](../SupportCase18.lean) | 49 | 67 |
| [19](../SupportCase19.lean) | 78 | 632 |
| [20](../SupportCase20.lean) | 99 | 55 |
| [21](../SupportCase21.lean) | 68 | 291 |
| [22](../SupportCase22.lean) | 113 | 534 |
| [23](../SupportCase23.lean) | 67 | 164 |
| [24](../SupportCase24.lean) | 113 | 411 |

## Forced supports

The argument extends to systems in which some nonempty sums pass the
first test. Call a set of indices **forced** if every complete space of
dimension at most twelve has an active product in that set. Every output
obstruction above gives a forced set.

Here is a way to certify a new forced set $X$. Suppose the active products
miss $X$. Removing $X$ from each previously forced set leaves a set still
containing an active product. Apply the thirteen-form test to these smaller
sets. If all sums are covered, the space has dimension at least thirteen,
a contradiction. Thus $X$ is forced. At the root, proving that the empty
set is forced rules out the space altogether.
[SupportTree425.force](../SupportTree.lean) proves this step in Lean.

For [system 2](../SupportCase2.lean) with 77 products the first test
needs four additional forced sets. Each removes eleven products and
leaves 66 for the second test. For [system 3](../SupportCase3.lean) with
76 products, nine sets suffice. Six leave 62 products each and three
leave 64. In both systems each second test uses only output obstructions.
The root certificates import the separate proofs of the forced sets.
Lean checks both levels, including the entry masks and coverage of
every nonempty sum after each deletion.

[ForcedSupport425.split](../ForcedSupport.lean) leaves only systems 1
and 4, with 110 and 112 products respectively. The 22 unconditional
exclusions account for 1,665 of the 1,887 ordinary product entries.

## One support per system

In the two remaining systems we can specify twenty products that
a counterexample may be assumed to miss. Here “miss” means that none
of their defects belongs to the complete space. The theorem says that
if a solution exists then **some** solution misses the designated set.

| System | Products | Groups of supports | Groups excluded | Products left |
| --- | ---: | ---: | ---: | ---: |
| [1](../SupportCase1.lean) | 110 | 5 | 4 | 90 |
| [4](../SupportCase4.lean) | 112 | 19 | 18 | 92 |

Each system uses four elementary changes of basis. Each adds one
coordinate to another simultaneously in both left vectors and in both
right vectors. The fifth right coordinate stays fixed. Lean [checks
the first four permutations](../SupportCase1Action.lean) and [the
second four](../SupportCase4Action.lean) on the input vectors of every
listed product. [SupportAction425.transport](../SupportAction.lean)
proves that they preserve forced supports by transporting the whole
complete space, including the dimension bound.

To certify a group it suffices to prove one representative is forced
and exhibit paths of elementary changes to the other supports used
in the rank test. Lean checks those paths for [system 1](../SupportCase1Families.lean)
and [system 4](../SupportCase4Families.lean). In each system the rank test
succeeds once the first representative is assumed forced. All the other
representatives have their own unconditional deletion certificates.

The support used in each reduction is `first` in the corresponding
group file. Bit $j$ refers to the product at zero-based index $j$ in
[the first list](../SupportCase1Data.lean) or [the fourth list](../SupportCase4Data.lean).
[TwentySupport425.counts](../TwentySupport.lean) checks the sizes after
deletion. [SupportAction425.dimension](../SupportDimension.lean) proves
that a complete space always has dimension at least twelve, so the
“at most twelve” bound in `Forced` loses nothing. The two support tests
together are equivalent to excluding both original systems.

## Closing the two supports

[Ordinary425.excluded](../Ordinary.lean) proves the two missing supports
are forced. The [first proof](../SupportOne/Layer14.lean) and
[fourth proof](../SupportFour/Layer14.lean) use the same recursive rule.
At a node, assume that all products in its mask are absent. Delete them
from each known forced support. Prove that every nonempty sum of the
thirteen chosen defect forms contains one of the resulting supports.
The thirteen restrictions would then be independent on a space of
dimension at most twelve.

| System | Products after the first deletion | Nodes | Output obstructions | Uses of smaller subproblems before transport |
| --- | ---: | ---: | ---: | ---: |
| 1 | 90 | 60 | 5,937 | 222 |
| 4 | 92 | 25 | 8,818 | 124 |

The leaves use only full forms with a nonzero output entry. Other nodes
can also use supports proved earlier, transported by checked changes of
basis. [SupportMoves.lean](../SupportMoves.lean) supplies an additional
change for system 4. On the left it adds coordinate 2 to coordinate 3.
On the right it adds coordinate 2 to both coordinates 3 and 4, counting
from zero. This permits sharing proofs across more supports.

[SupportDecode.lean](../SupportDecode.lean) reads a list of indices
from an integer, low byte first, with each index increased by one.
For each output obstruction it reconstructs the full linear form
and checks its output entry and the support after the deletion.
[SupportBits.lean](../SupportBits.lean) checks all 8,191 nonempty
sums per node in parallel. The data and proofs are in the Lean files.
Checking the result requires no generator or external search.

## Replaying the two short lists

[Restricted425.remaining_iff](../Restricted.lean) expresses both
support conditions entirely in terms of the reduced lists.
If a complete space misses the indicated support, deleting those
products leaves its active span unchanged. Conversely, a complete
space on the shorter list stays complete on the full list, since the
active span can only grow and is always contained in the target space.

From the repository root run

```sh
bilinear/Binary425Exact/scaled/restricted.sh
```

This [script](restricted.sh) builds the Lean module and uses
[Print425Restricted.lean](../../Print425Restricted.lean) to emit the
two lists that occur in the theorem. The `--restricted` mode of
[cuts.cpp](cuts.cpp) reads the lists directly. It checks the input
sizes, the twenty output pivots and the two initial defect dimensions
(19 and 20). It runs the [recursive test](#cutting-down-the-defect-span)
with empty stabilizers, so it never prunes a branch by symmetry.
The last line on success is `Both reduced lists excluded.`

[Ordinary425.restricted](../Ordinary.lean) proves both exclusions in Lean.
The focused replay cross-checks them without using the support certificates.
The [full replay](replay.sh) also generates the product lists independently.

## Generating the finite lists

Run [replay.sh](replay.sh) from this directory or the parent. It rebuilds
all tables, aborts if any candidate survives, and checks [expected.txt](expected.txt).
C++17 with unsigned 128-bit integers and Python 3 suffice. Keep assertions
enabled. Setting CXXFLAGS to -DREVERSED reverses product order in both
final searches and disables the comparison of counters.

Every replay also checks the exceptional input list against an independent
expansion from the 40 projected products and the pure fifth column.
After `lake build Binary425Exact`, use `./replay.sh --with-lean` to compare
every product with [Lean's list](../../Print425Products.lean). The comparison
sorts the shape key, ordered multiplier pair and both input masks without
removing duplicates.

[generate.py](generate.py) stores a cubic in four bits in order of increasing
degree. A row of the last two columns takes one byte. Reduce the bottom
row by $\mathrm{GL}_2$ acting on those columns. Its entries span a line
or a plane among cubics. For a plane, take its two smallest nonzero members.
There are 50 choices before requiring both $\beta,t\beta$ to be in the
degree-one image of this row.

Each upper row may be reduced modulo $(\beta,0),(0,\beta)$ by column
shears and modulo the bottom row by a row shear. The top three reduced
rows can be put into any basis of their span followed by zero rows.
The corresponding change of the first three columns restores their
specified form. Enumerate all subspaces of dimension at most three in
this quotient. Of 7,582 lists, 105 give both required images for the
fourth coordinate.

For all $31\cdot30$ ordered pairs $c,d$ per list, [solve.cpp](solve.cpp)
uses [lifts.hpp](lifts.hpp) to generate products satisfying

$$
G(t)(u+tv)=((c+td)\cdot(u+t^2v))(x+ty).
$$

Here $u,v$ are binary vectors of length five and $x,y$ of length four.
For each nonzero $(u,v)$, a nonzero multiplier fixes $(x,y)$ uniquely
if there is a solution. For zero multiplier and zero left side all 255
nonzero left forms work, and eight basis vectors suffice for the span.
We retain only lists whose product span contains $\Delta$, detected by
20 low pivots after high-first elimination with the three defect blocks
above $xv$. This leaves 4,962 of 97,650 lists.

[canon.cpp](canon.cpp) first takes the image of the map from five
coordinates to the four coefficient vectors of $G$ together with the two
bits for $c,d$. Equal images imply equivalence under binary changes of
right basis, including when the map has a kernel. There are 3,111 images.
We also allow all changes of left basis and simultaneous substitutions
of the two variables in the homogeneous cubic and linear forms $G,l$.
Indeed a simultaneous substitution on both input pencils also transforms
the squared pencil by the same substitution, and preserves the target
space by the determinant identity in characteristic two. This leaves
**25 representatives**.

## Cutting down the defect span

For 24 representatives there are at most 113 products. [cuts.cpp](cuts.cpp)
checks whether a 12-space of defects can suffice. Suppose a successful
space $W$ exists. At any stage keep all products satisfying the equations
already imposed. If the defect span has dimension $12+t$, the equations
annihilating $W$ in this span have dimension $t$. At least 32 products are
in $W$ in the sense that their defects belong to it. For $n$ active products,
the least weight among the nonzero equations is at most

$$
\left\lfloor (n-32)2^{t-1}/(2^t-1)\right\rfloor
$$

by summing weights. Take a least weight equation, breaking ties by the
numeric mask of the products it removes. After the cut, defect dimension
drops by exactly one. If it dropped further there would be a different
nonzero equation killing all survivors, supported on a strict subset of
the removed positions. It too would kill $W$, since $W$ is spanned by
surviving defects. The surviving products must still contain $\Delta$
in their span, hence have rank $31+t$.

All lifts of a later cut by the equations already removed must respect
the earlier minimum at each ancestor. The code tests these lifts by
building the coset one equation at a time. In particular twice the new
weight must be at least the preceding weight, by comparing two lifts.
For symmetry pruning [action.hpp](action.hpp) constructs permutations
from the same linear changes as above and checks their action on both inputs.
Among successful spaces choose one whose sequence of greedy cuts is least
lexicographically by (weight, mask). A symmetry fixing all earlier cuts
cannot give a smaller current mask. On the transformed space, the greedy
sequence would then improve either here or earlier.

To reuse the list of equations, store one lift of each active nonzero
equation of weight $w$ with $2w\le n-32+E$. At the next level a desired
equation has two lifts at the current level. The lighter one uses at most
half of the deleted positions and so still satisfies the preceding bound
with the same $E$. Restrict that lift, breaking ties by mask. When more
slack is needed, regenerate the full required list by binary Gray code.
None of the 24 searches reaches dimension twelve with $\Delta$ intact.

## The exceptional 925 products

The remaining representative has $G=\beta[I_4\mid0]$, $c=e_1,d=e_2$.
There are 765 pure fifth-column products and 40 distinct nonzero
projections onto the first four columns, each with four choices of the
two extra right bits. [fifth.cpp](fifth.cpp) regenerates these 40 and
checks that their defects span dimension twelve. Of the 4,095 nonzero
equations on this span, 60 retain the full 16-dimensional target. There
are 48 viable planes of equations and no independent triple, checked
by testing each such plane against every other viable equation. Thus the
projected defect dimension is $12-d$ for $d=0,1,2$. Simultaneous binary
changes of both outer four-spaces and of both inner inputs preserving
the 40 products give 576 permutations. These extend over the free fifth
column. After symmetry there are respectively one, two and one choices
of projected space, with 40, (34 or 30), and 29 available projections.

Let $K$ be the $d$-dimensional vertical kernel in the twelve extra defect
bits. Take a basis of the pure fifth-column products allowed by $K$,
of size $s$. They belong to the full product span $Z\times W$, so we
can start a basis with them. Any two lifts of the same projection differ
by such a pure product or zero. Thus the other $32-s$ basis terms have
distinct projections. At $d=2$ we need $s\ge3$. Each nonzero vertical
defect has at most two pure products, as checked directly. It suffices to
consider planes with at least two nonzero defects occurring. All kernels
are tested for $d=0,1$.

Lean proves the dimension and subset restrictions independently of the
enumeration, for all systems.

* [ColumnProjection.lean](../ColumnProjection.lean) projects the four
  blocks using any $5\times4$ matrix with a left inverse. A basis of
  projected products gives a four-column algorithm, which needs
  [at least 26 products](../../Binary424.lean). Its span has dimension
  $16+(12-d)$, so $d\le2$.
* [FifthColumn.lean](../FifthColumn.lean) proves $s\le2d$. Each of the
  three nonzero right bit pairs forces one defect block to vanish and
  makes the output a linear function of the others. The three block
  projections together determine the defect, so their kernel dimensions
  on $K$ sum to at most $2d$.
* [FifthBasis425.required](../FifthBasis.lean) takes a basis modulo the
  pure products. Its $32-s$ projections are distinct and nonzero, and
  the projected defect and product ranks are $12-d$ and $28-d$.

### Four representatives in Lean

[Forty.lean](../Forty.lean) checks that removing the fifth column of
each listed product gives zero or one of the 40 points.
[FortyCode.lean](../FortyCode.lean) assigns 12 binary coordinates to
their defects. Each coordinate vector occurs twice, and the other
16 points have one coordinate in each of the three blocks. The
coordinates are linear in the defects. A projected defect space of
dimension $12-d$ therefore gives at least $d$ independent equations
on the twelve coordinates.

[FortyShort.lean](../FortyShort.lean) checks all $2^{12}$ choices of
an equation. The only nonzero ones deleting at most ten points are the
12 coordinate equations of weight six and their 48 sums across blocks
of weight ten. At $d=1$ we need at least 30 points, so these suffice.

At $d=2$ we need at least 28 points. Two independent equations and
their sum count the deleted positions twice, so their weights sum to
at most 24. Since $6+10+10>24$, at least two must be coordinate
equations. Of the 66 pairs, 18 fail to span every output. For each
such pair [FortyOutput.lean](../FortyOutput.lean) checks a nonzero
linear functional vanishing on every retained output. The other
48 pairs leave 29 points, and hence require $s\ge3$.

[FortyOrbit.lean](../FortyOrbit.lean) reduces the resulting 109
possibilities to four. Each reduction uses at most four elementary
transformations. Lean checks their effects on every index and proves
they preserve the fifth-column extension problem. This argument
requires no claim about the order of the full symmetry group.

| $d$ | Deleted positions as a 40-bit mask | Points left | Required number of points to choose |
| ---: | --- | ---: | ---: |
| 0 | `0x0` | 40 | 32 |
| 1 | `0x3f00` | 34 | 30 to 32 |
| 1 | `0x70921818` | 30 | 30 |
| 2 | `0x202027f01` | 29 | 28 or 29 |

### At least eleven triples

Call the 16 points with three nonzero label coordinates *triples*.
There are 16, 12, 10 and 9 available in the four rows of the table.
[FortyTriples425.eleven](../FortyTriples.lean) shows that a basis must
use **at least 11** under the two remaining projection hypotheses. Thus the
last two cases disappear, and the second can omit at most one triple.

Here is the dimension argument. Write $P$ for projection to four
columns. For each defect block $a$ let $N_a=W\cap\ker a$.
Rank-nullity applied first to $a$ and then to $P$ gives

$$
\dim a(W)+\dim P(N_a)+\dim(K\cap N_a)=12.
$$

* [FortyCost.lean](../FortyCost.lean) realizes a complete $W$ as
  the defect space of a 32-product basis. The projection exclusions
  then imply $\sum_a\dim a(W)\ge15$.
* [FifthBudget.lean](../FifthBudget.lean) bounds the pure contribution
  by $s\le\sum_a\dim(K\cap N_a)$, using the three linear output maps.
* [FortyTypes.lean](../FortyTypes.lean) partitions the other 24 points
  according to which of $x,y,x+y$ vanishes. Every lift in that class
  has the corresponding block $a$ zero. Within each class the labels
  are distinct coordinate vectors, so at most $\dim P(N_a)$ of its
  points can be chosen.

The pure terms and the selected non-triples therefore use at most
$3\cdot12-15=21$ places in the basis. The external replay below still
tests the original larger set of cases independently.

### Excluding the 40-point case

[FortyZero425.exclude](../FortyZero.lean) gives a separate proof under
the same two remaining projection hypotheses. It disposes of the entire first
row of the extension search below.

Think of the 12 coordinate labels as vertices in three colours.
Each vertex $j$ has two points and a vector $v_j$ in $\mathbb F_2^4$.
The 16 triples are edges, each joining one vertex of each colour.
[FortyGrid.lean](../FortyGrid.lean) checks the incidence data and the
actual input vectors and defect matrices.

Since $K=0$, the [section](../FortySection.lean) over the twelve
vertex defects is unique. Write $z_{ja}$ for the last column in block
$a$ of the lift of vertex $j$. A vertex is **regular** if all its
off-colour columns vanish and its own column is zero or $v_j$.
Write $B$ for the other vertices.

1. A selected point touching just one member of $B$ forces that
   vertex's columns to follow the three left input directions of the
   point. Indeed the regular vertices can only contribute along these
   directions. [Two different such points](../FortyRegular.lean)
   at the same vertex would make it regular.
2. Consequently at most $|B|$ of the points touching exactly one
   member of $B$ are selected. At most eight more can be omitted.
   [FortySolo.lean](../FortySolo.lean) checks the 4,096 subsets of
   vertices and [FortyCount.lean](../FortyCount.lean) concludes
   $|B|\le2$ or $|B|\ge6$.
3. A regular vertex can contribute at most one to the sum of the
   three block ranks. One exceptional vertex adds at most two extra
   contributions. With two exceptions the count forces a selected
   point private to each and one touching both. The shared point
   forces each to vanish in the other's block, so together they add
   at most two extra contributions. [The rank sum](../FortyCharge.lean)
   is at most 14, contradicting the required 15.
4. If $|B|\ge6$, each exception costs at least one missing vertex
   point, leaving [at least 14 selected edges](../FortyMissing.lean).
   In each block take the linear functional that vanishes on the
   four vectors of its colour and takes value one on the other eight.
   Applied to $z_{ja}$ this gives an equation vanishing on every
   selected edge. [FortyParity.lean](../FortyParity.lean) checks that
   a nonzero equation vanishing on 14 edges must vanish on all 16.
   For each of the 15 possibilities and each block it exhibits a
   nonzero output functional, corrected by defect coordinates,
   vanishing on all allowed points. This contradicts output spanning.
   Hence all three equations are zero. A single selected vertex point
   now forces regularity, so six exceptions would cost at least twelve
   omissions.

### Excluding the 34-point case

Here $K$ is a line. One vertex and its four incident edges have been
removed. There are 22 vertex points and 12 edges left. From these
34 points we omit $2+s$ to select a basis modulo the $s$ pure terms.

**Recovering a position.** Suppose a vertex point is missing, and
$a$ is the block in which that point vanishes. Its partner at the
same vertex has the same projected defect. There are other ways of
recovering this defect. Start with an edge through the vertex and
add a vertex point at each of the other two vertices. At the vertex
of colour $a$ either point suffices. At the third vertex use the
point whose block $a$ vanishes. In that block the resulting last
column is zero or the input direction of the edge at colour $a$.
[LinePlans.lean](../LinePlans.lean) checks each identity.

For a fixed projected defect there are just two lifts in $W$.
If three of these recovery plans are available, two must give the
same lift. Their allowed directions differ, forcing block $a$ to be
zero. Thus the [projected kernel](../LineRecover.lean) still contains
this coordinate vector. Including these extra vectors in the
[dimension count](../LineBudget.lean), there are at most $21-s$
vertex positions that can be accounted for. Adding the 12 edges
gives $33-s$, just one more than the number selected. **At most one
omission can be an edge or a recoverable vertex position.**

**Exhausting the omissions.** Order edges before vertex points and
minimize the first pair of omissions across all putative solutions.
[Seven changes of coordinates](../LineEnum.lean) preserving the
34 positions restrict that pair to 25 possibilities.
[LineMinimum.lean](../LineMinimum.lean) proves the minimization argument
and [LineCompletions.lean](../LineCompletions.lean) checks 2,223 ways
of completing the pair with up to two more positions. The test leaves
five masks to examine. [Four output equations](../LineReduction.lean)
exclude `0x69`, `0x99`, `0xa5` and `0x804009`. The last mask `0x24001`
omits the two points 0 and 14 and the edge 17. Indices start at zero.

**The last 31 points.** Edge 17 uses up the one extra position.
At each missing vertex point, the two recovery plans through edges
25 and 33 must give distinct lifts with nonzero last columns in the
relevant block. Their difference generates $K$. Consequently both
$Q$ and $R$ are nonzero on the line but their first rows vanish.
There must be a pure product since $s=1$. It follows that $P$ vanishes
on $K$, as [LineKernel.lean](../LineKernel.lean) proves.

Write $t_i$ for $P_{1,4}+Q_{0,4}+R_{0,4}$ on a lift of point $i$.
It is now independent of the lift. It vanishes on every edge and
equals the last entry of the first output row whenever $x_0\ne0$.
[LineEquation.lean](../LineEquation.lean) derives five equations from
edges 19, 26, 34, 28 and 35. Put $u=t_{18}, v=t_{27}, w=t_{36}, s'=t_1$.
On every selected output matrix $M$ those equations imply

$$
M_{0,4}=(u+v+w)M_{0,0}+(u+v+w+s')M_{0,1}
       +(v+w)M_{0,2}+(u+w)M_{0,3}.
$$

[LineLast.lean](../LineLast.lean) proves the same relation on pure
products. A matrix with its last column all ones and all other
entries zero violates it. This contradicts output spanning.

### External extension search

For each projected space, omit the required number of products up to the
stabilizer. The lexicographically first sorted list of omissions has
lexicographically first prefixes, since a smaller prefix under any
symmetry would improve the whole list. Retain only subsets with projected
defect and product ranks $12-d$ and $28-d$. Give each chosen projection
two unknown fifth bits. For every dependence of projected defects the
sum of extra defects must vanish modulo $K$. These are binary linear
equations in at most 64 unknown bits. For any solution, the relations
among the projected **products** must generate $4+d$ vertical dimensions
together with the pure products. First bound this rank using all basis
solutions combined. When that suffices, enumerate all distinct tuples
of relation values in the image of the solution space and test the rank
for each. The figures below count repetitions.

| $d$ | Subsets | Both ranks | Extension systems | Combined rank sufficient | Successful |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 140,102 | 118,070 | 118,070 | 0 | 0 |
| 1 | 1,403 | 1,232 | 258,300 | 1 | 0 |
| 2 | 7 | 7 | 27,195 | 0 | 0 |

This finishes the finite part of the exclusion. It is a computational
proof with replayable source. Lean verifies the reduction to 25
systems, the product lists, the recursive criterion with symmetry
pruning and the reduction to four projected cases. Under the two remaining
projection hypotheses, Lean eliminates all four. It also excludes
20 ordinary systems by [independent restrictions](#thirteen-independent-restrictions)
and two more by [forced supports](#forced-supports). It closes the final
two by [recursive support proofs](#closing-the-two-supports).
All 24 ordinary exclusions are unconditional. The external replays
remain available as independent checks.
