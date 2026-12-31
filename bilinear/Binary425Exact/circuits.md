# The last dimension

This argument excludes dimension 21 for the [second product](growth.md).
Combined with [the cubic search](scaled/README.md) and the earlier
exclusions in [the overview](README.md), it gives a computer-assisted
proof of binary bilinear rank 33. This step is entirely algebraic. The earlier overlap search and the
six-label calculation below are optional.

## Lean proof

[Reduction425.fill](Reduction.lean) formalizes the support conclusion.
The proof uses [the binary residual rank bound](residual.md#the-lean-argument)
and three projection results. [One is now a theorem](NoEight.lean),
leaving [two hypotheses](README.md#what-lean-proves). It needs neither the
overlap search nor the optional independent check below.

* [Labels.lean](Labels.lean) separates the right sums of disjoint
  groups with one left label each. Thus a nonempty set with at most
  two labels has nonzero right sum. A dependency on such a set would
  contradict this after selecting the positions with a fixed minor one.
* [Moments.lean](Moments.lean) derives (1) and (2) below by comparing
  coefficients and contracting the wedge relation. In a minimal set
  with two relations, [CircuitRank.lean](CircuitRank.lean) takes the
  quotient by $V_Q$ for one circuit $Q$. The image of $\Gamma$ has
  dimension at most one in the linear case. This limits the labels on
  $P\setminus Q$ to two for any other circuit $P$ in that set.
* [LocalPlane.lean](LocalPlane.lean) reads each minor of the common
  group sum. A nonzero value must be the total right sum in at least
  two of the three groups, since two proper selections would give
  disjoint single-label groups with the same right sum. Thus there is
  only one nonzero value. Within each group it determines the selected
  subset uniquely. Every position occurs in some selection, so the
  subset is the entire group. This gives a common plane, which
  [CommonLabels.lean](CommonLabels.lean) propagates to all dependencies.
* [SingleCircuit.lean](SingleCircuit.lean) treats a circuit where the
  two weighted sums take the form $B_x=Y\otimes r$ and
  $B_y=Y\otimes s+Z\otimes r$. Choose $p$ with $Y_p=1$ and put
  $\alpha=x_p,\ \beta'=y_p$. Every entry is affine in these bits.
  Each minor through $p$ is **linear** in the bits since the two mixed
  terms cancel and $\alpha^2=\alpha$. A nonzero selection by such a
  minor has at most two labels, a contradiction. This also proves
  independence of $X,Y'$ in [the constant case](ConstantCase.lean).
* [Separation.lean](Separation.lean) uses the single-circuit result or
  [the adapted-coordinate split](Adapted.lean) to prove injectivity at
  zero. The matrix uses every alternating column and the eight words
  $Y_i g_0,Y_i g_1$, restricted to $I$. [Specialization](LastDimension.lean)
  gives full row rank over $\mathbb F_2(t)$. Extending by zero proves
  the support claim directly, without choosing a basis of relations.

## Setup

Suppose a 32-term formula exists. Use a basis minimizing the number $f$
of rank-two left factors, and let $I$ index those factors. As in
[the residual argument](residual.md), put $a_j=(x_j,y_j)$,
$b_j=(u_j,v_j)$, and
$T_j=(x_j\wedge y_j)\otimes b_j$. The span of the basis products on $I$
contains no product with rank-one left input. We have

$$
f\ge11,\quad h\ge13,\quad q_0=20-h,\quad f\ge q_0+4.
$$

Write $H$ for the matrix of **all** 60 columns with rows $T_j$, also
using $H$ for its column space. Write $p=xu$, $M=xv$, $N=yu$, $q=yv$
as matrices with one row per position and $F=p+tM+t^2 N+t^3 q$.
By the preceding results the second product has dimension 21. We have

$$
\beta H+F\Phi=g(t)\gamma(t),\qquad
\Phi=P_*H,\qquad \beta=t+t^2.
$$

For clarity, the weaker inputs here initially give only $\delta\ge2$.
In the notation of [the residual argument](residual.md), there are at
least four extras. A residual is nonzero and occurs at most twice, so
one binary dimension cannot accommodate them. The kernel calculation
there already excludes dimension 20. Factor the matrix above as in
that argument, with primitive column $g$ of degree $e$ and coefficient
words in $D$. Write $\gamma_i$ for the coefficient
rows of $\gamma$ in increasing degree, padding to degree $3-e$. Their
binary span $\Gamma$ has dimension $\delta$, and

$$
2\le\delta\le4-e,\qquad \dim H\le q_0+\delta.
$$

Using all columns here is legitimate. The factorization on a column
basis extends by binary linear combinations, preserving the coefficient
rank.

### No two distinct left factors on one right factor

The same upper bound of 21 for the second product holds on the list
of **all** nonzero lifts. Indeed the growth proof works on this list.
If it attained 22, its colon would equal $C$ and it would have a scaled
copy. The cubic proof applies unchanged, using any binary equations for
$D$ in the squaring step and using the basis output map extended by
zero elsewhere for $P_*$. The rank and dimension identities used there
do not need $D=\ker P_*$ on the larger list. A successful formula would
still give a basis of 32 products in the corresponding finite list.

Extend $H,F$ to this larger list. The matrix $\beta H+F\Phi$ still
has rank at most one, since its columns lie in the second product
and are killed by $P_*$, which maps the second product onto the twenty
outputs. The row line over $\mathbb F_2(t)$ is still spanned by
$\gamma(t)$. In a binary relation on the raw products the rows of $F$
cancel, since they are linear in the four raw blocks. Hence the same
combination of the $T_j$ vanishes. Otherwise the row line contains a
nonzero binary vector, impossible since $\delta\ge2$.

It follows that in the span of our $I$-products, at most one nonzero
product is available for each fixed right factor $b$. Indeed, suppose
$(x,y)\otimes b$ and $(x',y')\otimes b$ are distinct. Both and their
sum have rank-two left inputs by minimality and are lifts. Additivity
of the wedge rows gives $x\wedge y'+x'\wedge y=0$. Extending $x,y$
to a basis shows $x',y'$ belong to their plane and the matrix taking
$x,y$ to $x',y'$ has trace zero. Its determinant is one. Adding the
identity therefore gives determinant zero, a contradiction.

Consequently **every** residual $R_j$ of an extra is distinct. If
$L(R_j)\ne0$ this is the uniqueness argument in the residual note.
When $L(R_j)=0$, subtract the indicated core products with the same
left factor. The wedge row becomes $R_j$ and the product stays nonzero
in the span of the $I$-products. Equal residuals give identical right
factors, hence identical changed products, contradicting independence.
Four distinct nonzero residuals imply $\delta\ge3$. Now $e\le1$, and
the divisibility argument in the residual note gives that **all
coefficient words of $g$ are supported on $I$**.

We will show that $YD$ contains every word supported on $I$. If the
$T_j$ on $I$ are independent this already follows from $H\subseteq YD$.
The rest of the argument deals with dependent rows.

## Minimal dependencies of wedge rows

Work over the binary field. A circuit is a minimal dependent subset $S$
of the $T_j$ for $j\in I$. Its unique relation has all coefficients
one. Define

$$
B_S=\sum_{j\in S} a_j\otimes T_j,\qquad
V_S=\operatorname{rowspan} B_S .
$$

The dimension of $V_S$ is the affine dimension of the labels $a_j$
on $S$, because exactly the constant coefficient vectors kill the rows
on $S$. This dimension is at least two. If a single label occurs,
the right factors sum to zero, violating independence of products.
If two labels occur, sum the products within each label. Both right
sums are nonzero by independence. Equality of the resulting two simple
wedge tensors forces the same right sum, contradicting the preceding
paragraph.

The two identities
$\sum_S (x_j\otimes N_j+y_j\otimes p_j)=0$ and
$\sum_S (y_j\otimes M_j+x_j\otimes q_j)=0$
are the two components of the wedge relation with the alternating
matrix written out. Apply $\Phi$ on the second factor. For a constant
$g$ put $X=\sum_S g_j x_j$, $Y'=\sum_S g_j y_j$. Comparing the four
coefficients of the factorization above gives

$$
B_S=
\binom{X\otimes\gamma_2+Y'\otimes\gamma_0}
      {X\otimes\gamma_3+Y'\otimes\gamma_1}.
\tag{1}
$$

For $g=g_0+t g_1$ put $X_i=\sum_S g_{i,j}x_j$ and
$Y'_i=\sum_S g_{i,j}y_j$. Then

$$
B_S=Z_S
\begin{pmatrix}\gamma_2\\\gamma_1\\\gamma_0\end{pmatrix},
\qquad
Z_S=\begin{pmatrix}X_0&X_1&Y'_0\\X_1&Y'_0&Y'_1\end{pmatrix}.
\tag{2}
$$

The entries of this last array are columns of length four.
In both cases $V_S\subseteq\Gamma$.

### A minimal set with two relations

If there are at least two independent relations, choose an inclusion-minimal
index set carrying two. Its nullity is exactly two and every index occurs
in a relation, by deleting one index at a time. A basis of the two
relations partitions this set according to the three nonzero binary
column types, into groups $A,B,C$. The three nonzero relations are
on the pairwise unions.

If just two groups are nonempty, they are disjoint circuits with disjoint
row spans (zero intersection), by nullity two. This is impossible whenever
the two $V_S$ intersect nontrivially. If all three groups are nonempty,
the pairwise unions are circuits, and each group is independent. The
three group sums of the $T_j$ are the same nonzero vector $s$.
The three group spans modulo $\langle s\rangle$ sum directly, by
counting dimensions using nullity two. Thus the spans of the three
pairwise unions have common intersection exactly $\langle s\rangle$.

## Constant residual

In (1), $X,Y'$ are independent. If they were both zero then $B_S=0$.
If they spanned a line $L$, every difference of left labels would
have both columns in $L$, since the only row relation on the circuit
is the all-ones relation. Write the labels as
$(x+\alpha_j l,y+\eta_j l)$ for a generator $l$ of $L$.

If $x,y$ are independent modulo $L$, the three wedges
$x\wedge y,l\wedge y,x\wedge l$ are independent. The wedge relation
implies $\sum b_j=\sum\alpha_j b_j=\sum\eta_j b_j=0$ on the circuit,
a raw product dependence. Otherwise the labels lie in one plane. The
determinant-one condition is a nonconstant affine equation in
$\alpha_j,\eta_j$ there, leaving at most two labels, again impossible.

Independence in (1) gives $V_S=\Gamma$ for every circuit. The preceding
two-relation argument is impossible since $\dim\Gamma\ge3$.
Thus there is at most
one relation. In the dependent case $H$ has codimension one in the
words supported on $I$.
It lies in $YD$, which also contains all $Y_i g$ because $g$ belongs
to $D$. These words are supported on $I$. Applying the wedge relation
on $S$ to the four words gives $X+tY'$, which is nonzero. Hence $YD$
contains **all** words supported on $I$.

## Linear residual

Here $\delta=3$. With exactly one relation, apply it to the eight
words $Y_i g_0,Y_i g_1$. At least one result is nonzero since otherwise
(2) gives $B_S=0$. Thus these words in $YD$ make up the one missing
dimension. Assume henceforth that there are at least two independent
relations. Take the minimal set carrying two relations as above. Two disjoint circuits are impossible
because their $V_S$ have dimension at least two in the three-space
$\Gamma$. Thus all three groups occur.

### The labels in the three groups

Consider the quotient by $\langle s\rangle$. In the independent group
summands, project $B_{A\cup B}$ onto the $A$ summand in its second
factor, extending the projection linearly to the ambient quotient if
needed. The resulting matrix has rank the affine dimension of the
labels in $A$, because the only relation on this group's $T_j$ modulo
$s$ is their sum. The image of $\Gamma$ in that summand has dimension
at most one, since it kills the contribution of $V_{B\cup C}$ under
projection and $\dim V_{B\cup C}\ge2$. Thus $A$ has at most two labels.
The same holds for each group. Every pair of groups has at least three
distinct labels, since a circuit has affine dimension at least two.

Within each group sum the products with the same left label, forming
one or two products. The grouped products are independent, and their
right factors are nonzero and pairwise distinct by the single-right-factor
property. Their wedge rows are still of the form
$(x\wedge y)\otimes b$, and in each group these rows sum to $s$.
Regard $s$ as a matrix with the wedge and right factors as its two
indices. If its rank were two, every group would have two products
and all six right factors would belong to the same two-dimensional
space, which has just three nonzero elements. Thus $s$ has rank one.
In each two-label group the right factors are independent, so both
wedges coincide with the wedge factor of $s$. This also holds in
a one-label group. A nonzero decomposable wedge determines its plane.
Thus **all left labels on this set lie in one binary plane**.

### All circuits use the same plane

Every circuit is in a minimal set of nullity two. Start with that
circuit and add an inclusion-minimal set of further indices to reach
nullity two. One new index increases nullity by at most one, and two
relations exist by assumption. Removing an added index lowers nullity
by minimality. Removing an original index lowers it because that
index occurs in a relation.

Every circuit therefore has its labels in one plane. Two overlapping
circuits have the same plane since any single label has rank two. For
disjoint circuits $S,S'$, we have $V_S\cap V_{S'}\ne0$ by the dimension
bound in $\Gamma$. Express a nonzero vector in the intersection on
independent subsets of the two lists of $T_j$. Their union is dependent,
and any circuit in it must meet both sides. This forces the same plane
again. Every index appearing in a relation lies on a circuit, so one
plane suffices for all relations.

### Splitting a relation

We claim that
$$
S\mapsto (X_0,X_1)=\left(\sum_S g_{0,j}x_j,\sum_S g_{1,j}x_j\right)
$$
is injective on the binary relation space, where $S$ denotes the support.
Formula (2) holds for arbitrary relations by linearity. A nonempty
relation uses at least three labels, because it contains a circuit.

Suppose $X_0=X_1=0$. Choose coordinates on the common plane so
$Y'_0=(0,v)$ for a bit $v$. Use local names $x_j=(a_j,b_j)$,
$y_j=(c_j,d_j)$, with $a_jd_j+b_jc_j=1$. Write $e$ for the first
coordinate of $Y'_1$. Three rows of (2) give
$$
\sum_S a_jT_j=0,\qquad \sum_S b_j T_j=v\gamma_0,\qquad
\sum_S c_j T_j=e\gamma_0 .
$$
For a binary weight with zero weighted sum, both fibers are relations.
The $a_j=0$ fiber has $x_j=(0,1)$ and only two choices of $y_j$, so is
empty. All $a_j=1$. If $v=0$, split by $b_j$. In each fiber $x_j$ is
fixed, again allowing at most two labels. If $v=1$, instead split by
$c_j+e b_j$. In each fiber $b_j$ determines $c_j$, and then
$d_j=1+b_j c_j$. In all cases the fibers are empty and so is $S$.
This last step is [TwoLabels425.split](TwoLabels.lean).

On a binary basis of relations the eight words $Y_i g_0,Y_i g_1$
give rows $(X_0+tY'_0,X_1+tY'_1)$. The preceding injectivity says the
rows have full rank already at $t=0$, so a corresponding minor remains
nonzero over $\mathbb F_2(t)$. The eight words are supported on $I$ and
belong to $YD$. Their images fill the missing dimensions of $H$ in the
words supported on $I$. Thus $YD$ contains all those words.

## The common contradiction

In both cases $YD$ contains the entire $f$-space of words supported
on $I$. The words in $D$ supported on $I$ therefore belong to
$D\cap YD$. This intersection is one-dimensional since $D=\ker P_*$
and $P_*$ maps $YD$ onto the twenty outputs.

On the complement of $I$, each row of $F$ is a nonzero multiple of
the corresponding row of the matrix of $Y_i C_j$. The left vector is
a scalar times a binary vector, and squaring its entries just rescales
it. Thus $F$ has rank at least eleven on this complement since $YC=D$
and at most one of its twelve dimensions vanishes under restriction.
Its columns belong to $YD$, as do all $f$ dimensions supported on $I$.
We obtain

$$
21=\dim YD\ \ge\ 11+f\ \ge\ 22.
$$

This excludes the final dimension.

## Optional independent check using six labels

Choose a basis in this plane. Each label $a=(x,y)$ is one of the six
invertible two-by-two binary matrices. For *any* relation $\lambda$
on these positions define its eight bits

$$
z(\lambda)=(X_0,Y'_0,X_1,Y'_1),\qquad
(X_i,Y'_i)=\sum_j\lambda_j g_{i,j}a_j .
$$

This map is injective on relations supported in the plane. Indeed (2)
is linear in the relation and holds for all of them. If $z=0$, then
$\sum_j\lambda_j a_j\otimes T_j=0$. The common wedge factor can be
removed, yielding a raw dependence unless $\lambda=0$.

Two facts about the two-dimensional space of $z$ values suffice.

1. There are only six possible spaces in these coordinates. Their
   nonzero sets are pairwise disjoint.
2. For a basis of the relation space (using the two relations
   $A\cup B,A\cup C$, for instance), the two rows
   $(X_0+tY'_0,X_1+tY'_1)$ are independent over $\mathbb F_2(t)$.

Here are the complete details of the small enumeration in
[circuits.py](proof/circuits.py), run with Python 3 and assertions enabled.
For each group $i$ choose its first label $L_i$. For a second label
write it as $L_i+D_i$, and let $t_i$ be the sum of that label's wedge
rows in this group. Use $D_i=t_i=0$ for a single label. The vectors
$s$ and the nonzero $t_i$ are independent by directness modulo $s$ and
independence within each group. Stack the two matrices $B_{A\cup B}$
and $B_{A\cup C}$ vertically. Their joint column space is generated by

$$
(L_A+L_B,L_A+L_C),\quad (D_A,D_A),\quad (D_B,0),\quad (0,D_C).
$$

This follows by writing each group contribution as
$L_i\otimes s+D_i\otimes t_i$. By (2) this column space equals the
column space of the stack of the two $Z$ matrices, since the three
coefficient rows are independent.

Enumerate the unordered triples of groups from six singleton and fifteen
pair choices, rejecting any pair of groups with fewer than three labels
in their union. The order only chooses bases. Form the four generators
above and enumerate all triples spanning that same space. Retain the
overlap pattern in (2), where the lower part of each column equals the
upper part of the next, separately in each circuit. For each of the two
binary words $g_i$, the recovered pair of weighted label sums must lie
in the span of $(a,a)$ for labels in $A$, $(a,0)$ for labels in $B$ and
$(0,a)$ for labels in $C$. Impose just these necessary conditions.

The computation gives 18 cases with five grouped products and six with
six. Encode $x,y$ as two-bit integers, the label as $x+4y$, and $z$ as
the first weighted label plus sixteen times the second. The resulting
nonzero triples are

| First | Second | XOR |
| ---: | ---: | ---: |
| 66 | 191 | 253 |
| 67 | 169 | 234 |
| 86 | 131 | 213 |
| 87 | 149 | 194 |
| 106 | 171 | 193 |
| 127 | 129 | 254 |

The two-row test in item 2 just checks for a nonzero two-by-two minor
of linear polynomials in each triple.

### Counting the relations

If the whole set had nullity at least three, take an inclusion-minimal
subset with nullity three. Its relation space has three independent
coordinate functionals on the positions, since the coordinates separate
relations. Take the kernels of two of those functionals. They are
distinct planes of relations with a common nonzero relation. Each plane,
restricted to the union of its supports, gives a minimal set carrying
two relations. Indeed the omitted coordinate ensures nullity at most
two, and deleting any used position drops it further.

Both sets therefore have their left labels in one plane, necessarily the
same plane since they share a position with rank-two left factor.
Use the same basis for the two calculations. Their two $z$-spaces share
a nonzero vector and so coincide by item 1, contradicting injectivity
on relations supported in this plane. Thus the nullity is exactly two.

It follows that $H$ has codimension two in the words supported on $I$.
The two independent relations on a minimal set with nullity two give
a basis of all relations. Applied to the words $Y_i g_0,Y_i g_1$, they
give the two rows of item 2 (in the chosen plane coordinates). Hence
these words, all in $YD$ and supported on $I$, add two dimensions to
$H$. Again $YD$ contains **all** words supported on $I$.
