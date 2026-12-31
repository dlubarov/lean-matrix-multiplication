# Removing the 20-dimensional endpoint

This paper argument continues [the second product bound](growth.md).
It uses $h+d\ge29$ from the finite searches and the bound $d-4$ on
the left rank-two count. With these inputs, **the dimension of $YD$
is either 21 or 22**. The case 21 has an additional support constraint.

## Words left after subtracting crosses

Work with a basis of 32 lifts of a complete space, chosen to minimize
the number of rank-two left factors. For a basis lift
$j$, write $a_j=(x_j,y_j)$, $b_j=(u_j,v_j)$, and define

$$
m_j=[x_j v_j]\in Z/E,\qquad
T_j=(x_j\wedge y_j)\otimes b_j.
$$

In this note the subscript $j$ indexes a product. Thus the column space
of the matrix of rows $T_j$ is the binary space $H$ of the preceding
note. Put $q_0=20-h$ and let $J$ be the binary column space of the
matrix of rows $m_j$. Define
$\delta=\dim(H+J)-\dim J$.

No nonzero product with rank-one left factor can be in the
span of the basis terms having rank-two left factors. Such a product
would be a lift and could replace one of those terms. Choose $q_0$
of the basis terms as a core with $m_i$ a basis of $Z/E$. All have
both factors of rank two. Call any other basis term with rank-two left
factor an extra. The number of extras is at least

$$
(d-4)-(20-h)=h+d-24\ge5.
$$

Write $m_j=\sum_i m_{ji}m_i$ in the core basis. Elimination on the
core rows gives $\delta=\dim\langle R_j\rangle$ over the basis lifts, where

$$
R_j=T_j+\sum_i m_{ji}T_i .
$$

There is a linear map sending $T_j$ to $a_j\otimes m_j$. Indeed, contract
the alternating factor by $\ell\in X^*$, tensor with the first right
factor $u_j$ and reduce modulo $E$. The result is
$\ell(x_j)m_j$ since $x_j u_j\in E$ and $y_j u_j\equiv x_j v_j$.
Using $v_j$ instead gives $\ell(y_j)m_j$. Denote the map by $L$.
In column $i$ of the core coordinates we get

$$
L(R_j)_i=m_{ji}(a_j+a_i).
$$

## At least three dimensions remain

First suppose $L(R_j)=0$. All core terms being subtracted have
$a_i=a_j$. Subtract the same terms in the original product basis.
This changes the extra to $a_j\otimes b'_j$, with $b'_j\ne0$ by
independence, and $R_j=(x_j\wedge y_j)\otimes b'_j\ne0$. Such
changes preserve independence and the span of the terms with rank-two
left factors.

For a fixed residual $R$ with $L(R)\ne0$ at most one extra is possible.
Indeed a nonzero column of $L(R)$ forces $a_j$ uniquely. For two extras
with this same $R$, subtraction would use only core terms with that
same left factor. Equality of the residuals would then be a dependence
among the original products, since their common wedge is nonzero.

For a fixed nonzero $R$ with $L(R)=0$, at most two extras are possible.
After the changes above, their right factors are identical and the
two-dimensional left column plane is fixed by the nonzero wedge.
The left matrices in that plane span a space with every nonzero member
invertible. The first column is injective on this space, giving the
bound of two.

If $\delta\le2$, there are at most three nonzero residuals. If $L$
is nonzero on their span, at most one is in its kernel, giving at most
four extras. Otherwise five extras require all three residuals, each a
nonzero simple tensor and one the sum of the other two. They must share
one factor, since a sum with both pairs of factors independent has
rank two.

* If the right factor is shared, the three left planes lie in a common
  three-space. Indeed the sum of two nonzero wedges of disjoint planes
  has alternating matrix rank four and cannot be another simple wedge.
  First-column injectivity now gives at most three extras in total.
* If the left plane is shared, write the three right factors as
  $b_1,b_2,b_1+b_2$. Two groups must each have two extras, say the
  first two. Their left matrices span division subspaces $A_1,A_2$ of
  dimension two in the binary $2\times2$ matrices. Two such spaces
  either coincide or partition the six invertible matrices between
  their nonzero elements. To see this, if they share a nonzero member,
  normalize it to the identity. The only invertible matrices $B$ with
  $I+B$ invertible are the two permutations of order three on the
  nonzero binary vectors. This determines the space.

  If $A_1=A_2$, every matrix in that space is already available on
  $b_1+b_2$. Any independent third-group term creates a three-dimensional
  space there and hence a rank-one left product. If the spaces differ,
  the third group's left matrix belongs to one of them, say $A_1$.
  Subtracting its product with $b_1$ makes it available on $b_2$,
  enlarging $A_2$ to dimension three. This is again impossible.

Thus $\delta\ge3$. Even without minimizing the basis, the argument up
to $R_j\ne0$ shows that a list consisting of any basis has $\delta>0$.

## The Lean argument

The formalization follows the four-extra version in [circuits.md](circuits.md).
It uses [the eight-cross theorem](NoEight.lean) and the [two remaining
projection hypotheses](README.md#what-lean-proves). The optional overlap
search supplies the stronger five-extra assumption used above.

* [Minimal.lean](Minimal.lean) exchanges a basis product with any
  product whose coefficient at that position is nonzero. Minimizing
  the rank-two left count therefore gives the clean span property.
* [CrossRows.lean](CrossRows.lean) chooses a basis in $Z/E$ and
  reads $m_{ji}(a_j+a_i)$ by a functional on the row $R_j$.
  [Elimination.lean](Elimination.lean) shows that $R_j$ cannot be
  zero. In a collision on different extra positions, both products
  reduce to simple products on their original left factors.
* [EqualRows.lean](EqualRows.lean) proves that these products share
  a nonzero right factor and the same left plane. Their left sum is
  full by cleanliness. In particular their first columns are different.
  A plane over the binary field has only three nonzero vectors, so
  four extras cannot all have the same reduced row.
* [CrossRank.lean](CrossRank.lean) selects columns spanning the image
  of a binary linear residual map. Whenever its kernel words are read
  by the crosses modulo $E$, restriction to these columns preserves
  zero tests and equality tests on the reduced rows. Two distinct
  nonzero strings need at least two bits. With the shared-right
  exclusion all four strings are distinct and need at least three.
* [ResidualRank.lean](ResidualRank.lean) uses all ordered pairs of
  left indices, including the zero diagonal and the repeated minors.
  The four binary entries in positions $(0,1),(0,0),(1,1),(1,0)$
  give the coefficients in increasing degree. A zero column gives
  exactly the block identities needed to read the word on $Z/E$.
* [LiftRank.lean](LiftRank.lean) requires only that every two-by-two
  minor comparing an available row with a basis row vanish after
  injective binary linear encoding into a field. A shared right
  factor would give a nonzero binary row times the encoding of the
  mask. The minors would then force binary rank at most one.
* [Encoding.lean](Encoding.lean) identifies the encoded residual with
  the difference of words over $\mathbb F_2(t)$ and proves equality of
  the two binary ranks. [Small.lean](Small.lean) deduces the minor
  condition on every available product from the growth bound on the
  enlarged list, assuming there is no scaled copy there.
* [Endpoint.lean](Endpoint.lean) also excludes dimension 20 directly.
  Vanishing residuals put all words supported on the rank-two left
  positions into the second product. Counting the remaining positions
  gives $f\le8$, so `NoEight` alone suffices here.
* [CubicWords.lean](CubicWords.lean) applies the polynomial argument
  below. Its `generator` theorem gives the two binary coefficient words,
  including their support and membership in the first product.

## From a binary dimension to the degree of a polynomial

Use $F(t),P_*,\beta$ from [growth.md](growth.md). For a binary basis
of $H$, form the matrix with columns

$$
B(t)w=\beta w+F(t)P_*w,\qquad w\in H.
$$

Its degree is at most three and its rank over $K$ is at most
$k=\dim YD-20$. The kernel on **constant binary** words is exactly
$H\cap J$. To see this write $F(t)=p+tM+t^2 N+t^3 q$ where
$M=xv$, $N=yu$ are word maps. The constant and leading coefficients
force $pP_*w=qP_*w=0$. Evaluation at one gives $rP_*w=0$. Hence
$P_*w$ annihilates $E$ and the linear coefficient gives $w=MP_*w\in J$.
Conversely $F(t)z=\beta Mz$ for $z$ annihilating $E$ and $P_*M=I$.

Therefore the binary rank obtained by stacking the four coefficient
matrices is $\delta$. In particular $k=0$ is impossible, including on
any individual basis list.

Suppose now $k=1$ on the minimizing basis. Factor $B(t)=g(t)\gamma(t)$ over
$\mathbb F_2[t]$, with $g$ a primitive column (its entries have gcd one).
Take any nonzero column and divide by its gcd. Proportionality and
Bézout give polynomial multipliers for all the other columns. If
$e=\deg g$, the row $\gamma$ has degree at most $3-e$ and its
coefficient rows span dimension $\delta$. Consequently

$$
3\le\delta\le4-e,\qquad e\le1.
$$

Thus $YD\cap\ker P_*$ is a line generated by a **constant or linear**
binary polynomial word. Its coefficient words lie in $D$, since
$D=\ker P_*$ on a basis list.
For the full list, restriction to a basis cannot increase the rank. Thus
the lower bound of 21 also applies to that list.

## Support at rank-one inputs

Homogenize $B$ to degree three, $g$ to degree $e$ and $\gamma$ to
degree $3-e$. At most $1-e$ common linear factors divide $\gamma$,
since the dimension of its coefficient span is at least three.

At a rank-one left position $j$, the row of $H$ is zero. The row of
$F$ is divisible by the square of the linear form shared by the four
entries of $x_j+t y_j$. Therefore $g_j\gamma$ is divisible by that
square. A nonzero $g_j$ could supply at most $e$ factors and $\gamma$
at most $1-e$, a contradiction. Hence $g$ vanishes at **every** rank-one
left position. Also $F_j(t)P_*H=0$ there, so every matched block and
both cross blocks of such a position annihilate $P_*H$.

If a formula has exactly eleven rank-two left factors it already
minimizes that count. Its three zero-direction lists all saturate their
individual bounds $12-\dim P_i$. Their words span the three kernels
of projection inside $W$. A word in $D$ supported only on positions
with rank-two left factors
therefore lies in the intersection of the three component row spaces.
That intersection has dimension at most one, since $d=15$ and its
dimension costs twice as much in $d-12=3$. It follows that $g$ on
this basis is a polynomial multiple of a fixed binary word. Primitivity
then makes $g$ constant.

On this basis $g$ also vanishes at every rank-one right position,
since each of the three component row spaces vanishes on its own
zero direction. If the left factor at such a position had rank two, the
row of $H$ would be nonzero. But $g_j=0$ implies $p_j,q_j,r_j$
annihilate $P_*H$ by the constant and leading coefficients and evaluation
at one. With a rank-one right factor the first block belongs to the
span of these three labels, forcing the row of $H$ to vanish by the
linear coefficient. Thus, in the 21-dimensional case, **the eleven
terms with rank-two left factors also have rank-two right factors**.

### A constraint on the other count

In particular the right rank-two count in this case is **at least twelve**.
There is also a small split that can be used when enumerating this case.
Let $G$ define $W$ inside the external sum as in the
[overlap argument](overlap/README.md). The nonzero word $g$ in the common
intersection can be read by one binary functional $f_i$ on each of the
three colors. Take the equations $f_1+f_2$ and $f_1+f_3$ as the first
two components of $G$, extending them to a basis of the three equations.
Each color restriction has rank one or two. Any two together must have
rank three. The sorted ranks can only be $(1,2,2)$ or $(2,2,2)$.

Let $s$ be their sum. Among the 21 terms with rank-one left factor,
pure terms and terms whose two nonzero components have zero $G$-images
together span at most $2(15-s)$ dimensions. This uses the external
first-block lift in the overlap argument. The other terms all have
rank-two right factors, so at least $21-2(15-s)$ must be added to the
eleven simultaneous ones. This gives at least 12 on the right for
$(1,2,2)$ and at least 14 for $(2,2,2)$.

The rank estimate for the 21 terms is necessarily attained. For each
pair of colors, only the type with equal left factors can occur. It
adds at most the dimension of the intersection of the two images modulo
the two copies of the kernels. The sum of those dimensions is $2s-9$,
and $2(15-s)+(2s-9)=21$. Hence the three kernels must sum directly
in $E$, since adding colors in the first block cannot lose a dimension.
Every pair with a nonzero intersection must be used.
