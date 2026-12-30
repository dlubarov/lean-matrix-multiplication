# A second product at length 32

Here is a restriction independent of the orbit searches. It applies to
all the lifts of a complete space, so one can test it on a partial list.
The proof builds on [The cost of a fifth column](../docs/Binary425.tex).
Lean proves the growth bounds directly for a 32-term formula in
[BinaryGrowth.lean](BinaryGrowth.lean) and for the list extended by
all available nonzero products in [Lifts.lean](Lifts.lean). The Lean
proof of the three-generator step uses a univariate argument given
[below](#a-univariate-proof-in-lean).

## Statement

Let $W$ be a complete 12-space in the [projection formulation](README.md).
Take as positions either a basis of 32 lifts or the entire list of nonzero
lifts. At each position write the coefficients as $(x,y)$ and $(v,u)$.
Write $x_i,y_i,u_j,v_j$ for the binary words read across these positions.
Over $K=\mathbb F_2(t)$ form

$$
Y=\langle x_i+t y_i\rangle_{i=1}^4,\qquad
C=\langle u_j+t v_j\rangle_{j=1}^5.
$$

Here $Y$ denotes a space of words. Products of spaces mean spans of
coordinatewise products. Write $Y^{[2]}$ for the span of squares.
Let $D$ be the binary row space of the three matched blocks $p,q,r$,
extended to $K$. Thus $D$ has dimension 12. Then

$$
YC=D,\qquad 20\le\dim YD\le22.
$$

If equality holds on the right there is a coordinatewise multiplier
$\lambda$ with $\lambda Y\subset C$ and $\dim\lambda Y=4$.
In particular, if there is no such multiplier the maximum is **21**.

In the language of lifts, the rows
$(x+t y)\otimes(p,q,r)$, one row per lift, have rank at most 22.
This follows by transposing the matrix of word products. Every sublist
satisfies the same upper bound, as does any specialization of the pencil.

## Why the first product fills the row space

Write $P_*$ for the binary output map. On the whole list one can use a
basis formula and set all additional outputs to zero. The matrix-unit
identities give, with $Y_i=x_i+t y_i$ and $C_j=u_j+t v_j$,

$$
P_*(Y_i C_j)=0,\qquad P_*(Y_i^2 C_j)=(t^2+t)E_{ij}.
$$

The twenty square products are independent. Also $Y_i C_j$ is the
corresponding entry of $p+t(p+q+r)+t^2q$, so $YC\subseteq D$.
[FirstProduct425.fills](FirstProduct.lean) verifies this equality
under the four block identities, nonzero left coefficients and the dimension
and membership assumptions on $D$. It strengthens the argument on pages
2–6 of the linked proof to rule out $\dim YC\le11$.
After the initial length estimate that argument uses only the dimension
bound on $YC$, the matrix-unit identities and the binary coefficient
words. In particular one can apply it on a basis of 32 lifts, and adding
positions can only increase the rank. This gives $YC=D$.
The square products lie in $YD$, proving the lower bound of 20.

## Expansion on the five-dimensional side

Let $V\subseteq C$ have dimension $v>0$ and write $w=\dim YV$.
We claim

$$
29v\le14w,\qquad\text{so in particular}\quad w\ge2v+1.
$$

Choose $u_0\in Y$ nonzero at every position. This is possible over an
infinite field since no left input is zero. Divide $Y$ by $u_0$, choose
a basis $1,a,b,c$ and write $T=(Y/u_0)V$. Take the largest pair
dimension among $V+aV,V+bV,V+cV$ first. Write it as $v+s$.
The four squares on $V$ still span $4v$ dimensions, by injectivity of
the original twenty products and invertibility of division by $u_0^2$.

Each of $a^2V,b^2V,c^2V$ adds at most $s$ to $T$, since multiplying the
pair span by its own generator sends the initial $V$ into $T$. Thus
$4v\le w+3s$. On the other hand $aT$ adds at most $w-v$ to $T$.
Both $b$ and $c$ send $V+aV$ into $T+aT$ by commutativity. Their images
on $T$ therefore add at most $w-v-s$ each. The square products are in
the resulting space, so $4v\le w+3(w-v)-2s$. Twice the first inequality
plus three times the second proves the claim. This is `NextProduct425.expand`.

## Three generators suffice

**Claim.** For a generic hyperplane $U\subset Y$ we have $UC=D$.

Suppose instead every hyperplane fails. Let
$S\subseteq Y^*\otimes C^*$ be the image of the dual of multiplication
$Y\otimes C\twoheadrightarrow D$, so $\dim S=12$. For a nonzero
functional $z\in Y^*$ the failure for $U=\ker z$ gives a nonzero
functional on $D$ annihilating $UC$. Its image is $z\otimes b$ for some
$b\ne0$. Take four indeterminates as the coordinates of $z$. All maximal
minors testing solvability for $b$ vanish identically, since $K$ is
infinite. Solve over $K(z)$ and clear denominators. Since the equations
are homogeneous of degree one in $z$, we can take a nonzero homogeneous
part of the polynomial vector $b(z)$.

Let $B\subseteq C^*$ be the span of the coefficient vectors of $b(z)$,
of dimension $m$. In a basis of $B$ the $m$ coordinate polynomials
$b_j(z)$ are linearly independent. The span of the coefficient tensors
of $z\otimes b(z)$ lies in $S\cap(Y^*\otimes B)$ and has dimension

$$
l=\dim\langle z_i b_j(z):1\le i\le4,\ 1\le j\le m\rangle
$$

by equality of row and column ranks. These $l$ functionals on $D$
annihilate $YB^\perp$. For $m<5$, expansion gives
$l\le12-(2(5-m)+1)=1+2m$. For $m=5$ we have $l\le12$.

The following elementary monomial count contradicts every case.

| $m$ | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Largest possible $l$ from expansion and dimension | 3 | 5 | 7 | 9 | 12 |
| Smallest $l$ from multiplying by variables | 4 | 7 | 9 | 10 | 13 |

Indeed, put the $b_j$ in echelon form for a monomial order. Their leading
monomials are distinct and of the same degree. Count the distinct
monomials obtained by multiplying each by all four variables. Two
distinct starting monomials have at most one common multiple in this
list. Subtracting at most one collision per pair proves the first four
bounds.

For five starting monomials join pairs sharing a multiple. If each has
degree at most three in this graph, there are at most seven edges, hence
at least $20-7=13$ distinct multiples. Otherwise choose a center $M$
adjacent to all four others. Its neighbors are $M z_i/z_j$ with $i\ne j$.
Each contributes one collision with the center. Two neighbors can share
a multiple only for a common numerator or a common denominator. With a
common numerator the multiple was already counted at the center. For
each denominator at most three numerators are possible. Among four
neighbors there are therefore at most three further collisions, attained
by groups of sizes three and one. This again gives at least 13.
Distinct leading monomials give independent polynomials, finishing the
claim.

### A univariate proof in Lean

Normalize the four directions to $1,a,b,c$ with the first invertible
before normalization. Write $V$ for the five-dimensional space and
$W=V+aV+bV+cV$ for the twelve-dimensional one. It suffices to find
three directions that generate $W$, with the first still invertible.
[Generators425.generate](Generators.lean) works on **any** infinite set
of parameters $r$ and uses the triple

$$
1-rc,\qquad a-r^7c,\qquad b-r^{11}c.
$$

Discard the finitely many parameters where the first direction has a
zero coordinate. If generation always fails, take a separating functional
at each of sufficiently many distinct parameters. [Interpolation.lean](Interpolation.lean)
combines them into a polynomial-valued linear map $P$ with $P(cV)\ne0$ and

$$
P(v)=X P(cv),\quad P(av)=X^7P(cv),\quad P(bv)=X^{11}P(cv)
\qquad(v\in V).
$$

Put $m=\dim P(cV)$ and $d=\dim P(W)$. A basis of $P(cV)$ with distinct
leading degrees supplies $m$ translates of $\{0,1,7,11\}$ among the
leading degrees in $P(W)$. [Degrees.lean](Degrees.lean) and
[Shifts.lean](Shifts.lean) give the following bounds. Consecutive
gaps can be capped at 12 since larger gaps never create overlaps.

| $m$ | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- |
| Lower bound for $d$ | 4 | 7 | 9 | 10 | 13 |

But the four directions send the kernel of $v\mapsto P(cv)$ on $V$
into $W\cap\ker P$. [Expansion.lean](Expansion.lean) therefore gives
$29(5-m)\le14(12-d)$, contradicting every column of the table.
[Directions.lean](Directions.lean) implements the change of directions,
and [WordGrowth.lean](WordGrowth.lean) applies the second product bound.

## The second product

Choose a generating hyperplane $U$ containing a unit $u_0$. Both
conditions are nonempty open conditions on the hyperplane. More
explicitly, avoid the finitely many hyperplanes of words vanishing at a
fixed position and then avoid their intersections inside $U$ when
selecting $u_0$. Choose a basis $1,a,b,c$ of $Y/u_0$ whose first three
span $U/u_0$, and put $V=C$, $T=D/u_0=V+aV+bV$. Order $a,b$ so that
$e=\dim(V+aV)\ge\dim(V+bV)$. Then $12\le2e-5$, so $e\ge9$.

As before $aT$ adds at most seven dimensions and $bT$ adds at most
$12-e$. Now $cT\subseteq T+aT+bT$ since $cV\subseteq T$. Hence

$$
\dim YD=\dim (T+aT+bT+cT)\le12+7+12-e\le22.
$$

At 22 we have $e=9$ and the map $T/V\to(T+aT)/T$ induced by $a$ is
injective. Choose $0\ne v\in V$ with $av\in V$, possible since $e<10$.
Then $bv,cv\in T$, and multiplication by $a$ sends both back to $T$.
By injectivity $bv,cv\in V$. Thus $\lambda=v/u_0$ satisfies
$\lambda Y\subset C$. Multiplication by $\lambda$ on $Y$ is injective,
since $\lambda y=0$ implies $y^2v=0$ and the twenty square products are
independent. This is the equality case of `NextProduct425.upper` applied
to the present spaces.

## Binary consequences

Let $k=\dim YD-20\in\{0,1,2\}$ and $\beta=t^2+t$. Write
$F(t):K^{20}\to K^n$ for the map with columns $Y_i^2 C_j$, so
$P_*F(t)=\beta I$. For each $i$ and each binary basis word $w$ of $D$,
take the column

$$
\beta Y_i w+F(t)P_*(Y_i w).
$$

All columns lie in $YD\cap\ker P_*$, of dimension $k$. Their polynomial
matrix has degree at most four. At $0,1,\infty$ (taking the degree-four
coefficient at infinity), the three resulting matrices therefore have
rank at most $k$ each. Up to the ordering of columns these are

$$
pP_*(xD),\qquad rP_*((x+y)D),\qquad qP_*(yD),
$$

where $p,q,r$ now denote the maps with the corresponding 20 word
columns, and $xD$ uses all four $x_i$. This follows by specializing
vanishing minors, with no division at the three special points.

There is also a test using the original binary input lists alone. Form
the constant word space $H$ spanned by

$$
(x_i y_j+x_j y_i)u_l,\qquad (x_i y_j+x_j y_i)v_l
\quad(i<j,\ 1\le l\le5).
$$

These words all lie in $YD$. Indeed
$Y_i p_{jl}+Y_j p_{il}=t(x_i y_j+x_j y_i)u_l$ and
$Y_i q_{jl}+Y_j q_{il}=(x_i y_j+x_j y_i)v_l$.
Using a binary basis of $H$ as columns, $\beta H+F(t)P_*H$ has rank at
most $k$. Its four coefficient matrices together have column span of
dimension at most $4k$, by evaluation at four distinct points and
interpolation.

More directly, each of $pP_*H,qP_*H,rP_*H$ has rank at most $k$
separately by specialization. The stacked map $(p,q,r)$ on the 20-dimensional output
coordinate space has rank $h$ by definition of the matched span. Hence $\dim P_*H\le20-h+3k$. Also
$\dim(H\cap\ker P_*)\le k$. We obtain the binary test

$$
\boxed{\ \operatorname{rank}_{\mathbb F_2}
\{(x\wedge y)\otimes(u,v)\text{ over all lifts}\}
=\dim H\le20-h+4k.\ }
$$

This argument works for any constant binary subspace contained in $YD$.
It gives necessary tests. It does not exclude all remaining cases.

## Testing the scaled copy by a linear system

For a 32-term formula, introduce a $4\times5$ unknown matrix $G$ over
$K$. At each position impose six homogeneous linear equations on it,

$$
(x+t y)\wedge G(u+t v)=0 .
$$

Their solutions are exactly the matrices representing multipliers with
$\lambda Y\subseteq C$. Indeed $x+t y$ is a nonzero vector at each
position, so each equation set specifies proportionality with a unique
scalar there. A nonzero solution gives a nonzero multiplier since the
five words spanning $C$ are independent. As above, its restriction to
$Y$ is injective.

**There is at most one such matrix up to scale.** Suppose two nonzero
multipliers $\lambda,\mu$ work. Their images in $C$ have intersection
of dimension at least three. Choose independent $a,a'\in Y$ with
$\lambda a=\mu b$ and $\lambda a'=\mu b'$ for $b,b'\in Y$.
Then $\lambda a b'=\lambda a'b$. The ten-product result on page 4
of the linked proof says $\operatorname{Sym}^2 Y\to D$ given by
multiplication followed by $\lambda$ is injective. Thus $ab'=a'b$
as formal quadratics. In a basis beginning with $a,a'$ this implies
$b=c a$ and $b'=c a'$ for one nonzero scalar $c$. Now
$\lambda-c\mu$ is a multiplier killing $a$, so is zero by injectivity.
This proves uniqueness. In particular **the linear system has rank 19
when $\dim YD=22$**, and rank 19 or 20 in general at length 32.

The equations are linear in $(x+t y)(u+t v)$, which is the image of
the matched word $p+t(p+q+r)+t^2q$. Hence any basis of $W$ gives the
whole constraint system. A matrix solution constant up to scale imposes
a further restriction. Comparing the constant and leading terms and
evaluating at one shows that $E$ lies in the kernel of
$x u\mapsto x\wedge G u$. This map has rank six by surjectivity of $G$,
so $h\le14$. In particular $h=d=15$ would require $G$ to vary
projectively with $t$ in the 22-dimensional case.

[The rank script](exploration/pencil.py) takes the same input masks as
the formula checker. It ignores any output column. It computes ranks
over the rational function field by polynomial elimination and checks
them independently by binary shifts. For a polynomial matrix of degree
at most $d$ and rank $r$, shift its rows by the first $N$ powers of
$t$ and take the binary rank $b$ of their coefficient lists. Then
$rN\le b\le r(N+d)$. Independent rows give the lower bound. Projection
onto $r$ independent columns is injective on the row span and gives the
upper bound by counting coefficients. Thus $\lfloor b/N\rfloor=r$
as soon as $N>rd$, for which the script uses the trivial size bound
on $r$.

On the 33-term witness the script gives $\dim D=13$, $\dim YC=13$,
$\dim YD=22$, $\dim H=9$, $\delta=2$ and no nonzero multiplier.
The length-32 implications above use $\dim D=12$ and do not apply
to that witness.
