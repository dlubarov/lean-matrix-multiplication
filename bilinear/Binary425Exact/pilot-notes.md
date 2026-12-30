## Pilot for the direct-sum case

The case $(h,d)=(14,14)$ needs six independent crosses. To reproduce
the pilot from this directory, compile [triangles.cpp](proof/triangles.cpp)
with the included [six.inc](proof/six.inc) and select seed indices
$17,114,211,\ldots$.

```sh
c++ -O3 -std=c++17 proof/triangles.cpp -o /tmp/triangles425
/tmp/triangles425 --six 17 97
```

There are 78,893 canonical four-triangle seeds. The two arguments are
the zero-based start and stride. Use `--six 0 1` to count the whole set.
This mode counts partial configurations only. It does not enumerate
completions or test the two equations on $W$.

To test directness cheaply, choose a basis among the 18 matched products.
Each dependent label must have the same color as every basis element
in its unique expansion. Otherwise its components in another color
could not sum to zero, by independence. These equalities also suffice,
since they split the basis into three disjoint groups. Merge equalities
then count colorings that put three different colors on every triangle.
Fix the first triangle to remove simultaneous permutations. As a cross-check,
the first 1,500 comparisons against a separate direct enumeration of
$6^5$ orientations per configuration all agreed.

| Matched rank | Six-triangle visits | Visits admitting directness | Direct colorings |
| ---: | ---: | ---: | ---: |
| 10 | 256 | 0 | 0 |
| 12 | 559 | 474 | 4,123 |
| 13 | 13,885 | 10,619 | 245,779 |
| 14 | 259,353 | 196,752 | 13,487,914 |

These counts come from 814 seeds. They include repeats and give no
exclusion of the full $(14,14)$ case. Before expanding all colorings,
the following bound is useful for testing how many three-component
terms must be available.

### A restriction on simultaneous rank two

This last argument is on paper. It is independent of the pilot counts.
Assume $h=d=14$. Write the two equations defining $W$ as

$$
G_1(p)+G_2(q)+G_3(r)=0,\qquad G_i:P_i\to\mathbb F_2^2,
$$

where $(P_1,P_2,P_3)=(P,Q,R)$. Let $S_i=\operatorname{im}G_i$,
$s=\sum_i\dim S_i$, $c=\dim(S_1\cap S_2\cap S_3)$, and $K_i=\ker G_i$.
Each pair of images spans the plane by surjectivity of the projections
of $W$. Let $T$ be the number of terms with both inputs of rank two.
These are precisely the terms with three nonzero components.

**Claim.** $T\ge16-2s+c$.

Factor out the subspace
$(K_1+K_2+K_3)\times(K_1\times K_2\times K_3)$ of $Z\times W$.
It has dimension $2(14-s)$ by directness and contains every pure lift.
For a two-component lift in positions $i,j$, the two images must agree
at some $z\in S_i\cap S_j$. After factoring out, the word is determined
by $z$. By the first-block table the two possible types give linear
maps of $z$ into the quotient. Their difference is a pure first-block
vector with image $z$ at both positions $i,j$ and zero elsewhere.
Here the first-block coordinates in $E$ are well defined by directness.

The six maps together can therefore contribute at most
$2\sum_{i<j}\dim(S_i\cap S_j)-c$ dimensions. Indeed, for any $z$ in
the common intersection, sum the differences for the three pairs.
Every position occurs twice, giving zero. These relations form a
$c$-dimensional subspace in the direct sum of the six domains.
Allowing all $z$ in the pair intersections only enlarges the bound.

Since $\sum_{i<j}\dim(S_i\cap S_j)=2s-6$, the pure and two-component
terms together span at most $2(14-s)+2(2s-6)-c=16+2s-c$ dimensions.
Subtracting from 32 proves the claim.

| Sorted ranks of the three restrictions | $s$ | $c$ | Minimum $T$ |
| --- | ---: | ---: | ---: |
| 1, 1, 1 | 3 | 0 | 10 |
| 0, 2, 2 or 1, 1, 2 | 4 | 0 | 8 |
| 1, 2, 2 | 5 | 1 | 7 |
| 2, 2, 2 | 6 | 2 | 6 |

For example, the first row requires four additional three-component
terms beyond the six chosen for the independent crosses. This provides
a test before doing a full rank calculation.


[check_restrictions.py](exploration/check_restrictions.py) independently
checks the dimension count on all 37 ordered triples of image subspaces
whose pairwise sums are the full plane.
