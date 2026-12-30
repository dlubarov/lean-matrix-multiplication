# Seven independent crosses with three equations

This is the computational argument for `Projection425.NoOverlapFifteen`.
Suppose a complete space $W$ has dimension 12, joint dimension $h=13$
and total projection dimension $d=15$, in the [main notation](../README.md).
Run `./overlap/replay.sh` from the parent directory to regenerate the
seven-triangle representatives and check [the recorded counts](expected.txt).
Allow about 15 minutes with Clang or GCC. Keep assertions enabled.

## Completing the projections

As in the previous seven-triangle search, choose seven independent crosses
modulo $E$. Let $E_0$ be the span of their 21 matched labels, $r=\dim E_0$
and $B$ the span of the crosses. The earlier enumeration gives
$r\in\{11,12,13\}$. Reorienting a triangle changes its cross by a
vector of $E_0$ and leaves $E_0+B$ unchanged. The seven matches in each
color span at least three dimensions. Indeed if they span $m$, the
right factors span at most $m$ dimensions. Seven independent crosses
using that color's right factors plus the $m$ independent matches all
fit in dimension $4m$, so $7+m\le4m$.

[enumerate.hpp](enumerate.hpp) builds two lists per representative.

1. Orient all seven triangles, fixing the first assignment by the global
   inner basis change. Discard an orientation when the sum of the current
   three color dimensions plus $13-r$ exceeds 15. These $13-r$ dimensions
   are still needed outside the span of **all** matched labels.
2. Extend $E_0$ to $E$ by simple generators, preserving independence of
   the seven crosses. Group all 465 simple matrices by their residue modulo
   $E_0$. Each residue has a tag, its further image in $Z/(E_0+B)$ of
   dimension $13-r$. When the dimension is one, try each residue with
   nonzero tag. When it is two, take residues with different nonzero tags.
   If the third nonzero residue in their span also contains a simple
   point, keep the pair with the two least tags. Each choice includes
   all simple points in the entire extended span.

For each combination, complete the three partial color spaces inside $E$.
Use the **external** direct sum $D=P\times Q\times R$, since different
colors can contain the same label. A simple basis exists in each color
by completeness. Group the simple points in $E$ by their cosets modulo
the initial space of each color. Enumerate additional independent cosets
until the sum of the three dimensions reaches 15. There are at most four
additions. For every newly reached coset, include all its simple points
with their correct coordinates, using all subset sums of the additions.

In any final colored space, choose the first available independent coset
at each step in the fixed order of the cosets. This greedy basis is
enumerated. Finding an earlier coset newly in the span of a color
disqualifies the current basis from being greedy. Finally require that the
chosen tags span $Z/(E_0+B)$, ensuring that the colors together fill $E$.
The counters include repeats between different choices of the core.

## Necessary rank tests

Write $W=\ker G$ for a surjection $G:D\to\mathbb F_2^3$. Write $G_i$
for its three restrictions and put $S_i=\operatorname{im}G_i$,
$K_i=\ker G_i$, $s=\sum_i\dim S_i$, $c=\dim\bigcap_i S_i$. Any pair of
images spans the three-space, by surjectivity of all projections of $W$.
Thus $s\ge5$. A lift with only one nonzero component is called pure.
All other nonzero lifts are called mixed.

To handle overlaps, lift the first blocks of pure and two-component terms
from $E$ back to $D$. Use zero, a single component in its own slot, or
the two components in their own slots, following the first-block table in
the main note. Addition $D\to E$ recovers the true first block. A rank
upper bound before addition remains an upper bound after it.

Two copies of $K_1\times K_2\times K_3$ have dimension $2(15-s)$ and
contain the pure lifts. Hence at least $32-2(15-s)=2+2s$ mixed lifts
are needed. Modulo those copies, a two-component lift in positions $i,j$
is determined by its type and the common image in $S_i\cap S_j$.
Each pair gives two linear maps on that intersection. Their difference
puts the common image in slots $i$ and $j$ of the first block, with zero
word. Summing these differences over all three pairs gives zero on the
common intersection, accounting for $c$ relations. The rank contributed
by all pure and two-component lifts is therefore at most

$$
2(15-s)+2\sum_{i<j}\dim(S_i\cap S_j)-c=12+2s-c.
$$

The [independent dimension check](../exploration/check_restrictions.py)
tests the quotient calculation for all 802 ordered triples of images
satisfying the pair condition. Thus if $t$ is the number of available
three-component lifts, $t\ge20-2s+c$. Together with the seven fixed
triangles we obtain the following necessary counts before imposing $G$.

| Available three-component lifts | 7 | 8 or 9 | At least 10 |
| --- | ---: | ---: | ---: |
| Minimum $s$ used | 7 | 6 | 5 |
| Minimum number of mixed lifts | 16 | 14 | 12 |

[overlap.cpp](overlap.cpp) enumerates the annihilator of the seven core
words in $D^*$. The desired three-dimensional equation space must have
all seven nonzero elements in this annihilator. Each element must use at
least two colors and preserve at least five mixed lifts in addition to
the seven fixed ones. These parity tests run in batches of 256 equations.

For each candidate equation and later each pair of equations, compute
the span of the allowed lifts. Dropping equations can only enlarge this
span, so it must have rank at least 32 **and contain** $\Delta$.
Pivoting on the 15 word coordinates before the 20 first-block coordinates
tests the latter condition by counting pivots in the last 20 positions.
A necessary rank of 32 can also fail before elimination finishes if
the current rank plus the number of remaining lifts falls short.

The indices of the forms add by XOR. For a successful three-space the
least nonzero index $u$ must pass, and each of the other three cosets
modulo $\langle u\rangle$ has a smaller representative $v$ with $v$ and
$v+u$ passing. The pair $u,v$ must pass the span test. All such pairs
are tried for every possible $u$. None pass.

## Results

| $r$ | Cores | Completions | Passed counts | Single tests | Single passes | Pair tests | Pair passes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 11 | 1 | 155,562,583 | 10,436,205 | 1,972,830,003 | 4,993,860 | 20,996 | 0 |
| 12 | 244 | 124,366,632 | 25,073,548 | 2,885,876,158 | 6,253,073 | 6 | 0 |
| 13 | 14,800 | 60,104,217 | 7,907,005 | 823,030,099 | 1,219,058 | 12 | 0 |
| **Total** | **15,045** | **340,033,432** | **43,416,758** | **5,681,736,260** | **12,465,991** | **21,014** | **0** |

For a sample of completions [audit.hpp](audit.hpp) enumerates all
260,865 nonzero pairs of input masks and checks the entire list of lifts,
including multiplicities. A second sample checks the 256-way mixed-count
filter against scalar parity. These are additional implementation checks.
The exclusion relies on the exhaustive search above.
