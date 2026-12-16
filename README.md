# Reflection of directed animals between closed half planes

## Original statement

Every site of every directed animal satisfies $0\le i\le 3j$. For every $n\ge0$, $a(n)$ equals the count at the same size using $2i\ge3j$ instead.

## Source or original work

Alain Denise, OEIS A011791, revision twenty. Jeff Sponaugle clarified the model and extended the count in December 2026.

## Definitions and assumptions

A directed animal is a finite set containing $(0,0)$. Every site has a path from the origin within the set using steps $(k,1)$ with $k\in\{0,1,2,3\}$. For $n\ge0$, let $a(n)$ count such sets of size $n+1$ with $2i\le3j$ at every site $(i,j)$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Directed animals in a half plane on the lattice with four outgoing steps

https://raw.githubusercontent.com/oeis/oeisdata/4061f521d552fb414d05d1b7d3d77ef55902cbfb/seq/A011/A011791.seq

File SHA-256: 2da61a60b1fbd71958aa9ca2b39bcfa33a28b09121efd4a703b32395740c97ab

Cone and reflection, second part of line 5

The line 2*i = 3*j is the axis of symmetry of the cone 0 <= i <= 3*j that contains all animals of L_4, so the half-plane 2*i >= 3*j gives the same numbers.
