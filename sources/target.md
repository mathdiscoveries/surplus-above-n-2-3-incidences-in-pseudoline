# Target Statement

## Definitions

A *pseudoline* is a simple closed curve in the real projective plane $\mathbb{R}P^2$ whose complement is connected. An *arrangement of $n$ pseudolines*, with $n \ge 3$ an integer, is a set of $n$ distinct pseudolines such that every two of them meet in exactly one point and cross there. Straight lines in the projective plane are a special case, but the pseudolines here need not be equivalent to straight lines. We always assume that the $n$ pseudolines do not all pass through one point.

A *vertex* is a point lying on at least two of the pseudolines. For a vertex $v$, its *multiplicity* $r_v \ge 2$ is the number of pseudolines through $v$. Put
$$M = \max_v r_v, \qquad I = \sum_v r_v,$$
where the maximum and sum are taken over all vertices $v$ of the arrangement. Counting incidences pseudoline by pseudoline shows that $I$ is also the sum, over the $n$ pseudolines, of the number of vertices on each, so $I/n$ is the average number of vertices on a pseudoline. Since every pair of pseudolines meets exactly once,
$$\sum_v r_v(r_v - 1) = n(n - 1).$$
The notation $\lceil x \rceil$ denotes the least integer at least $x$. An *absolute constant* is one that depends on neither $n$ nor the arrangement.

## Theorem

There is an absolute constant $\delta \in (0, 1)$ such that every arrangement of $n \ge 3$ pseudolines, not all through one point, with $M \le \delta n$ satisfies
$$I > \left(\frac{1}{3} + \delta\right) n^2.$$
In particular, in every such arrangement some pseudoline contains more than $(1/3 + \delta) n$ vertices, and hence at least $\lceil n/3 \rceil + 1$ vertices.
