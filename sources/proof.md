# Proof of the $I > (1/3 + \delta) n^2$ Lower Bound for Low-Multiplicity Pseudoline Arrangements

## Main Theorem

Let $\mathcal{A}$ be an arrangement of $n \ge 3$ pseudolines in the real projective plane $\mathbb{R}P^2$, not all through one point, such that every two pseudolines meet in exactly one point and cross there. Let $r_v \ge 2$ denote the multiplicity of each vertex $v$, let $M = \max_v r_v$, and let $I = \sum_v r_v$.

**Theorem.** *There is an absolute constant $\delta \in (0, 1)$ such that every arrangement of $n \ge 3$ pseudolines, not all through one point, with $M \le \delta n$ satisfies $I > (1/3 + \delta) n^2$. In particular, in every such arrangement some pseudoline contains more than $(1/3 + \delta) n$ vertices, and hence at least $\lceil n/3 \rceil + 1$ vertices.*

---

## 1. Reduction by Contradiction and Deduction of the Integer Bound

First observe how the second assertion follows from the first. Suppose $\delta \in (0, 1)$ has the stated property, and let $\mathcal{A}$ be an arrangement of $n \ge 3$ pseudolines, not all through one point, with $M \le \delta n$. Because every two pseudolines meet in one point and $n \ge 3$, there is at least one vertex, and every vertex has multiplicity at least $2$, so $M \ge 2$. Therefore $\delta n \ge M \ge 2$. Since $I$ equals the sum over the $n$ pseudolines of the number of vertices on each, some pseudoline contains at least
$$\frac{I}{n} > \left(\frac{1}{3} + \delta\right) n = \frac{n}{3} + \delta n \ge \frac{n}{3} + 2$$
vertices, and hence strictly more than $(1/3 + \delta) n$ vertices. Because $\lceil n/3 \rceil \le (n + 2)/3 < n/3 + 1$, we have $n/3 + 2 > \lceil n/3 \rceil + 1$. Thus that pseudoline contains strictly more than $\lceil n/3 \rceil + 1$ vertices, and in particular at least $\lceil n/3 \rceil + 1$ vertices.

To prove the first assertion, assume for contradiction that no $\delta \in (0, 1)$ works. Taking $\delta = 1/j \in (0, 1)$ for each integer $j \ge 2$ yields an arrangement $\mathcal{A}_j$ of $n_j \ge 3$ pseudolines in $\mathbb{R}P^2$, not all through one point, with maximum multiplicity $M_j$ and incidence count $I_j$ satisfying
$$M_j \le \frac{n_j}{j} \qquad \text{and} \qquad I_j \le \left(\frac{1}{3} + \frac{1}{j}\right) n_j^2.$$
Since $M_j \ge 2$, we have $n_j \ge j M_j \ge 2j \to \infty$ and $M_j / n_j \le 1/j \to 0$ as $j \to \infty$. We will construct a subsequence along which $\liminf_{j \to \infty} I_j / n_j^2 \ge \frac{1}{3} + 10^{-10}$, contradicting $I_j / n_j^2 \le \frac{1}{3} + \frac{1}{j}$.

---

## 2. Wiring Diagrams and Zonotopal Tilings

Fix an arrangement $\mathcal{A} = \{L_1, \dots, L_n\}$ of $n \ge 3$ pseudolines in $\mathbb{R}P^2$, not all through one point.

### Lemma 2.1 (Line at infinity avoiding all vertices)
*There exists a pseudoline $L_\infty \subset \mathbb{R}P^2$ avoiding all vertices of $\mathcal{A}$ and meeting each $L_i \in \mathcal{A}$ transversely in a single point.*

*Proof.* Because $L_1$ is a simple closed curve in $\mathbb{R}P^2$ whose complement is connected, $L_1$ is one-sided and admits an open tubular neighborhood $M_0 \subset \mathbb{R}P^2$ homeomorphic to the open Möbius band $[0, 1] \times (-1, 1) / ((0, y) \sim (1, -y))$ in which $L_1$ corresponds to $\{y = 0\}$. Since $\mathcal{A}$ has finitely many vertices, shrinking the vertical width of $M_0$ ensures that $M_0$ contains no vertices of $\mathcal{A}$ outside $L_1$. Let $v_1, \dots, v_q$ be the distinct vertices of $\mathcal{A}$ lying on $L_1$ ($2 \le q \le n - 1$). Shifting $x$ if necessary, their coordinates are $(x_1, 0), \dots, (x_q, 0)$ with $0 < x_1 < \dots < x_q < 1$. For each $r \in \{1, \dots, q\}$, let $\mathcal{A}_r := \{L_i : i \ge 2,\ v_r \in L_i\}$ ($d_r := |\mathcal{A}_r| \ge 1$) and $\mathcal{A}'_r := \mathcal{A} \setminus (\{L_1\} \cup \mathcal{A}_r)$. Choose $r_0 > 0$ small enough that the closed Euclidean disks $B_r := \{(x, y) : (x - x_r)^2 + y^2 \le r_0^2\} \subset (0, 1) \times (-1, 1)$ ($r = 1, \dots, q$) are pairwise disjoint and each $B_r$ is disjoint from the compact set $\bigcup_{L \in \mathcal{A}'_r} L$; then $B_r$ contains no vertices of $\mathcal{A}$ other than $v_r$.

Fix $r \in \{1, \dots, q\}$ and identify $B_r$ with the closed unit disk $\overline{\mathbb{D}}$ via $A_r(x, y) := ((x - x_r)/r_0, y/r_0)$, so $A_r(L_1 \cap B_r)$ is the horizontal diameter $\beta_0 = [-1, 1] \times \{0\}$. For each $L_i \in \mathcal{A}_r$, the pseudoline $L_i$ cannot lie inside the disk $B_r$ (otherwise $\mathbb{R}P^2 \setminus L_i$ would be disconnected by the Jordan curve theorem), so the closure of the connected component of $A_r(L_i \cap \mathrm{int}(B_r))$ containing $0$ is a closed simple arc $\beta_i \subset \overline{\mathbb{D}}$ through $0$ with interior in $\mathrm{int}(\overline{\mathbb{D}})$ and two distinct endpoints on $\partial \overline{\mathbb{D}}$, while $R_r := \bigcup_{L_i \in \mathcal{A}_r} (L_i \setminus \mathrm{int}_{L_i}(A_r^{-1}(\beta_i)))$ is a compact subset of $\mathbb{R}P^2$ not containing $v_r$. Because $B_r$ contains no vertices other than $v_r$, the arcs $\beta_0$ and $\beta_i$ ($L_i \in \mathcal{A}_r$) are pairwise disjoint except at $0$ and have $2(d_r + 1)$ distinct endpoints on $\partial \overline{\mathbb{D}}$. Because every two pseudolines in $\{L_1\} \cup \mathcal{A}_r$ cross at $v_r$, for any two distinct arcs $\beta, \beta'$ among them the two half-arcs of $\beta' \setminus \{0\}$ lie in opposite complementary half-disks of $\overline{\mathbb{D}} \setminus \beta$, so their endpoints on $\partial \overline{\mathbb{D}}$ are separated by those of $\beta$. Consequently, each $\beta_i$ has one endpoint in the open upper semicircle and one in the open lower semicircle of $\partial \overline{\mathbb{D}}$, and ordering the upper endpoints counterclockwise as $p_1, \dots, p_{d_r}$ (belonging to $\beta_{\sigma(1)}, \dots, \beta_{\sigma(d_r)}$), their opposite lower endpoints appear in the same counterclockwise order along the open lower semicircle. The $2(d_r + 1)$ half-arcs therefore partition $\overline{\mathbb{D}}$ into $2(d_r + 1)$ closed Jordan sectors in counterclockwise cyclic order around $0$, matching the circular sectors cut out by $[-1, 1] \times \{0\}$ and the $d_r$ straight non-horizontal diameters at angles $a \pi / (d_r + 1)$ ($a = 1, \dots, d_r$). Choosing orientation-preserving homeomorphisms from each half-arc onto the corresponding straight radius (fixing $0$) and between corresponding boundary arcs of $\partial \overline{\mathbb{D}}$ (fixing $(\pm 1, 0)$), and extending across each sector by the Jordan–Schönflies theorem, we obtain an orientation-preserving homeomorphism $h_r : \overline{\mathbb{D}} \to \overline{\mathbb{D}}$ fixing $0$ and $(\pm 1, 0)$, mapping $[-1, 1] \times \{0\}$ onto itself, and mapping each $\beta_{\sigma(a)}$ onto the straight diameter at angle $a \pi / (d_r + 1)$.

Since $R_r \cap B_r$ is compact and $0 \notin h_r(A_r(R_r \cap B_r))$, choose $\rho_r \in (0, 1/2]$ so that $\overline{D}(0, \rho_r)$ is disjoint from $h_r(A_r(R_r \cap B_r))$. Because $g_r := h_r|_{\partial \overline{\mathbb{D}}}$ is an orientation-preserving homeomorphism of $S^1$ fixing $1$ and $-1$, we may write $g_r^{-1}(e^{i\theta}) = e^{i \alpha_r(\theta)}$ for a strictly increasing continuous bijection $\alpha_r : [0, 2\pi] \to [0, 2\pi]$ fixing $0$, $\pi$, and $2\pi$. Define a homeomorphism $T_r : \overline{\mathbb{D}} \to \overline{\mathbb{D}}$ in polar coordinates by $T_r(\rho e^{i\theta}) = \rho e^{i\theta}$ for $0 \le \rho \le \rho_r$ and $T_r(\rho e^{i\theta}) = \rho \exp(i(\frac{1-\rho}{1-\rho_r}\theta + \frac{\rho-\rho_r}{1-\rho_r}\alpha_r(\theta)))$ for $\rho_r \le \rho \le 1$. Then $T_r$ fixes $[-1, 1] \times \{0\}$ pointwise, equals the identity on $\overline{D}(0, \rho_r)$, and equals $h_r^{-1}$ on $\partial \overline{\mathbb{D}}$. Hence $H_r := A_r^{-1} \circ T_r \circ h_r \circ A_r : B_r \to B_r$ is a homeomorphism equal to the identity on $\partial B_r$ that maps $L_1 \cap B_r$ onto itself, fixes $(x_r, 0)$, and maps $L_i \cap H_r^{-1}(D'_r)$ (where $D'_r := A_r^{-1}(\overline{D}(0, \rho_r))$) for each $L_i \in \mathcal{A}_r$ onto the straight non-horizontal diameter of $D'_r$ through $(x_r, 0)$ with finite inverse slope $c_i := \cot(a \pi / (d_r + 1))$. Pasting $H_1, \dots, H_q$ with the identity on $M_0 \setminus \bigcup_{r=1}^q B_r$ yields a homeomorphism $H : M_0 \to M_0$, giving new Möbius band coordinates $(x', y') = H(x, y)$ on $M_0$ in which $L_1 = \{y' = 0\}$ and each $v_r = (x_r, 0)$.

For each $i \in \{2, \dots, n\}$, let $v_{r(i)}$ be the unique vertex in $L_i \cap L_1$. The set $C := \bigcup_{i=2}^n (L_i \setminus \bigcup_{r=1}^q H^{-1}(\mathrm{int}(D'_r)))$ is compact and disjoint from $L_1$ (since $L_i \cap L_1 = \{v_{r(i)}\} \subset H^{-1}(\mathrm{int}(D'_{r(i)}))$). Hence there exists $\eta \in (0, 1)$ small enough that the open sub-band $N := \{(x', y') \in M_0 : |y'| < \eta\}$ is disjoint from $C$ and satisfies $\eta \sqrt{1 + c_i^2} < r_0 \rho_{r(i)}$ for every $i = 2, \dots, n$. Because $L_i$ misses $D'_s$ for $s \neq r(i)$ and $N \cap C = \emptyset$, in the coordinates $(x', y')$ every $L_i$ ($i \ge 2$) intersects $N$ in the single straight segment
$$L_i \cap N = \{(x_{r(i)} + c_i y', \, y') : y' \in (-\eta, \eta)\}.$$
Choose $x_0 \in [0, 1)$ such that $x_0 + \frac{1}{2} \pmod 1$ does not coincide with any vertex coordinate $x_r$ ($1 \le r \le q$), and choose $\varepsilon \in (0, \eta/3)$ satisfying $\varepsilon \pi \max_{2 \le i \le n} |c_i| < 1$. Define $L_\infty \subset N$ by
$$y' = \varepsilon \cos(\pi (x' - x_0)), \qquad x' \in [0, 1].$$
At the endpoints, $y'(1) = \varepsilon \cos(\pi - \pi x_0) = -\varepsilon \cos(\pi x_0) = -y'(0)$, so $L_\infty$ is a simple closed curve in $N$. Using the even $(3/\eta)$-Lipschitz cutoff $\chi(y') := \max(0, \min(1, (2\eta/3 - |y'|)/(\eta/3)))$, the map $(x', y') \mapsto (x', y' + \varepsilon \chi(y') \cos(\pi(x' - x_0)))$ respects $(0, y') \sim (1, -y')$, is strictly increasing in $y'$ for each fixed $x'$ (as $3\varepsilon/\eta < 1$), and equals the identity for $|y'| \ge 2\eta/3$; hence it extends by the identity outside $N$ to an ambient homeomorphism of $\mathbb{R}P^2$ carrying $L_1$ onto $L_\infty$, so $\mathbb{R}P^2 \setminus L_\infty$ is connected and $L_\infty$ is a pseudoline. It meets $L_1$ transversely only at $x' \equiv x_0 + \frac{1}{2} \pmod 1$ (which is not a vertex), misses every vertex $(x_r, 0) \in L_1$ since $\cos(\pi(x_r - x_0)) \neq 0$, and misses all vertices outside $L_1$ because $L_\infty \subset N \subset M_0$. Finally, for each $i \ge 2$, since $L_\infty \subset N$, points of $L_\infty \cap L_i = L_\infty \cap (L_i \cap N)$ correspond to zeros of $g_i(y') := y' - \varepsilon \cos(\pi(x_{r(i)} + c_i y' - x_0))$ on $(-\eta, \eta)$. Because $g_i'(y') = 1 + \varepsilon \pi c_i \sin(\pi(x_{r(i)} + c_i y' - x_0)) \ge 1 - \varepsilon \pi |c_i| > 0$ on $(-\eta, \eta)$ and $\lim_{y' \to -\eta^+} g_i(y') \le -\eta + \varepsilon < 0 < \eta - \varepsilon \le \lim_{y' \to \eta^-} g_i(y')$, $g_i$ has a unique zero $y'_i \in (-\eta, \eta)$ with $g_i'(y'_i) > 0$, so $L_\infty$ crosses $L_i$ transversely in a single point. $\square$

### Lemma 2.2 (Topological sweep / wiring diagram)
*After relabeling $L_1, \dots, L_n$, there is an ordering $v_1, \dots, v_m$ of all vertices of $\mathcal{A}$ and a sequence of permutations $\pi_0, \pi_1, \dots, \pi_m$ of $\{1, \dots, n\}$ such that $\pi_0 = (1, 2, \dots, n)$, $\pi_m = (n, n-1, \dots, 1)$, and for each $s = 1, \dots, m$, the pseudolines passing through $v_s$ form a contiguous block of length $r_{v_s}$ in $\pi_{s-1}$ in strictly increasing label order, and $\pi_s$ is obtained from $\pi_{s-1}$ by reversing that contiguous block.*

*Proof.* Cutting $\mathbb{R}P^2$ along $L_\infty$ yields a closed topological disk $\overline{D}$ (with antipodal boundary points identified) whose interior $D = \mathbb{R}P^2 \setminus L_\infty$ contains all vertices of $\mathcal{A}$. Each $L_i$ becomes a simple chord connecting two antipodal points on $\partial \overline{D}$, and every pair of chords crosses once in $D$. Choose antipodal poles $N, S \in \partial \overline{D}$ disjoint from $\bigcup_i L_i$, splitting $\partial \overline{D}$ into a left semicircle and a right semicircle. Relabel $L_1, \dots, L_n$ so that their left endpoints appear in order $1, 2, \dots, n$ from $N$ to $S$ along the left semicircle; by antipodality, their right endpoints appear in order $n, n-1, \dots, 1$ from $N$ to $S$ along the right semicircle.

A *cutpath* $\gamma \subset \overline{D}$ is a simple arc from $N$ to $S$ avoiding all vertices of $\mathcal{A}$ and crossing each chord $L_i$ transversely once. Let $\pi(\gamma)$ be the order in which $\gamma$ meets $L_1, \dots, L_n$ from $N$ to $S$. Start with $\gamma_0$ running just inside the left semicircle so that all vertices lie to the right of $\gamma_0$ and $\pi(\gamma_0) = (1, 2, \dots, n)$.

Given a cutpath $\gamma$ with at least one vertex in the open right region $D_R$ between $\gamma$ and the right semicircle, orient each chord segment in $D_R$ from its intersection $p_i \in \gamma$ toward its right endpoint on $\partial \overline{D}$. This induces a directed graph $G_R$ on the vertices in $D_R$. We claim that $G_R$ is acyclic. Suppose to the contrary that $G_R$ contains a directed cycle, and let $C$ be a simple directed cycle in $G_R$ bounding a closed disk $B \subset D_R$ that contains the minimum possible number of faces of $\mathcal{A}$.
- If at some vertex $v \in C$ the forward ray of the incoming chord of $C$ enters $\mathrm{int}(B)$, then since $B$ is compact in $D_R$ and the chord reaches $\partial \overline{D}$, this forward ray must exit $B$ at some vertex $w \in C \setminus \{v\}$. Replacing the sub-arc of $C$ from $v$ to $w$ with the chord segment from $v$ to $w$ yields a simple directed cycle bounding a proper subdisk of $B$ with strictly fewer faces, contradicting minimality.
- Otherwise, at every turn vertex of $C$ where $C$ switches from an incoming chord $L_a$ to an outgoing chord $L_b$, the forward ray of $L_a$ exits $B$ on the exterior side. Assume $C$ is oriented counterclockwise around $B$ (the clockwise case is symmetric, replacing "lowest" with "highest"). Then every turn of $C$ is a left turn (curving toward $\mathrm{int}(B)$). Among all chords contributing an edge to $C$, let $L_{\mathrm{bot}}$ be the one whose crossing point $p_{\mathrm{bot}} \in \gamma$ is lowest along $\gamma$ (closest to $S$). Choose a maximal consecutive run of edges of $C$ on $L_{\mathrm{bot}}$. At its terminal vertex $v'$, $C$ switches to another chord $L_a$ whose crossing point $p_a \in \gamma$ lies above $p_{\mathrm{bot}}$. Since $L_a$ begins above $L_{\mathrm{bot}}$ on $\gamma$ and crosses $L_{\mathrm{bot}}$ only once (at $v'$), the backward segment $L_a[p_a, v')$ lies strictly on the left (above) side of $L_{\mathrm{bot}}$, so at $v'$ the forward ray of $L_a$ crosses to the right (below) side of $L_{\mathrm{bot}}$ — a right turn, contradicting that every turn of $C$ is a left turn.

Hence $G_R$ is acyclic and therefore possesses a source vertex $v$ (in-degree $0$ in $G_R$). For every chord $L_i$ through $v$, the open segment $L_i(p_i, v)$ contains no vertices of $\mathcal{A}$. Let $L_a$ and $L_b$ be the topmost and bottommost chords through $v$ along $\gamma$, and let $R(v)$ be the closed disk bounded by $\gamma[p_a, p_b]$, $L_a[p_a, v]$, and $L_b[p_b, v]$. Any chord $L_c$ crossing $\gamma$ strictly between $p_a$ and $p_b$ enters $R(v)$ at $p_c$ and must exit $R(v)$; it cannot cross $\gamma$ again, nor can it cross $L_a(p_a, v)$ or $L_b(p_b, v)$ (which contain no vertices), so it must exit through $v$. Thus the chords through $v$ form a contiguous block in $\pi(\gamma)$. Because every pair of chords through $v$ has not yet crossed to the left of $\gamma$, their labels appear in strictly increasing order along $\gamma$. Pushing $\gamma$ across $R(v)$ and past $v$ yields a new cutpath $\gamma'$ whose permutation reverses this contiguous block and strictly reduces the number of vertices in $D_R$. Iterating $m$ times exhausts all vertices and terminates at $\pi_m = (n, n-1, \dots, 1)$. $\square$

### Lemma 2.3 (Zonotopal tiling, areas, and vertex diameters)
*Let $t_i = (i - 1/2)/n$ and $w_i = \frac{1}{n}(1, t_i) \in \mathbb{R}^2$ for $i = 1, \dots, n$. Let $\Omega = \{(x, y) \in \mathbb{R}^2 : 0 \le x \le 1,\ x^2/2 \le y \le x - x^2/2\}$. From the sweep of Lemma 2.2, each vertex $v_s$ ($s = 1, \dots, m$) determines a convex $2r_{v_s}$-gon (zonotope) $Z(v_s) \subset \Omega$ subdivided into $\binom{r_{v_s}}{2}$ parallelogram tiles $T_{i,l}$ (one for each pair $i < l$ crossing at $v_s$) with side vectors $w_i, w_l$, such that:*
1. *The zonotopes $Z(v_1), \dots, Z(v_m)$ have pairwise disjoint interiors and tile the $2n$-gon $Z_n \subset \Omega$ bounded below by the piecewise-linear interpolant of $y = x^2/2$ and above by the piecewise-linear interpolant of $y = x - x^2/2$ at the nodes $x = 0, 1/n, \dots, 1$.*
2. *Each tile $T_{i,l}$ ($i < l$) has area $(t_l - t_i)/n^2$, and the sum of tile areas equals $\mathrm{Area}(Z_n) = (n^2 - 1)/(6 n^2)$.*
3. *For every vertex $v_s$, $\mathrm{diam}(Z(v_s)) \le \sqrt{2} \, r_{v_s}/n \le \sqrt{2} \, M/n$.*

*Proof.* For each $s = 0, 1, \dots, m$, define the polygonal chain $\Gamma_s$ starting at $(0, 0)$ with consecutive step vectors $w_{\pi_s(1)}, w_{\pi_s(2)}, \dots, w_{\pi_s(n)}$. Because every $w_i$ has $x$-component $1/n > 0$, $\Gamma_s$ is the graph of a continuous piecewise-linear function $y = g_s(x)$ on $[0, 1]$ with slope $t_{\pi_s(a)}$ on $[(a-1)/n, a/n]$.
- At $s = 0$, $\pi_0 = (1, \dots, n)$ gives, at each node $x = a/n$,
  $$g_0(a/n) = \frac{1}{n} \sum_{i=1}^a \frac{i - 1/2}{n} = \frac{a^2}{2 n^2} = \frac{x^2}{2}.$$
- At $s = m$, $\pi_m = (n, \dots, 1)$ gives, at each node $x = a/n$,
  $$g_m(a/n) = \frac{1}{n} \sum_{i=n-a+1}^n \frac{i - 1/2}{n} = \frac{n^2 - (n - a)^2}{2 n^2} = x - \frac{x^2}{2}.$$
Since $x^2/2$ is convex and $x - x^2/2$ is concave, $x^2/2 \le g_0(x) \le g_m(x) \le x - x^2/2$ for all $x \in [0, 1]$ (with $g_0(x) - x^2/2 \le \frac{1}{8n^2}$ and $(x - x^2/2) - g_m(x) \le \frac{1}{8n^2}$), so $Z_n := \{(x, y) : 0 \le x \le 1,\, g_0(x) \le y \le g_m(x)\} \subset \Omega$.

At step $s \ge 1$, the permutation $\pi_s$ is obtained from $\pi_{s-1}$ by reversing a contiguous block $B_s = (i_1 < i_2 < \dots < i_r)$ occupying positions $a+1, \dots, a+r$, where $r = r_{v_s}$. Outside $[a/n, (a+r)/n]$, $g_s = g_{s-1}$. On $[a/n, (a+r)/n]$, $g_{s-1}$ rises with strictly increasing slopes $t_{i_1} < \dots < t_{i_r}$ (the lower boundary of the zonotope $Z(v_s) = P_0(v_s) + \sum_{c=1}^r [0, 1] w_{i_c}$, where $P_0(v_s) = (a/n, g_{s-1}(a/n))$), while $g_s$ rises with strictly decreasing slopes $t_{i_r} > \dots > t_{i_1}$ (the upper boundary of $Z(v_s)$). Both chains meet at $P_0(v_s)$ and $P_0(v_s) + \sum_{c=1}^r w_{i_c}$, and $g_{s-1}(x) < g_s(x)$ for all $x \in (a/n, (a+r)/n)$. Thus
$$Z(v_s) = \{(x, y) : a/n \le x \le (a+r)/n,\ g_{s-1}(x) \le y \le g_s(x)\}.$$
Because $g_0 \le g_1 \le \dots \le g_m$ pointwise on $[0, 1]$, the open interiors $\mathrm{int}(Z(v_s)) = \{(x, y) : g_{s-1}(x) < y < g_s(x)\}$ are pairwise disjoint and $\bigcup_{s=1}^m Z(v_s) = Z_n$.

Subdividing the block reversal of $B_s$ into $\binom{r}{2}$ adjacent swaps (e.g., bubble sort) produces a monotone sequence of piecewise-linear paths from the lower to the upper boundary of $Z(v_s)$, partitioning $Z(v_s)$ into $\binom{r}{2}$ parallelograms $T_{i,l}$ ($i < l$ in $B_s$) with side vectors $w_i, w_l$ and pairwise disjoint interiors. Each tile $T_{i,l}$ has area
$$\mathrm{Area}(T_{i,l}) = \det(w_i, w_l) = \det\begin{pmatrix} 1/n & 1/n \\ t_i/n & t_l/n \end{pmatrix} = \frac{t_l - t_i}{n^2}.$$
Summing over all $1 \le i < l \le n$ gives
$$\mathrm{Area}(Z_n) = \sum_{1 \le i < l \le n} \frac{l - i}{n^3} = \frac{1}{n^3} \binom{n+1}{3} = \frac{n^2 - 1}{6 n^2}.$$
Finally, since every $w_i = (1/n, t_i/n)$ lies in the first quadrant with $0 < t_i < 1$, the diameter of the zonotope $Z(v_s) = P_0(v_s) + \sum_{c=1}^r [0, 1] w_{i_c}$ is achieved by its main diagonal:
$$\mathrm{diam}(Z(v_s)) = \left\|\sum_{c=1}^r w_{i_c}\right\|_2 = \frac{1}{n} \sqrt{r^2 + \left(\sum_{c=1}^r t_{i_c}\right)^2} \le \frac{\sqrt{2} \, r}{n} \le \frac{\sqrt{2} \, M}{n}. \qquad \square$$

Notice also that every vertex $P$ of the subdivided tiling corresponds to a sign vector $\sigma(P) \in \{0, 1\}^n$ (recording which vectors $w_i$ appear in the prefix path from $(0, 0)$ to $P$), so that
$$P = \sum_{i=1}^n \sigma_i(P) w_i = \left(\frac{1}{n} \sum_{i=1}^n \sigma_i(P), \; \frac{1}{n} \sum_{i=1}^n t_i \sigma_i(P)\right),$$
and across any edge of vector $w_i$, $\sigma_i$ increases by $+1$ while all $\sigma_l$ ($l \neq i$) remain unchanged.

---

## 3. Lipschitz Partition of Unity, Absolute Continuity, and Rank-2 Determinant Density

Fix an integer $k \ge 10$ (specified explicitly in Section 6). Define the $k + 1$ piecewise-linear hat functions on $[0, 1]$ by
$$\phi_p(t) := \max\left(0, \, 1 - k \left|t - \frac{p}{k}\right|\right), \qquad p = 0, 1, \dots, k.$$
Then $\phi_p \ge 0$, each $\phi_p$ is $k$-Lipschitz on $[0, 1]$, and for every $t \in [0, 1]$,
$$\sum_{p=0}^k \phi_p(t) = 1 \qquad \text{and} \qquad \sum_{p=0}^k \frac{p}{k} \phi_p(t) = t.$$

For an $n$-pseudoline arrangement with zonotopal tiling $Z_n$ as in Lemma 2.3, define $f_p^{(n)} : Z_n \to [0, 1]$ for each $p \in \{0, \dots, k\}$ at every tiling vertex $P$ by
$$f_p^{(n)}(P) := \frac{1}{n} \sum_{i=1}^n \phi_p(t_i) \sigma_i(P),$$
and extend $f_p^{(n)}$ affinely to each parallelogram tile $T_{i,l}$ ($i < l$). Since the increment across opposite edges $w_i$ is $\phi_p(t_i)/n$ and across opposite edges $w_l$ is $\phi_p(t_l)/n$, the affine extension matches all four corners of $T_{i,l}$ and is continuous across shared edges.

### Lemma 3.1 (Tile gradients and exact determinant identity)
*On every tile $T_{i,l}$ ($1 \le i < l \le n$):*
1. *$\|\nabla f_p^{(n)}\|_2 \le 2k + 1$ for every $p \in \{0, \dots, k\}$; hence $f_p^{(n)}$ is $(2k + 1)$-Lipschitz on the convex polygon $Z_n$.*
2. *$\sum_{p=0}^k f_p^{(n)}(x, y) = x$ and $\sum_{p=0}^k \frac{p}{k} f_p^{(n)}(x, y) = y$ identically on $Z_n$.*
3. *For all $0 \le p, q \le k$,*
   $$\int_{T_{i,l}} \det\left(\nabla f_p^{(n)}, \nabla f_q^{(n)}\right) dx \, dy = \frac{1}{n^2}\left(\phi_p(t_i)\phi_q(t_l) - \phi_p(t_l)\phi_q(t_i)\right).$$
4. *For all $0 \le p < q \le k$ and $1 \le i < l \le n$, $\phi_p(t_i)\phi_q(t_l) - \phi_p(t_l)\phi_q(t_i) \ge 0$, with $\phi_p(t_l)\phi_q(t_i) = 0$ whenever $q - p \ge 2$.*

*Proof.* On $T_{i,l}$, $\nabla f_p^{(n)} = (a_p, b_p)$ is uniquely determined by $\nabla f_p^{(n)} \cdot w_i = \phi_p(t_i)/n$ and $\nabla f_p^{(n)} \cdot w_l = \phi_p(t_l)/n$, i.e., $a_p + b_p t_i = \phi_p(t_i)$ and $a_p + b_p t_l = \phi_p(t_l)$. Solving gives
$$b_p = \frac{\phi_p(t_l) - \phi_p(t_i)}{t_l - t_i}, \qquad a_p = \phi_p(t_i) - t_i b_p.$$
Since $\phi_p$ is $k$-Lipschitz with $0 \le \phi_p \le 1$ and $t_i \in [0, 1]$, we have $|b_p| \le k$ and $|a_p| \le 1 + k$, so $\|\nabla f_p^{(n)}\|_2 \le \sqrt{(k+1)^2 + k^2} \le 2k + 1$. Because $Z_n$ is convex and $f_p^{(n)}$ is continuous and piecewise affine, $f_p^{(n)}$ is $(2k+1)$-Lipschitz on $Z_n$.

Property (2) holds at every tiling vertex $P$ by $\sum_p \phi_p(t_i) = 1$ and $\sum_p \frac{p}{k}\phi_p(t_i) = t_i$, and therefore holds identically on $Z_n$ by affinity on each tile.

For (3), let $W = [w_i \;\; w_l]$ and $G = \binom{(\nabla f_p^{(n)})^T}{(\nabla f_q^{(n)})^T}$. Then $G W = \frac{1}{n}\binom{\phi_p(t_i) \;\; \phi_p(t_l)}{\phi_q(t_i) \;\; \phi_q(t_l)}$. Taking determinants yields $\det(\nabla f_p^{(n)}, \nabla f_q^{(n)}) \cdot \mathrm{Area}(T_{i,l}) = \frac{1}{n^2}(\phi_p(t_i)\phi_q(t_l) - \phi_p(t_l)\phi_q(t_i))$, and since the integrand is constant on $T_{i,l}$, this equals the integral over $T_{i,l}$.

For (4), if $q \ge p + 2$, then $\mathrm{supp}(\phi_p) \subset [(p-1)/k, (p+1)/k]$ and $\mathrm{supp}(\phi_q) \subset [(q-1)/k, (q+1)/k]$ with $p+1 \le q-1$; since $t_i < t_l$, we cannot simultaneously have $t_l \in \mathrm{supp}(\phi_p)$ and $t_i \in \mathrm{supp}(\phi_q)$, so $\phi_p(t_l)\phi_q(t_i) = 0$. If $q = p + 1$, then $\phi_p(t_l)\phi_{p+1}(t_i) > 0$ forces $p/k < t_i < t_l < (p+1)/k$, on which $\phi_p(t) = p + 1 - kt$ and $\phi_{p+1}(t) = kt - p$, giving
$$\phi_p(t_i)\phi_{p+1}(t_l) - \phi_p(t_l)\phi_{p+1}(t_i) = (p + 1 - k t_i)(k t_l - p) - (p + 1 - k t_l)(k t_i - p) = k(t_l - t_i) > 0. \qquad \square$$

Now return to our contradicting sequence $\mathcal{A}_j$ ($n = n_j \to \infty$, $M_j / n_j \to 0$). Extend each $f_p^{(n_j)}$ from $Z_{n_j}$ to $\Omega$ with the same Lipschitz constant $2k+1$ via the McShane extension $f_p^{(n_j)}(x) = \inf_{z \in Z_{n_j}} (f_p^{(n_j)}(z) + (2k+1)\|x - z\|_2)$. For each vertex $v$ of $\mathcal{A}_j$, let $x_v := P_0(v) \in Z(v) \subset \Omega$ be the lower vertex of $Z(v)$, and for each pair $i \neq l$, let $v(i, l)$ be the unique crossing vertex of $L_i$ and $L_l$. Define the nonnegative Borel measures on $\Omega$:
$$\mu_{p,q}^{(j)} := \frac{1}{n_j^2} \sum_{\substack{1 \le i, l \le n_j \\ i \neq l}} \phi_p(t_i)\phi_q(t_l) \, \delta_{x_{v(i,l)}} \qquad (0 \le p, q \le k),$$
$$\nu_{p,q}^{(j)} := \frac{1}{n_j^2} \sum_{1 \le i < l \le n_j} \left(\phi_p(t_i)\phi_q(t_l) - \phi_p(t_l)\phi_q(t_i)\right) \delta_{x_{v(i,l)}} \qquad (0 \le p < q \le k).$$
By Lemma 3.1(4), $\nu_{p,q}^{(j)} \ge 0$, and for every $p < q$,
$$\mu_{p,q}^{(j)} = \mu_{q,p}^{(j)} = \nu_{p,q}^{(j)} + \frac{2}{n_j^2} \sum_{1 \le i < l \le n_j} \phi_p(t_l)\phi_q(t_i) \, \delta_{x_{v(i,l)}} \ge \nu_{p,q}^{(j)}.$$
For each unordered pair $i < l$, the remainder
$$R(t_i, t_l) := \sum_{p=0}^k \phi_p(t_i)\phi_p(t_l) + 2 \sum_{0 \le p < q \le k} \phi_p(t_l)\phi_q(t_i) = 1 - \sum_{0 \le p < q \le k} \left(\phi_p(t_i)\phi_q(t_l) - \phi_p(t_l)\phi_q(t_i)\right)$$
satisfies $0 \le R(t_i, t_l) \le 1$, and $R(t_i, t_l) = 0$ whenever $t_l - t_i \ge 2/k$ (since no $\phi_p$ has support of width $> 2/k$, and $\phi_p(t_l)\phi_q(t_i) = 0$ for $q > p$ when $t_l - t_i \ge 1/k$). Because at most $2 n_j \cdot (2 n_j / k) = 4 n_j^2 / k$ ordered pairs $(i, l)$ satisfy $0 < |t_l - t_i| < 2/k$, we obtain
$$\sum_{p,q=0}^k \mu_{p,q}^{(j)}(\Omega) = \frac{n_j(n_j - 1)}{n_j^2}, \qquad \sum_{p,q=0}^k \mu_{p,q}^{(j)}(\Omega) - 2 \sum_{0 \le p < q \le k} \nu_{p,q}^{(j)}(\Omega) = \frac{2}{n_j^2} \sum_{i < l} R(t_i, t_l) \le \frac{4}{k}. \tag{3.1}$$

By the Arzelà–Ascoli theorem and weak-$*$ compactness of bounded Radon measures on the compact set $\Omega$, passing to a subsequence (still indexed by $j$), there exist $(2k+1)$-Lipschitz functions $f_0, \dots, f_k : \Omega \to [0, 1]$ and nonnegative Borel measures $\mu_{p,q}, \nu_{p,q}$ on $\Omega$ such that $f_p^{(n_j)} \to f_p$ uniformly on $\Omega$, $\mu_{p,q}^{(j)} \rightharpoonup \mu_{p,q}$, and $\nu_{p,q}^{(j)} \rightharpoonup \nu_{p,q}$ weakly on $\Omega$.

### Lemma 3.2 (Absolute continuity and vanishing on $\partial \Omega$)
*Every limiting measure $\mu_{p,q}$ ($0 \le p, q \le k$), and hence every $\nu_{p,q} \le \mu_{p,q}$, is absolutely continuous with respect to two-dimensional Lebesgue measure on $\Omega$. In particular, $\mu_{p,q}(\partial \Omega) = 0$ and $\nu_{p,q}(\partial \Omega) = 0$.*

*Proof.* Consider the total pair measure $\mu_{\mathrm{tot}}^{(j)} := \sum_{p,q=0}^k \mu_{p,q}^{(j)} = \frac{1}{n_j^2} \sum_{i \neq l} \delta_{x_{v(i,l)}}$, which converges weakly to $\mu_{\mathrm{tot}} := \sum_{p,q} \mu_{p,q}$. Fix any cutoff $\eta > 0$ and decompose $\mu_{\mathrm{tot}}^{(j)} = \alpha_\eta^{(j)} + \beta_\eta^{(j)}$, where $\alpha_\eta^{(j)}$ sums over ordered pairs with $|t_l - t_i| \ge \eta$ and $\beta_\eta^{(j)}$ sums over pairs with $0 < |t_l - t_i| < \eta$.
- The number of ordered pairs with $0 < |t_l - t_i| < \eta$ is at most $2 \eta n_j^2$, so $\beta_\eta^{(j)}(\Omega) \le 2\eta$ for all $j$.
- For every ordered pair $(i, l)$ counted in $\alpha_\eta^{(j)}$, the tile $T_{\min(i,l), \max(i,l)}$ has area $|t_l - t_i|/n_j^2 \ge \eta / n_j^2$ and lies within distance $\sqrt{2} M_j / n_j$ of $x_{v(i,l)}$. Let $K \subset U \subset \mathbb{R}^2$ with $K$ compact and $U$ open, and set $d := \mathrm{dist}(K, \mathbb{R}^2 \setminus U) > 0$. For $j$ large enough that $\sqrt{2} M_j / n_j < d$, every pair $(i, l)$ with $x_{v(i,l)} \in K$ has its tile completely inside $U$. Since each tile corresponds to two ordered pairs $(i, l)$ and $(l, i)$ and distinct tiles have disjoint interiors inside $Z_{n_j} \subset \Omega$,
  $$\alpha_\eta^{(j)}(K) \le \frac{2}{\eta} \sum_{T_{i,l} \subset U} \mathrm{Area}(T_{i,l}) \le \frac{2}{\eta} \mathrm{Leb}(U).$$
Passing to a further subsequence along which $\alpha_\eta^{(j)} \rightharpoonup \alpha_\eta$ and $\beta_\eta^{(j)} \rightharpoonup \beta_\eta$, we get $\mu_{\mathrm{tot}} = \alpha_\eta + \beta_\eta$, $\beta_\eta(\Omega) \le 2\eta$, and $\beta_\eta \ge 0$. Let $K \subset \Omega$ be compact and $U \supset K$ open. Choose an open set $V$ with compact closure such that $K \subset V \subset \overline{V} \subset U$. The bound above, applied to the compact set $\overline{V} \cap \Omega$, gives $\alpha_\eta^{(j)}(V \cap \Omega) \le \frac{2}{\eta}\mathrm{Leb}(U)$ for all large $j$. Since $V \cap \Omega$ is open in $\Omega$, Portmanteau's theorem gives $\alpha_\eta(K) \le \alpha_\eta(V \cap \Omega) \le \liminf_{j \to \infty} \alpha_\eta^{(j)}(V \cap \Omega) \le \frac{2}{\eta}\mathrm{Leb}(U)$. Taking the infimum over $U$ and using inner regularity, we get $\alpha_\eta \le \frac{2}{\eta} \mathrm{Leb}$. Therefore, for any Borel set $E \subset \Omega$ with $\mathrm{Leb}(E) = 0$,
$$\mu_{\mathrm{tot}}(E) = \alpha_\eta(E) + \beta_\eta(E) = 0 + \beta_\eta(E) \le 2\eta.$$
Letting $\eta \downarrow 0$ gives $\mu_{\mathrm{tot}}(E) = 0$, so $\mu_{\mathrm{tot}} \ll \mathrm{Leb}$. Since $0 \le \mu_{p,q} \le \mu_{\mathrm{tot}}$ and $\mathrm{Leb}(\partial \Omega) = 0$, every $\mu_{p,q}$ and $\nu_{p,q}$ is absolutely continuous and assigns mass $0$ to $\partial \Omega$. $\square$

### Lemma 3.3 (Rank-2 Jacobian density and non-degeneracy)
*By Rademacher's theorem, $v_p(x) := \nabla f_p(x) \in \mathbb{R}^2$ exists for Lebesgue-almost every $x \in \mathrm{int}(\Omega)$ and all $p \in \{0, \dots, k\}$. For all $0 \le p < q \le k$,*
$$\nu_{p,q} = \det(v_p(x), v_q(x)) \, dx \qquad \text{on } \Omega,$$
*and $\det(v_p(x), v_q(x)) \ge 0$ for a.e. $x \in \Omega$. Moreover, setting $\tilde\rho_{p,q}(x) := |\det(v_p(x), v_q(x))|$ for $p \neq q$, $\tilde\rho_{p,p}(x) := 0$, and $Z(x) := \sum_{p,q=0}^k \tilde\rho_{p,q}(x)$:*
1. *For a.e. $x \in \Omega$, $\sum_{p=0}^k v_p(x) = (1, 0)$, $\sum_{p=0}^k \frac{p}{k} v_p(x) = (0, 1)$, and $Z(x) \ge 2$.*
2. *$\mu_{p,q} \ge \tilde\rho_{p,q}(x) \, dx$ for all $0 \le p, q \le k$,*
   $$1 - \frac{4}{k} \le \int_\Omega Z(x) \, dx \le 1, \qquad \text{and} \qquad \sum_{p,q=0}^k \left\|\mu_{p,q} - \tilde\rho_{p,q} \, dx\right\|_{\mathrm{TV}} \le \frac{4}{k}.$$

*Proof.* Fix $\chi \in C_c^\infty(\mathrm{int}(\Omega))$ and $0 \le p < q \le k$. Because $\mathrm{dist}(\mathrm{supp}(\chi), \partial \Omega) > 0$ and $Z_{n_j}$ approaches $\Omega$ within $O(n_j^{-2})$, we have $\mathrm{supp}(\chi) \subset Z_{n_j}$ for all sufficiently large $j$. On every tile $T_{i,l}$ ($i < l$), $\det(\nabla f_p^{(n_j)}, \nabla f_q^{(n_j)})$ is a nonnegative constant whose integral equals $w_{i,l} := \frac{1}{n_j^2}(\phi_p(t_i)\phi_q(t_l) - \phi_p(t_l)\phi_q(t_i)) \ge 0$ by Lemma 3.1(3)–(4), and every point of $T_{i,l}$ is within $\sqrt{2} M_j / n_j$ of $x_{v(i,l)}$. Therefore
$$\left|\int_\Omega \chi \, d\nu_{p,q}^{(j)} - \int_\Omega \chi \det\left(\nabla f_p^{(n_j)}, \nabla f_q^{(n_j)}\right) dx\right| \le \|\nabla \chi\|_\infty \frac{\sqrt{2} M_j}{n_j} \sum_{i < l} w_{i,l} \le \|\nabla \chi\|_\infty \frac{\sqrt{2} M_j}{n_j} \to 0.$$
Next, for any Lipschitz functions $u, v$ on $\mathrm{int}(\Omega)$, the identity $\det(\nabla u, \nabla v) = \partial_x(u \, \partial_y v) - \partial_y(u \, \partial_x v)$ holds in the sense of distributions (verified by standard mollification and passage to the $L^\infty$ weak-$*$ limit of gradients), so integration by parts yields
$$\int_\Omega \chi \det\left(\nabla f_p^{(n_j)}, \nabla f_q^{(n_j)}\right) dx = -\int_\Omega f_p^{(n_j)} \left(\partial_x \chi \, \partial_y f_q^{(n_j)} - \partial_y \chi \, \partial_x f_q^{(n_j)}\right) dx.$$
Since $f_p^{(n_j)} \to f_p$ uniformly on $\Omega$ while $\|\nabla f_q^{(n_j)}\|_\infty \le 2k + 1$ implies $\nabla f_q^{(n_j)} \rightharpoonup^* \nabla f_q$ weak-$*$ in $L^\infty(\Omega)$, the right-hand side converges as $j \to \infty$ to
$$-\int_\Omega f_p \left(\partial_x \chi \, \partial_y f_q - \partial_y \chi \, \partial_x f_q\right) dx = \int_\Omega \chi \det(\nabla f_p, \nabla f_q) \, dx.$$
Meanwhile, the left-hand side converges to $\int_\Omega \chi \, d\nu_{p,q}$. Since $\nu_{p,q}(\partial \Omega) = 0$ by Lemma 3.2, we deduce $\nu_{p,q} = \det(v_p(x), v_q(x)) \, dx$ on $\Omega$. Because $\nu_{p,q} \ge 0$, $\det(v_p(x), v_q(x)) \ge 0$ for a.e. $x \in \Omega$, so $\tilde\rho_{p,q}(x) = \det(v_p(x), v_q(x))$ for $p < q$ and $\tilde\rho_{p,q}(x) = \det(v_q(x), v_p(x))$ for $p > q$.

By Lemma 3.1(2) and uniform convergence on compact subsets of $\mathrm{int}(\Omega)$, $\sum_{p=0}^k f_p(x, y) = x$ and $\sum_{p=0}^k \frac{p}{k} f_p(x, y) = y$ identically on $\mathrm{int}(\Omega)$. Differentiating at any point $x \in \mathrm{int}(\Omega)$ where all $f_p$ are differentiable yields $\sum_{p=0}^k v_p(x) = (1, 0)$ and $\sum_{p=0}^k \frac{p}{k} v_p(x) = (0, 1)$. Taking the determinant of these two sums gives
$$1 = \det\left(\sum_{p=0}^k v_p(x), \sum_{q=0}^k \frac{q}{k} v_q(x)\right) = \sum_{0 \le p < q \le k} \frac{q - p}{k} \det(v_p(x), v_q(x)) \le \sum_{0 \le p < q \le k} \det(v_p(x), v_q(x)) = \frac{1}{2} Z(x),$$
proving $Z(x) \ge 2$ a.e. Finally, $\mu_{p,q}^{(j)} \ge \nu_{p,q}^{(j)}$ for $p < q$ passes to $\mu_{p,q} \ge \tilde\rho_{p,q} \, dx$ for all $p, q$, and passing (3.1) to the limit $j \to \infty$ (using $\nu_{p,q}(\partial \Omega) = 0$) gives $1 - 4/k \le \int_\Omega Z(x) \, dx \le 1$ and
$$\sum_{p,q=0}^k \left\|\mu_{p,q} - \tilde\rho_{p,q} \, dx\right\|_{\mathrm{TV}} = \sum_{p,q=0}^k \mu_{p,q}(\Omega) - \int_\Omega Z(x) \, dx = 1 - \int_\Omega Z(x) \, dx \le \frac{4}{k}. \qquad \square$$

---

## 4. Isotropic Position and the Quantitative Fourier Angular Inequality

### Lemma 4.1 (Unique continuous isotropic position)
*Let $U := \{(v_0, \dots, v_k) \in (\mathbb{R}^2)^{k+1} : \mathrm{span}\{v_0, \dots, v_k\} = \mathbb{R}^2\}$. For every $v = (v_0, \dots, v_k) \in U$, the functional*
$$F_v(S) := \sum_{p=0}^k \sqrt{v_p^T S v_p}$$
*attains a unique global minimum $S(v)$ on the manifold $\mathcal{M} := \{S \in \mathbb{R}^{2 \times 2} : S = S^T \succ 0,\ \det S = 1\}$. The map $v \mapsto G(v) := S(v)^{1/2} \in \mathrm{SL}_2(\mathbb{R})$ is continuous on $U$, and the transformed vectors $w_p = G(v) v_p$ satisfy*
$$\sum_{\substack{p=0 \\ w_p \neq 0}}^k \|w_p\|_2 \, e^{2 i \tilde a_p} = 0,$$
*where $\tilde a_p \in [0, \pi)$ is the undirected angle of the line spanned by $w_p$ (so $w_p = \pm \|w_p\|_2 (\cos \tilde a_p, \sin \tilde a_p)$).*

*Proof.* First check coercivity: for $v \in U$, $c(v) := \inf_{\|e\|_2 = 1} \sum_{p=0}^k |v_p \cdot e| > 0$. If $S \in \mathcal{M}$ has eigenvalues $\lambda \ge 1 \ge \lambda^{-1}$ with top unit eigenvector $e$, then $\sqrt{v_p^T S v_p} \ge \sqrt{\lambda} |v_p \cdot e|$, so $F_v(S) \ge \sqrt{\lambda} \, c(v) \to \infty$ as $\lambda \to \infty$. Because $F_v$ is continuous and coercive on the closed subset $\mathcal{M}$, a global minimizer exists.

For uniqueness, note that any two matrices $S_0, S_1 \in \mathcal{M}$ are joined by the smooth curve $S(t) = S_0^{1/2} e^{t H} S_0^{1/2} \in \mathcal{M}$ ($t \in [0, 1]$), where $H = \log(S_0^{-1/2} S_1 S_0^{-1/2})$ is traceless symmetric ($H \neq 0$ if $S_1 \neq S_0$). Write $u_p = S_0^{1/2} v_p$. In an orthonormal eigenbasis of $H = \mathrm{diag}(\lambda, -\lambda)$ ($\lambda > 0$), each nonzero $u_p = (a, b)$ gives $r_p(t) := \sqrt{u_p^T e^{tH} u_p} = \sqrt{a^2 e^{\lambda t} + b^2 e^{-\lambda t}}$, whose second derivative is
$$r_p''(t) = \frac{\lambda^2 \left((a^2 e^{\lambda t} + b^2 e^{-\lambda t})^2 + 4 a^2 b^2\right)}{4 r_p(t)^3} > 0.$$
Summing over $p$ shows $\frac{d^2}{dt^2} F_v(S(t)) > 0$ for all $t \in \mathbb{R}$, so the global minimizer $S(v)$ is strictly unique.

For continuity, if $v^{(m)} \to v \in U$, then $c(v^{(m)}) \ge \frac{1}{2} c(v) > 0$ for large $m$ and $F_{v^{(m)}}(S(v^{(m)})) \le F_{v^{(m)}}(I) \to F_v(I)$, so $\{S(v^{(m)})\}$ lies in a compact subset of $\mathcal{M}$; every limit point minimizes $F_v$ and hence equals $S(v)$. Taking the unique positive definite square root $G(v) = S(v)^{1/2}$ preserves continuity.

Finally, at $S_0 = S(v)$, setting $w_p = G(v) v_p$ and differentiating $t \mapsto \sum_p \sqrt{w_p^T e^{tH} w_p}$ at $t = 0$ for every traceless symmetric $H$ gives
$$0 = \frac{1}{2} \sum_{\substack{p=0 \\ w_p \neq 0}}^k \frac{w_p^T H w_p}{\|w_p\|_2}.$$
Choosing $H = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ yields $\sum \|w_p\|_2 \cos(2\tilde a_p) = 0$, and choosing $H = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ yields $\sum \|w_p\|_2 \sin(2\tilde a_p) = 0$. $\square$

### Lemma 4.2 (Isotropic Fourier angular inequality and quantitative stability)
*Let $\nu$ be any Borel probability measure on $[0, \pi)$ in isotropic position, meaning $\hat\nu_1 := \int_0^\pi e^{-2 i a} \, d\nu(a) = 0$. Set $\hat\nu_m := \int_0^\pi e^{-2 i m a} \, d\nu(a)$ for $m \in \mathbb{Z}$, and*
$$Z_\nu := \iint_{[0,\pi)^2} |\sin(a - b)| \, d\nu(a) \, d\nu(b).$$
*Define the probability measure $d\mathbb{P}_\nu(a, b) := Z_\nu^{-1} |\sin(a - b)| \, d\nu(a) \, d\nu(b)$ on $[0, \pi)^2$, and put*
$$\eta_\nu := \mathbb{E}_{\mathbb{P}_\nu}[-\cos(2(a - b))] - \frac{1}{3}.$$
*Then:*
1. *$\frac{4}{3\pi} \le Z_\nu \le \frac{2}{\pi}$.*
2. *$\eta_\nu \ge \frac{2}{3} \sum_{m=2}^\infty \frac{|\hat\nu_m|^2}{m^2} \ge 0$, and in particular $\mathbb{E}_{\mathbb{P}_\nu}[\cos^2(a - b)] = \frac{1}{3} - \frac{1}{2}\eta_\nu \le \frac{1}{3}$.*
3. *For every $\varepsilon \in (0, \pi/24)$, define the continuous function $\psi_\varepsilon : \mathbb{R}/\pi\mathbb{Z} \to [0, 1]$ by*
   $$\psi_\varepsilon(u) := \min\left(1, \sum_{c \in \{\pi/2, \pi/3, 2\pi/3\}} 2 \max\left(0, 1 - \frac{\mathrm{dist}_{\mathbb{R}/\pi\mathbb{Z}}(u, c)}{2\varepsilon}\right)\right).$$
   *Then $\psi_\varepsilon(u) = 1$ whenever $\mathrm{dist}_{\mathbb{R}/\pi\mathbb{Z}}(u, \{\pi/2, \pi/3, 2\pi/3\}) \le \varepsilon$, and*
   $$\mathbb{E}_{\mathbb{P}_\nu}[\psi_\varepsilon(a - b)] \le 9\varepsilon + \frac{27}{4\varepsilon} \eta_\nu.$$

*Proof.* Each of the three even continuous $\pi$-periodic functions analyzed below — $|\sin u|$, $|\sin u|(\cos(2u) + \frac{1}{3})$, and the symmetrized majorant $\Phi_\varepsilon(u)$ — has explicitly computed Fourier cosine coefficients of size $O(1/m^2)$, which are absolutely summable. For any continuous even $\pi$-periodic function with absolutely summable Fourier cosine coefficients, its Fourier cosine series converges uniformly and absolutely to a continuous function with the same Fourier coefficients, hence to the function itself everywhere on $\mathbb{R}/\pi\mathbb{Z}$ (by Fejér's theorem). This justifies term-by-term integration against $d\nu(a) \, d\nu(b)$ in each part below, using $\iint \cos(2m(a - b)) \, d\nu(a) d\nu(b) = |\hat\nu_m|^2$.

For (1), using $\int_0^\pi \sin u \cos(2mu) \, du = \frac{2}{1 - 4m^2}$ (so the cosine coefficients are $O(1/m^2)$), we have
$$|\sin u| = \frac{2}{\pi} - \frac{4}{\pi} \sum_{m=1}^\infty \frac{\cos(2mu)}{4m^2 - 1}.$$
Integrating against $d\nu(a) d\nu(b)$ and using $\hat\nu_1 = 0$ gives
$$Z_\nu = \frac{2}{\pi} - \frac{4}{\pi} \sum_{m=2}^\infty \frac{|\hat\nu_m|^2}{4m^2 - 1}.$$
Since $0 \le |\hat\nu_m|^2 \le 1$ and $\sum_{m=2}^\infty \frac{1}{4m^2 - 1} = \frac{1}{2}\sum_{m=2}^\infty \left(\frac{1}{2m-1} - \frac{1}{2m+1}\right) = \frac{1}{6}$, we obtain $\frac{4}{3\pi} = \frac{2}{\pi} - \frac{4}{6\pi} \le Z_\nu \le \frac{2}{\pi}$.

For (2), compute the cosine coefficients of $f(u) := |\sin u|(\cos(2u) + \frac{1}{3})$ on $[0, \pi]$:
$$d_m := \int_0^\pi \sin u \left(\cos(2u) + \frac{1}{3}\right) \cos(2mu) \, du = \frac{1}{1 - 4(m+1)^2} + \frac{1}{1 - 4(m-1)^2} + \frac{2}{3(1 - 4m^2)}.$$
At $m = 0$, $d_0 = -\frac{1}{3} - \frac{1}{3} + \frac{2}{3} = 0$, and $d_m = O(1/m^2)$ as $m \to \infty$. Hence
$$|\sin u|\left(\cos(2u) + \frac{1}{3}\right) = \frac{2}{\pi} \sum_{m=1}^\infty d_m \cos(2mu).$$
Integrating against $d\nu(a) d\nu(b)$, the $m = 1$ term vanishes because $\hat\nu_1 = 0$, leaving
$$Z_\nu \eta_\nu = -\iint |\sin(a - b)|\left(\cos(2(a - b)) + \frac{1}{3}\right) d\nu(a) d\nu(b) = \frac{2}{\pi} \sum_{m=2}^\infty (-d_m) |\hat\nu_m|^2.$$
For every integer $m \ge 2$, each term of $-d_m$ is positive, and
$$-d_m = \frac{1}{4(m+1)^2 - 1} + \frac{1}{4(m-1)^2 - 1} + \frac{2}{3(4m^2 - 1)} = \frac{8m^2 + 6}{16m^4 - 40m^2 + 9} + \frac{2}{12m^2 - 3}.$$
Since $16m^4 - 40m^2 + 9 < 16m^4$ and $12m^2 - 3 < 12m^2$ for all $m \ge 2$, we have
$$-d_m > \frac{8m^2}{16m^4} + \frac{2}{12m^2} = \frac{1}{2m^2} + \frac{1}{6m^2} = \frac{2}{3m^2}.$$
Combining this with $Z_\nu \le \frac{2}{\pi}$ yields
$$\eta_\nu = \frac{2}{\pi Z_\nu} \sum_{m=2}^\infty (-d_m) |\hat\nu_m|^2 \ge \frac{2}{3} \sum_{m=2}^\infty \frac{|\hat\nu_m|^2}{m^2} \ge 0.$$

For (3), let $T_{\varepsilon, c}(u) := 2\max(0, 1 - \mathrm{dist}_{\mathbb{R}/\pi\mathbb{Z}}(u, c)/(2\varepsilon))$ and $\Phi_\varepsilon := T_{\varepsilon, \pi/2} + T_{\varepsilon, \pi/3} + T_{\varepsilon, 2\pi/3}$, so $0 \le \psi_\varepsilon \le \Phi_\varepsilon$, and $\psi_\varepsilon(u) = 1$ whenever $\mathrm{dist}_{\mathbb{R}/\pi\mathbb{Z}}(u, \{\pi/2, \pi/3, 2\pi/3\}) \le \varepsilon$ (since $T_{\varepsilon, c}(u) \ge 1$ for $\mathrm{dist}(u, c) \le \varepsilon$). Because $2\varepsilon < \pi/12$, the even continuous triangle function $T_{\varepsilon, 0}$ has Fourier cosine coefficients $\hat T_0 = \frac{4\varepsilon}{\pi}$ and $\hat T_m = \frac{\sin^2(2m\varepsilon)}{\pi \varepsilon m^2} \le \frac{1}{\pi \varepsilon m^2}$ ($m \ge 1$), which are $O(1/m^2)$ and hence absolutely summable, yielding the uniformly and absolutely convergent series
$$T_{\varepsilon, 0}(u) = \hat T_0 + 2 \sum_{m=1}^\infty \hat T_m \cos(2mu).$$
Shifting $u$ by $c \in \{\pi/2, \pi/3, 2\pi/3\}$ gives $T_{\varepsilon, c}(u) = T_{\varepsilon, 0}(u - c) = \hat T_0 + 2 \sum_{m=1}^\infty \hat T_m \cos(2m(u - c))$. While $T_{\varepsilon, \pi/3}$ and $T_{\varepsilon, 2\pi/3}$ are not individually even, $\cos(2m(u - \pi/3)) + \cos(2m(u - 2\pi/3)) = 2\cos(\frac{2\pi m}{3})\cos(2mu)$ (as $2\pi/3 \equiv -\pi/3 \pmod \pi$) and $\cos(2m(u - \pi/2)) = (-1)^m \cos(2mu)$, so the even combination $\Phi_\varepsilon$ has the uniformly and absolutely convergent Fourier cosine series
$$\Phi_\varepsilon(u) = 3 \hat T_0 + 2 \sum_{m=1}^\infty \hat T_m \left((-1)^m + 2\cos\frac{2\pi m}{3}\right) \cos(2mu).$$
Since $|\sin(a - b)| \le 1$, $\hat\nu_1 = 0$, and $\left|(-1)^m + 2\cos(2\pi m/3)\right| \le 3$, integrating against $d\nu(a) d\nu(b)$ gives
$$Z_\nu \, \mathbb{E}_{\mathbb{P}_\nu}[\psi_\varepsilon(a - b)] \le \iint \Phi_\varepsilon(a - b) \, d\nu(a) d\nu(b) \le \frac{12\varepsilon}{\pi} + 6 \sum_{m=2}^\infty \frac{|\hat\nu_m|^2}{\pi \varepsilon m^2} \le \frac{12\varepsilon}{\pi} + \frac{9}{\pi \varepsilon} \eta_\nu.$$
Dividing by $Z_\nu \ge \frac{4}{3\pi}$ gives $\mathbb{E}_{\mathbb{P}_\nu}[\psi_\varepsilon(a - b)] \le 9\varepsilon + \frac{27}{4\varepsilon} \eta_\nu$. $\square$

---

## 5. Continuous Approximation and the Vertex Surplus Identity

By Lemma 3.3(1), for a.e. $x \in \Omega$, the vector tuple $v(x) = (v_0(x), \dots, v_k(x))$ lies in $U$. Applying Lemma 4.1 gives Borel-measurable matrices $G(x) = S(v(x))^{1/2} \in \mathrm{SL}_2(\mathbb{R})$ and transformed vectors $w_p(x) := G(x) v_p(x)$. Note that $|\det(w_p(x), w_q(x))| = |\det(v_p(x), v_q(x))| = \tilde\rho_{p,q}(x)$ for all $p, q$. Let $\tilde a_p(x) \in [0, \pi)$ be the undirected angle of $w_p(x)$ (setting $\tilde a_p(x) = 0$ if $w_p(x) = 0$); each $\tilde a_p : \Omega \to [0, \pi)$ is Borel measurable.

For a.e. $x \in \Omega$, the probability measure $\nu_x := W(x)^{-1} \sum_{p : w_p(x) \neq 0} \|w_p(x)\|_2 \, \delta_{\tilde a_p(x)}$ (with $W(x) = \sum_{p=0}^k \|w_p(x)\|_2 > 0$) is isotropic by Lemma 4.1, and its pair distribution $\mathbb{P}_{\nu_x}$ is the pushforward of the weights $\tilde\rho_{p,q}(x) / Z(x)$ on index pairs $(p, q)$ under $(p, q) \mapsto (\tilde a_p(x), \tilde a_q(x))$. Applying Lemma 4.2 pointwise and defining
$$\eta(x) := \frac{1}{Z(x)} \sum_{p,q=0}^k \tilde\rho_{p,q}(x) \left(-\cos(2(\tilde a_p(x) - \tilde a_q(x))) - \frac{1}{3}\right) \ge 0, \qquad \bar\eta := \int_\Omega \eta(x) Z(x) \, dx \ge 0,$$
we obtain, for every $\varepsilon \in (0, \pi/24)$ (using $\int_\Omega Z(x) \, dx \le 1$ from Lemma 3.3(2)),
$$\int_\Omega \sum_{p,q=0}^k \tilde\rho_{p,q}(x) \left(-\cos(2(\tilde a_p(x) - \tilde a_q(x)))\right) dx = \frac{1}{3}\int_\Omega Z(x) \, dx + \bar\eta \ge \frac{1}{3} - \frac{4}{3k} + \bar\eta, \tag{5.1}$$
$$\int_\Omega \sum_{p,q=0}^k \tilde\rho_{p,q}(x) \psi_\varepsilon(\tilde a_p(x) - \tilde a_q(x)) \, dx \le \int_\Omega Z(x)\left(9\varepsilon + \frac{27}{4\varepsilon}\eta(x)\right) dx \le 9\varepsilon + \frac{27}{4\varepsilon}\bar\eta. \tag{5.2}$$

Now fix any $\gamma > 0$. By Lusin's theorem applied to $(\tilde a_0, \dots, \tilde a_k)$ with respect to the finite Radon measure $Z(x) \, dx$ on $\Omega$, there is a compact set $K \subset \Omega$ with $\int_{\Omega \setminus K} Z(x) \, dx < \gamma$ on which each $\tilde a_p|_K$ is continuous. By the Tietze extension theorem, there exist continuous functions $b_0, \dots, b_k : \Omega \to [0, \pi]$ such that $b_p|_K = \tilde a_p|_K$. Since $\sum_{p,q=0}^k \tilde\rho_{p,q}(x) = Z(x)$, $|-\cos(2u_1) + \cos(2u_2)| \le 2$, and $|\psi_\varepsilon(u_1) - \psi_\varepsilon(u_2)| \le 1$, replacing $\tilde a_p$ by $b_p$ changes the integrand in (5.1) by at most $2 Z(x)$ on $\Omega \setminus K$ (and $0$ on $K$) and changes the integrand in (5.2) by at most $Z(x)$ on $\Omega \setminus K$ (and $0$ on $K$), altering the respective integrals over $\Omega$ by at most $2\int_{\Omega \setminus K} Z(x) \, dx < 2\gamma$ and $\int_{\Omega \setminus K} Z(x) \, dx < \gamma$. Replacing $\tilde\rho_{p,q}(x) \, dx$ by $\mu_{p,q}$ incurs an additional error of at most $\sum_{p,q} \|\mu_{p,q} - \tilde\rho_{p,q}\,dx\|_{\mathrm{TV}} \le 4/k$ by Lemma 3.3(2). Therefore,
$$\sum_{p,q=0}^k \int_\Omega \left(-\cos(2(b_p(x) - b_q(x)))\right) d\mu_{p,q}(x) \ge \frac{1}{3} + \bar\eta - \frac{16}{3k} - 2\gamma, \tag{5.3}$$
$$\sum_{p,q=0}^k \int_\Omega \psi_\varepsilon(b_p(x) - b_q(x)) \, d\mu_{p,q}(x) \le 9\varepsilon + \frac{27}{4\varepsilon}\bar\eta + \frac{4}{k} + \gamma. \tag{5.4}$$

Now return to each finite arrangement $\mathcal{A}_j$ ($n = n_j$). At each vertex $v$ of $\mathcal{A}_j$ (with basepoint $x_v \in \Omega$), assign to every pseudoline $L_i$ passing through $v$ the complex number
$$z_i(x_v) := \sum_{p=0}^k \phi_p(t_i) \, e^{2 i b_p(x_v)}.$$
Since $\phi_p(t_i) \ge 0$ and $\sum_{p=0}^k \phi_p(t_i) = 1$, we have $|z_i(x_v)| \le 1$. Expanding $\left|\sum_{i \text{ at } v} z_i(x_v)\right|^2$ gives the exact vertex identity
$$r_v + \sum_{\substack{i, l \text{ at } v \\ i \neq l}} \mathrm{Re}\left(z_i(x_v)\overline{z_l(x_v)}\right) = S(v) := \sum_{i \text{ at } v} \left(1 - |z_i(x_v)|^2\right) + \left|\sum_{i \text{ at } v} z_i(x_v)\right|^2 \ge 0.$$
Notice that $\mathrm{Re}(z_i(x_v)\overline{z_l(x_v)}) = \sum_{p,q=0}^k \phi_p(t_i)\phi_q(t_l)\cos(2(b_p(x_v) - b_q(x_v)))$. Summing the vertex identity over all vertices $v$ of $\mathcal{A}_j$ and dividing by $n_j^2$ yields
$$\frac{I_j}{n_j^2} = \sum_{p,q=0}^k \int_\Omega \left(-\cos(2(b_p(x) - b_q(x)))\right) d\mu_{p,q}^{(j)}(x) + \frac{1}{n_j^2} \sum_v S(v). \tag{5.5}$$

### Lemma 5.1 (Low-multiplicity vertex surplus bound)
*Let $\varepsilon \in (0, 1/100)$ and set $\tau := \varepsilon^2 / 100$. If a vertex $v$ of $\mathcal{A}_j$ has multiplicity $r_v \in \{2, 3\}$ and satisfies $S(v) < \tau$, then*
$$\sum_{\substack{i, l \text{ at } v \\ i \neq l}} \sum_{p,q=0}^k \phi_p(t_i)\phi_q(t_l) \psi_\varepsilon(b_p(x_v) - b_q(x_v)) \ge 1.$$

*Proof.* Write $b_p := b_p(x_v)$ and $E_\varepsilon := \{u \in \mathbb{R}/\pi\mathbb{Z} : \mathrm{dist}_{\mathbb{R}/\pi\mathbb{Z}}(u, \{\pi/2, \pi/3, 2\pi/3\}) \le \varepsilon\}$, so $\psi_\varepsilon \ge \mathbf{1}_{E_\varepsilon}$.

**Case $r_v = 2$** (pseudolines $i_1, i_2$ at $v$). Expanding $S(v)$ gives
$$S(v) = 2 + 2 \mathrm{Re}(z_{i_1}\overline{z_{i_2}}) = 4 \sum_{p,q=0}^k \phi_p(t_{i_1})\phi_q(t_{i_2}) \cos^2(b_p - b_q).$$
Whenever $b_p - b_q \notin E_\varepsilon$, we have $\mathrm{dist}_{\mathbb{R}/\pi\mathbb{Z}}(b_p - b_q, \pi/2) > \varepsilon$, so $\cos^2(b_p - b_q) > \sin^2(\varepsilon) > \frac{9}{10}\varepsilon^2$ (as $\varepsilon < 1/100$). Since $S(v) < \varepsilon^2 / 100$, Markov's inequality yields
$$\sum_{\substack{p,q \\ b_p - b_q \notin E_\varepsilon}} \phi_p(t_{i_1})\phi_q(t_{i_2}) \le \frac{S(v)}{4 \cdot \frac{9}{10} \varepsilon^2} < \frac{1}{360} < \frac{1}{2}.$$
Hence $\sum_{p,q} \phi_p(t_{i_1})\phi_q(t_{i_2}) \psi_\varepsilon(b_p - b_q) > 1/2$. Summing over both ordered pairs $(i_1, i_2)$ and $(i_2, i_1)$ gives strictly more than $1$.

**Case $r_v = 3$** (pseudolines $i_1, i_2, i_3$ at $v$). Since $S(v) < \tau = \varepsilon^2 / 100$:
1. For each $a \in \{1, 2, 3\}$, $1 - |z_{i_a}|^2 < \tau$, so $|z_{i_a}| > 1 - \tau > 1/2$. Write $z_{i_a} = |z_{i_a}| u_a$ with $u_a = e^{2 i \alpha_a} \in S^1$ ($\alpha_a \in [0, \pi)$). Then
   $$\sum_{p=0}^k \phi_p(t_{i_a}) \left|e^{2 i b_p} - u_a\right|^2 = 2\left(1 - \mathrm{Re}(z_{i_a} \overline{u_a})\right) = 2(1 - |z_{i_a}|) \le 2(1 - |z_{i_a}|^2) < 2\tau.$$
   By Markov's inequality,
   $$\sum_{p : |e^{2 i b_p} - u_a| \ge \varepsilon/2} \phi_p(t_{i_a}) \le \frac{2\tau}{(\varepsilon/2)^2} = \frac{8}{100} = 0.08.$$
2. Since $|z_{i_1} + z_{i_2} + z_{i_3}| < \sqrt{\tau} = \varepsilon / 10$, the triangle inequality gives
   $$|u_1 + u_2 + u_3| \le |z_{i_1} + z_{i_2} + z_{i_3}| + \sum_{a=1}^3 (1 - |z_{i_a}|) < \frac{\varepsilon}{10} + \frac{3\varepsilon^2}{100} < \frac{\varepsilon}{9}.$$
3. For any distinct $a, b \in \{1, 2, 3\}$ with third index $c$,
   $$\left||u_a + u_b| - 1\right| = \left||u_a + u_b| - |-u_c|\right| \le |u_1 + u_2 + u_3| < \frac{\varepsilon}{9}.$$
   Write $u_a \overline{u_b} = e^{i\theta}$ with $\theta \in [-\pi, \pi]$, so $\theta/2 \equiv \alpha_a - \alpha_b \pmod \pi$ and $|u_a + u_b| = 2\cos(|\theta|/2)$. Then $|\cos(|\theta|/2) - 1/2| < \varepsilon/18 < 1/1800$, which forces $|\theta|/2 \in [\pi/4, \pi/2]$ (as $\cos(\pi/4) = \sqrt{2}/2 > 1/2 + 1/1800$ and $\cos(\pi/2) = 0$). Since $|\cos'(x)| = \sin(x) \ge \sqrt{2}/2$ on $[\pi/4, \pi/2]$, the mean value theorem yields
   $$\left|\frac{|\theta|}{2} - \frac{\pi}{3}\right| \le \frac{\varepsilon / 18}{\sqrt{2}/2} = \frac{\sqrt{2}}{18}\varepsilon < \frac{\varepsilon}{12},$$
   so $\mathrm{dist}_{\mathbb{R}/\pi\mathbb{Z}}(\alpha_a - \alpha_b, \{\pi/3, 2\pi/3\}) < \varepsilon / 12$.
4. Whenever $|e^{2 i b_p} - e^{2 i \alpha_a}| < \varepsilon/2$ and $|e^{2 i b_q} - e^{2 i \alpha_b}| < \varepsilon/2$, using $2\sin(|\Delta|/2) \ge \frac{2}{\pi}|\Delta|$ for $|\Delta| \le \pi$ gives $\mathrm{dist}_{\mathbb{R}/\pi\mathbb{Z}}(b_p, \alpha_a) < \frac{\pi}{8}\varepsilon$ and $\mathrm{dist}_{\mathbb{R}/\pi\mathbb{Z}}(b_q, \alpha_b) < \frac{\pi}{8}\varepsilon$. Therefore
   $$\mathrm{dist}_{\mathbb{R}/\pi\mathbb{Z}}(b_p - b_q, \{\pi/3, 2\pi/3\}) < \frac{\pi}{4}\varepsilon + \frac{\varepsilon}{12} < 0.88\varepsilon < \varepsilon,$$
   so $b_p - b_q \in E_\varepsilon$.

For each of the $6$ ordered pairs $(i_a, i_b)$ at $v$, at least $(1 - 0.08)^2 = 0.8464 > 1/2$ of the pair weight $\phi_p(t_{i_a})\phi_q(t_{i_b})$ has $b_p - b_q \in E_\varepsilon$. Summing over all $6$ ordered pairs gives strictly more than $6 \cdot \frac{1}{2} = 3 > 1$. $\square$

---

## 6. Melchior's Inequality for Pseudolines and Completion of the Proof

### Lemma 6.1 (Melchior's inequality for pseudoline arrangements)
*In any arrangement $\mathcal{A}$ of $n \ge 3$ pseudolines in $\mathbb{R}P^2$, not all through one point, let $t_r$ denote the number of vertices of multiplicity $r \ge 2$. Then*
$$t_2 \ge 3 + \sum_{r \ge 4} (r - 3) t_r,$$
*and consequently $I < 6 t_2 + 3 t_3 \le 6(t_2 + t_3)$.*

*Proof.* Consider the decomposition of $\mathbb{R}P^2$ into vertices, edges, and faces induced by $\bigcup_{i=1}^n L_i$. Because the pseudolines do not all pass through one point, every pseudoline $L_i$ contains at least two vertices (if $L_i$ had only one vertex, every other $L_j$ would pass through that vertex). Take $L_1 \in \mathcal{A}$; its complement $D = \mathbb{R}P^2 \setminus L_1$ is an open 2-disk. In the one-point compactification $S^2 = D \cup \{\infty\}$, every $L_j$ ($j \ge 2$) meets $L_1$, so $X := \{\infty\} \cup \bigcup_{j \ge 2} (L_j \cap D)$ is connected. Hence every connected component of $S^2 \setminus X$ — that is, every face of $\mathcal{A}$ — is simply connected (an open 2-disk). Thus $\mathcal{A}$ induces a CW-complex decomposition of $\mathbb{R}P^2$ with $V$ vertices, $E$ edges, and $F$ faces satisfying Euler's formula $V - E + F = \chi(\mathbb{R}P^2) = 1$.

At each vertex $v$ of multiplicity $r_v \ge 2$, the degree is $2 r_v \ge 4$, so $2E = \sum_v 2 r_v$, giving $E = \sum_{r \ge 2} r t_r = I$. Every face boundary walk has length at least $3$: length $1$ would give a loop along a single pseudoline with only one vertex (impossible), and length $2$ would either give a degree-$2$ vertex (impossible since $2 r_v \ge 4$) or two distinct pseudolines meeting at two distinct vertices (impossible since every two pseudolines meet once). Therefore $2E \ge 3F$, i.e., $F \le \frac{2}{3} E$. Substituting into $V - E + F = 1$ yields
$$1 \le V - \frac{1}{3} E \implies 3V - E \ge 3 \implies \sum_{r \ge 2} (3 - r) t_r \ge 3 \implies t_2 \ge 3 + \sum_{r \ge 4} (r - 3) t_r.$$
Since $r \le 4(r - 3)$ for every integer $r \ge 4$, we conclude
$$I = 2 t_2 + 3 t_3 + \sum_{r \ge 4} r t_r \le 2 t_2 + 3 t_3 + 4 \sum_{r \ge 4} (r - 3) t_r \le 2 t_2 + 3 t_3 + 4(t_2 - 3) < 6 t_2 + 3 t_3 \le 6(t_2 + t_3). \qquad \square$$

### Completion of the Proof

We now choose the absolute constants in order:
$$\varepsilon := 10^{-3}, \qquad \tau := \frac{\varepsilon^2}{100} = 10^{-8}, \qquad \eta_0 := 10^{-6}, \qquad k := 10^{11}, \qquad \gamma := 10^{-11}.$$
For this fixed $k$, extract the convergent subsequence of $\mathcal{A}_j$ from Section 3, construct the measurable isotropic angles $\tilde a_p$ and surplus $\bar\eta \ge 0$ of Section 5, and choose the continuous approximations $b_0, \dots, b_k$ with parameter $\gamma$.

Because $-\cos(2(b_p(x) - b_q(x)))$ and $\psi_\varepsilon(b_p(x) - b_q(x))$ are continuous on $\Omega$ and $\mu_{p,q}^{(j)} \rightharpoonup \mu_{p,q}$, taking the limit inferior of (5.5) as $j \to \infty$ and applying (5.3) gives
$$\liminf_{j \to \infty} \frac{I_j}{n_j^2} \ge \frac{1}{3} + \bar\eta - \frac{16}{3k} - 2\gamma + \liminf_{j \to \infty} \frac{1}{n_j^2} \sum_v S(v). \tag{6.1}$$
Note that $\frac{16}{3k} + 2\gamma = \frac{22}{3} \cdot 10^{-11} < 8 \times 10^{-11}$. Since $S(v) \ge 0$ and $\bar\eta \ge 0$, (6.1) already implies $\liminf_{j \to \infty} I_j / n_j^2 \ge \frac{1}{3} - 8 \times 10^{-11} > \frac{1}{4}$. Applying Lemma 6.1 to each $\mathcal{A}_j$ yields
$$\liminf_{j \to \infty} \frac{t_2^{(j)} + t_3^{(j)}}{n_j^2} \ge \frac{1}{6} \liminf_{j \to \infty} \frac{I_j}{n_j^2} \ge \frac{1}{24}. \tag{6.2}$$

Let $V_{\mathrm{bad}}^{(j)}$ be the set of vertices $v$ of $\mathcal{A}_j$ with $r_v \in \{2, 3\}$ and $S(v) < \tau$. By Lemma 5.1, summing over $v \in V_{\mathrm{bad}}^{(j)}$ and dividing by $n_j^2$ gives
$$\frac{|V_{\mathrm{bad}}^{(j)}|}{n_j^2} \le \sum_{p,q=0}^k \int_\Omega \psi_\varepsilon(b_p(x) - b_q(x)) \, d\mu_{p,q}^{(j)}(x).$$
Taking the limit superior as $j \to \infty$ and applying (5.4) yields
$$\limsup_{j \to \infty} \frac{|V_{\mathrm{bad}}^{(j)}|}{n_j^2} \le 9\varepsilon + \frac{27}{4\varepsilon}\bar\eta + \frac{4}{k} + \gamma. \tag{6.3}$$

We split into two cases according to the value of $\bar\eta \ge 0$:

- **Case 1: $\bar\eta \ge \eta_0 = 10^{-6}$.** Dropping the nonnegative $\sum_v S(v)$ term in (6.1) immediately gives
  $$\liminf_{j \to \infty} \frac{I_j}{n_j^2} \ge \frac{1}{3} + 10^{-6} - 8 \times 10^{-11} > \frac{1}{3} + 10^{-10}.$$

- **Case 2: $\bar\eta < \eta_0 = 10^{-6}$.** Substituting our parameter values into (6.3) gives
  $$\limsup_{j \to \infty} \frac{|V_{\mathrm{bad}}^{(j)}|}{n_j^2} \le 9 \cdot 10^{-3} + \frac{27}{4 \cdot 10^{-3}} \cdot 10^{-6} + 5 \cdot 10^{-11} = 0.01575000005 < \frac{1}{48} \approx 0.020833.$$
  Combining this with (6.2), the number of vertices $v$ of $\mathcal{A}_j$ with $r_v \in \{2, 3\}$ and $S(v) \ge \tau$ satisfies
  $$\liminf_{j \to \infty} \frac{t_2^{(j)} + t_3^{(j)} - |V_{\mathrm{bad}}^{(j)}|}{n_j^2} \ge \frac{1}{24} - \frac{1}{48} = \frac{1}{48}.$$
  Each such vertex contributes at least $\tau = 10^{-8}$ to $\sum_v S(v)$, so $\liminf_{j \to \infty} \frac{1}{n_j^2} \sum_v S(v) \ge \frac{1}{48} \cdot 10^{-8} > 2.08 \times 10^{-10}$. Substituting into (6.1) yields
  $$\liminf_{j \to \infty} \frac{I_j}{n_j^2} \ge \frac{1}{3} + 2.08 \times 10^{-10} - 8 \times 10^{-11} > \frac{1}{3} + 10^{-10}.$$

In both cases $\liminf_{j \to \infty} I_j / n_j^2 \ge \frac{1}{3} + 10^{-10}$, contradicting $I_j / n_j^2 \le \frac{1}{3} + \frac{1}{j} \to \frac{1}{3}$. Therefore there exists an absolute constant $\delta \in (0, 1)$ with the stated property. $\square$

---

## 7. Remark on the Randomized-Rank Angular Inequality and Auxiliary Script Diagnostics

Our proof above uses the $\mathrm{SL}_2(\mathbb{R})$ isotropic-angle Fourier inequality (Lemma 4.2) rather than randomized ranks in the local marginal distribution, because the Fourier expansion of $|\sin u|(\cos(2u) + \frac{1}{3})$ simultaneously yields the sharp $1/3$ bound and the explicit quantitative stability bound $9\varepsilon + \frac{27}{4\varepsilon}\eta_\nu$ needed to control bad multiplicity-$2$ and multiplicity-$3$ vertices in Section 6. Separately, the script `verify.py` in this folder checks finite ingredients, and no step of the proof depends on it. It tests the randomized-rank inequality $\mathbb{E}[\cos^2(t - s)] \le 1/3$ in floating point on three groups of test inputs. The first is a grid of $6{,}974$ inputs with small integer weights on $2 \le k \le 6$ distinct directions, with largest value $0.33290677$. The second has $11$ test inputs, with largest value $0.32902050$. Two of them are one measure in two forms, with a double weight on one direction and with that direction listed twice. The other nine have clustered directions. The third has the regular $k$-gons for the seven values $k = 2, 3, 4, 6, 12, 50, 200$, whose values increase with $k$ towards $1/3$ and are $0.33311243$ for $k = 6$. In exact fractions it computes the tile areas from their formula and checks their sum, the monotone sweep of the tiling, the diameter bound, the determinant identities for $k = 10$ and Melchior's inequality for one representative of each of the $980$ commutation classes of simple wiring diagrams with $3 \le n \le 6$ wires, and for five wiring diagrams with crossings of size $3$ or $4$. In floating point it also tests Lemma 4.2 on random and nearly uniform measures, and the inequality of Lemma 5.1 on hat weights with $k = 10$ at random slopes and random class angles.

---

## 8. Corrections to an Earlier Text

This file corrects the text of the proof that was first checked. The theorem, the constants and the order of the argument are unchanged.

- Section 1: some pseudoline has at least $I/n$ vertices. The earlier text said strictly more than $I/n$, which fails when all pseudolines have the same number of vertices. The sequence starts at $j = 2$ and not at $j = 1$, because $\delta = 1$ is not allowed.
- Lemma 2.1: the proof straightens the incident arcs near each vertex on $L_1$ before choosing the cosine curve. Without this step an arbitrary topological pseudoline could cross the curve more than once.
- Lemma 3.2: the application of Portmanteau's theorem passes through an open set $V$.
- Lemma 4.2: the absolute convergence of the Fourier series follows from the size of the coefficients. Bounded variation and continuity alone would not suffice.
- Section 5: the changes of the integrands in (5.1) and (5.2) are bounded by $2Z(x)$ and $Z(x)$. The earlier text omitted the factor $Z(x)$. The bounds for the integrals are as before.
- Section 7: the numerical checks are counted group by group, and `verify.py` was rewritten to match this description.
