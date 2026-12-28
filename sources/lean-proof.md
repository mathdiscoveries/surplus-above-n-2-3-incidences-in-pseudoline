# The proof that Lean checks

`proof.md` assumes that no `δ` works, takes a sequence of counterexamples and passes to a limit.
The Lean proof uses the same main idea, an inequality for angles in isotropic position with a gain
at crossings of few wires. It works with one wiring diagram at a time and takes no limit of
arrangements. This file describes that proof and says where it differs.

## Correspondence with `proof.md`

| `proof.md` | Lean | Difference |
|---|---|---|
| Section 1, averaging and rounding | `WiringDiagram.sum_crossingsOn`, `small_mult_wiring` | The strict total bound gives a wire strictly above the threshold. No strict comparison with the average is needed. The first crossing gives `δ n ≥ 2` for the rounding step. |
| Section 1, sequence starting at `j = 2` | `small_mult_wiring` | Replaced by a direct choice of `δ` before the diagram. |
| Lemma 2.1, one-sided neighbourhood | `IsPseudoline.exists_sphere_lift`, `pseudolineTame` | Replaced by moving the first pseudoline to `z = 0` using the antipodal lift. |
| Lemma 2.1, sectors and extension | `exists_homeomorph_crosscut`, `planeOneStep`, `planeStarStraightening_of_oneStep`, `localStraightening_of_plane` | Replaced by straightening one branch pair at a time while fixing previously straightened curves, then treating the vertices on `z = 0`. |
| Lemma 2.1, cosine curve and uniqueness | `exists_lineAtInfinity_of_straight`, `lineAtInfinity_of_tame_of_straightening`, `lineAtInfinityTheorem` | Replaced by a nearby projective line and transport by inverse homeomorphisms. The result covers all `n > 0`, including pencils. |
| Lemma 2.2, cutting and ordering chords | `LineAtInfinity.nonempty_arcData`, `LineAtInfinity.exists_localSequences` | Replaced by orders on lifted arcs and consistency for triples. |
| Lemma 2.2, acyclicity, source, contiguous reversal and termination | `LocalSequences.exists_ready`, `LocalSequences.exists_wiringDiagram`, `wiringIncidence_of_localSequences` | Replaced by a finite sweep of those orders. A ready vertex gives a contiguous block, and each step sweeps one more vertex. The diagram construction requires `n > 0`. |
| Lemma 2.3, paths, areas, diameter and sign vectors | `below_mono_step`, `abs_below_step_le`, `sum_quad`, `exists_cells` | Replaced by weighted prefix sums, a discrete area identity and estimates on grid cells. No polygon or Euclidean diameter formula is needed. |
| Section 3, hats and Lemma 3.1 | `sum_hatWeight`, `abs_hatWeight_sub_le`, `abs_below_node_le`, `sum_quad` | Replaced by a partition on slopes `i/n`, Lipschitz estimates at nodes and signed pairings. |
| (3.1), Lemmas 3.2 and 3.3 | `sum_defect_le`, `sum_near_le`, `exists_affine_scale`, `exists_affine_cells`, `exists_cells` | Replaced by counting close slopes and approximating signed pairings by determinants on good cells. The proof bounds the contribution of the other cells without taking a limit of pair measures. |
| Lemma 4.1 | `exists_isotropic` | Replaced by existence of balanced weights and angles for a finite vector family, with the required absolute determinants. Neither uniqueness nor continuous dependence is needed. |
| Lemma 4.2, parts 1–3 | `hasSum_abs_sin_mul`, `exists_kernel` | Replaced by a cosine series with coefficient decay for polynomial factors and a kernel inequality for finite balanced families. The proof needs no separate bounds for the normalizer or the continuous majorant. |
| (5.1)–(5.4), continuous approximation | `exists_angles`, `kernel_sum_le`, `sum_kernel_le` | Replaced by choosing angles separately on each good cell and bounding the other cells using close pairs and weighted area. |
| (5.5) and Lemma 5.1, both cases | `square_sum`, `exists_gain_fin`, `exists_kernel`, `le_average` | Replaced by a gain for blocks of size 2, 3 or 4, averaged over independent class choices. |
| Lemma 6.1 and (6.2) | `block_bound`, `le_sum_kernel` | Replaced by charging blocks of size `m ≥ 5` using `m ≤ m (m - 1) / 4`. |
| (6.1), (6.3) and the final two cases | `sum_kernel_le`, `le_sum_kernel`, `final_arith`, `small_mult_wiring` | Replaced by comparing two bounds for one finite sum under the multiplicity cap. The argument does not assert the numerical limit margin of Section 6. |
| Section 7 | No proof obligation | The exact arithmetic and floating-point diagnostics are independent of both proofs. |

## Notation

`W` is a wiring diagram with `n` wires. Its crossings are `s = 0, …, len - 1`. The block `B_s` is
the set of wires in crossing `s`, and `m_s` is its size. The slope of wire `i` is `i / n`. The
number of incidences is `I = ∑ m_s`. Every pair of wires crosses once, so `∑ m_s (m_s - 1)`
is `n (n - 1)`.

## 1. The kernel (`Sine.lean`, `Kernel.lean`)

There are a constant `0 < β ≤ 1` and a function `κ` on `[-1, 1]` with `|κ| ≤ 4` and two properties.

- **Upper bound.** If `∑ w_p cos θ_p = ∑ w_p sin θ_p = 0`, then
  `∑_{p,q} w_p w_q |sin((θ_p - θ_q)/2)| κ(cos(θ_p - θ_q)) ≤ 0`.
- **Lower bound.** For any angles and any block `B` of size `m ≥ 2`,
  `∑_{i ≠ j in B} κ(cos(θ_i - θ_j)) ≥ (β/8) m [m ≤ 4] - m + (1/3 - β/1000) m (m - 1)`.

The kernel is `κ(x) = x + 1/3 + β (h(x) - 1/1000)`. Here `h ≥ 0` is a polynomial with narrow bumps
at `x = -1/2` and `x = -1`, the cosines of the angles at which two or three directions balance.

For the upper bound, expand `|sin u| κ(cos 2u)` in cosines of `2 m u`. For `β = 0` the coefficient
of `m = 0` is zero, the coefficients with `|m| ≥ 2` are negative and of order `1/m²`, and the terms
`m = ±1` vanish by the balance condition. The bumps have a small mean, so for small `β` the
coefficient of `m = 0` is still not positive, and neither are those with `|m| ≥ 2`.

For the lower bound, `∑_{i ≠ j} cos(θ_i - θ_j) = |∑ e^{iθ_i}|² - m ≥ -m`. When `m` is `2`, `3`
or `4`, either `|∑ e^{iθ_i}|²` is not small or some pair of angles lies in a bump of `h`. In both
cases there is a gain of `(β/8) m`.

## 2. Isotropic position (`Isotropic.lean`)

For finitely many vectors `(x_p, y_p)` in the plane there are weights `w_p ≥ 0` and angles `θ_p` with
`|x_p y_q - x_q y_p| = w_p w_q |sin((θ_p - θ_q)/2)|` and `∑ w_p cos θ_p = ∑ w_p sin θ_p = 0`. If the
vectors span the plane, a linear map of determinant one that minimizes the sum of the lengths of
the images gives them. If they do not, all determinants vanish and all weights are zero.

## 3. Classes of wires (`Hats.lean`, `Pairs.lean`)

For a positive natural number `k` the hat weights `φ_p(i) = hat_p(k i / n)`, `p = 0, …, k`, are
nonnegative, add up to `1` for each wire and are `2k`-Lipschitz in the slope. Two wires with a common class have
slopes that differ by less than `2/k`, and there are few such pairs.

## 4. Sums below a height (`Order.lean`, `Green.lean`)

For a weight `φ` let `E_φ(c, s)` be the sum of `φ` over the wires in the lowest `c` positions after
`s` crossings. For weights `φ`, `ψ` and a crossing `s` let

`pairing(φ, ψ, s) = ∑_{i < l in B_s} (φ(i) ψ(l) - φ(l) ψ(i))`.

A discrete Green formula writes `pairing(φ, ψ, s)` as the sum over `c` of the signed areas of the
quadrilaterals with corners `(E_φ, E_ψ)` at `(c, s)`, `(c + 1, s)`, `(c + 1, s + 1)`, `(c, s + 1)`.
This is where the zonotopal tiling of `proof.md` enters, as an identity between finite sums.

## 5. Cells (`Cells.lean`)

Send the node `(c, s)` to the point `(c / n, E_slope(c, s) / n)` of the unit square. Let `N` be a
positive integer with `N ≤ n` and `M N ≤ n`, where `M` is the largest `m_s`. The cells have size
`1/N` and are indexed by `Q` in `{0, …, N}²`, one for each grid point `Q/N`. A partition of unity
splits each crossing `s` among the cells `Q` with weights `w_Q(s) ≥ 0` of sum `1`. Take
`C = 4k + 1` and `η ≥ 0`. Suppose that, at every node within sup distance `3/N` of `Q/N`, each
`E_{φ_p}` is within `η` of `γ_p + α_p c + β_p E_slope`, with `|α_p| ≤ C` and `|β_p| ≤ C`. Then

`∑_s w_Q(s) pairing(φ_p, φ_q, s) = (α_p β_q - β_p α_q) A_Q` up to an error,

where `A_Q = ∑_s w_Q(s) pairing(1, slope, s)`. The errors add up over all cells to a multiple of
`N M n` plus a multiple of `N n η`. Under the same conditions on `N`, also `A_Q ≤ 30 n² / N²`.

## 6. A bounded scale (`Scale.lean`, `Mesh.lean`)

As functions of the node in the unit square, the `k + 1` sums `E_{φ_p} / n` are Lipschitz with
constant `4k + 1`, whatever `W` is, and extend to the plane with a Lipschitz constant. For every
`ε > 0` there is a bound `N₀` that depends only on `k` and `ε`. For each such map there is a positive
`N ≤ N₀` such that, for all but at most `ε N²` of the points `Q/N` with `Q` in `{0, …, N}²`, the map is
within `ε / N` of an affine map at all points within sup distance `3/N` of `Q/N`. The affine map may
depend on `Q`. The proof is by contradiction. If there is no such bound, choose a counterexample for
each candidate `N₀` and subtract its value at zero. Compactness gives a pointwise limit along an
ultrafilter. The limit is Lipschitz, hence differentiable almost everywhere by Rademacher's theorem.
This compactness argument concerns Lipschitz maps and not arrangements. The proof also uses
compactness to minimize the total length in Section 2 and to obtain the gain for blocks of two,
three or four wires in Section 1.

## 7. The two estimates (`Average.lean`, `CellSum.lean`, `Surplus.lean`)

For angles `θ_Q(p)`, one for each cell and class, let

`S = ∑_Q ∑_{p,q} κ(cos(θ_Q(p) - θ_Q(q))) ∑_s w_Q(s) ∑_{i ≠ l in B_s} φ_p(i) φ_q(l)`.

**From below, for any angles.** Choose for each wire a class at random with probabilities `φ_p(i)`.
The lower bound for `κ` holds for each choice, hence for the average. For `m ≥ 5` use
`m ≤ m (m - 1) / 4` to supply the missing `(β/8) m`. Summing over `s`,

`S ≥ (1/3 - β/1000 - β/32) n (n - 1) - (1 - β/8) I`.

**From above, for good angles.** For a given `ε > 0` take the scale `N` of Section 6, and suppose that
`N ≤ n` and `M N ≤ n`. The choice of `δ` below ensures both when `M ≤ δ n`. Take the weights `w_Q` of
Section 5. In a cell where the sums are nearly affine take the angles of Section 2 for the vectors
`(α_p, β_p)`. Up to pairs of wires with nearby slopes, the inner sum over `s` is the absolute value
of `∑_s w_Q(s) pairing(φ_p, φ_q, s)`, hence nearly `|α_p β_q - β_p α_q| A_Q`, and the upper bound for `κ` applies. In the other cells `|κ| ≤ 4` and
`A_Q ≤ 30 n² / N²` suffice, because there are at most `ε N²` of them. For `k > 0` and
`C = 4k + 1` this gives, for these weights and angles,

`S ≤ (32/k + 8ρ + 240 ε/ρ) n² + 4 (k + 1)² (24 C² N M n + 32 C ε n²)`

for every `ρ > 0`.

**Conclusion.** Choose `k` large in terms of `β`, then `ρ`, then `ε`. This fixes `N₀`, and then `δ` is
chosen small. If `M ≤ δ n`, the right side of the upper bound is at most `β n² / 200`. As
a third of `β/8` is larger than `β/32 + β/1000`, comparing the two estimates gives `I > (1/3 + δ) n²`.

In numbers, the gain is `β/8 · 1/3 = β/24` and the loss from the lower bound is
`β/32 + β/1000`. This leaves more than `β/110`, and the upper bound uses at most `β/200` of it.

## 8. From arrangements to wiring diagrams

For `n > 0`, `pseudolineTame` in `Tame.lean` lets us take the first pseudoline to
`z = 0`. In `OneStep.lean`, `planeOneStep` straightens another curve near the origin
by matching crosscuts in opposite sectors. The homeomorphism fixes the lines already
straight there and is the identity outside the chosen ball. The inductions in
`Straighten.lean` give local straightness at all vertices on `z = 0`.

In those coordinates, the proof of `exists_lineAtInfinity_of_straight` in `Infinity.lean`
chooses `s` so that `[s : -1 : 0]` is not a vertex. For sufficiently small positive `u`,
the line `u x + s u y + z = 0` misses the vertices off `z = 0` and meets each other
pseudoline inside the neighbourhood where it is straight. Compactness keeps the rest of
each such curve away from that line. Pulling back gives a pseudoline avoiding every vertex
and crossing each original curve exactly once. This is `lineAtInfinityTheorem` in
`OneStep.lean`, repackaged as `lineAtInfinityExists` in `Main.lean`.

For a nonpencil, `wiringIncidence_of_lineAtInfinity` in `Sequences.lean` uses this result
and the sweep in `Sweep.lean` to obtain `WiringIncidence`. In `Transfer.lean`,
`exists_wiring_of_incidence` gives equality of total and per-curve counts after relabelling,
with each crossing size at most `A.maxMult`. Thus `small_mult_of_incidence` applies
`small_mult_wiring` under the original cap and transfers both conclusions to the arrangement.

In `Main.lean`, `small_mult_of_lineAtInfinity` combines these two implications.
Applying it to `lineAtInfinityExists` gives `small_mult_unconditional`, which proves the
compared `small_mult`. The conditional proof `small_mult_of_wiringTheorem` separately obtains
`WiringIncidence` from an assumed homeomorphism to a wiring diagram.
