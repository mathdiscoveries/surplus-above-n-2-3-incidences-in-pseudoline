# The proof that Lean checks

`proof.md` assumes that no `δ` works, takes a sequence of counterexamples and passes to a limit.
The Lean proof uses the same main idea, an inequality for angles in isotropic position with a gain
at crossings of few wires. It works with one wiring diagram at a time and takes no limit of
arrangements. This file describes that proof and says where it differs.

## Correspondence with `proof.md`

| `proof.md` | Lean | Difference |
|---|---|---|
| Section 1, integer bound | `Surplus.lean` | averaging gives a wire with more than `(1/3 + δ) n` crossings, and `δ n ≥ 2` gives the integer bound |
| Section 1, contradiction sequence | not used | `δ` is chosen directly |
| Lemmas 2.1 and 2.2, wiring diagram | hypothesis `WiringTheorem`, used in `Transfer.lean` | cited theorem |
| Lemma 2.3, zonotopal tiling | `Order.lean`, `Green.lean` | sums of weights below a height, with no tiling |
| Section 3, limits and densities | `Hats.lean`, `Cells.lean`, `Scale.lean`, `Mesh.lean` | cells of a grid whose size is bounded |
| Lemma 4.1, isotropic position | `Isotropic.lean` | finitely many vectors, no continuity in the vectors |
| Lemma 4.2, Fourier inequality | `Sine.lean`, `Kernel.lean` | the stability part is built into the kernel |
| Section 5, Lusin and Tietze, Lemma 5.1 | `Average.lean`, `CellSum.lean` | angles are constant on a cell |
| Lemma 6.1, Melchior's inequality | not used | replaced by `m ≤ m (m - 1) / 4` for `m ≥ 5` |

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

## 8. From arrangements to wiring diagrams (`Transfer.lean`)

`WiringTheorem` gives a homeomorphism of the projective plane that takes the pseudolines to the
wires of a diagram. Two wires of the drawing meet in exactly one point, the middle of the strip of
their common crossing. So the vertices of the arrangement correspond to the crossings of the
diagram, with the same multiplicities, and Theorem `small_mult_wiring` gives `small_mult`.
