# A Uniform Surplus Above n^2/3 Incidences for Low-Multiplicity Pseudoline Arrangements (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

There is an absolute constant `δ` in `(0, 1)` such that every arrangement of `n ≥ 3` pseudolines
in the real projective plane, not all through one point, in which at most `δ n` pseudolines pass
through each point has more than `(1/3 + δ) n²` incidences. Some pseudoline then contains more
than `(1/3 + δ) n` vertices, and at least `⌈n/3⌉ + 1`.

Pseudolines are arbitrary topological curves here. Nothing is assumed to be straight. This package
states and proves the result in Lean 4 with Mathlib.

## Scope and Verified Claims

`Challenge.lean` states **5** theorems and `Solution.lean` proves **5 of 5**. Four of them have no
hypothesis from the literature. The main theorem has one, `WiringTheorem`, a published theorem that
Mathlib does not have. There is no `sorry` outside `Challenge.lean` and no `native_decide`, and the
only axioms are `propext`, `Classical.choice` and `Quot.sound`.

1. `PseudolineNOver3LowerBou.small_mult`: the lower bound for the incidences of an arrangement of
   pseudolines and the pseudoline with many vertices. It assumes `WiringTheorem`: every arrangement
   of pseudolines, not all through one point, is isomorphic to a wiring diagram.
2. `PseudolineNOver3LowerBou.small_mult_wiring`: the same bound for wiring diagrams, with no
   hypothesis from the literature.
3. `PseudolineNOver3LowerBou.vertices_finite`: an arrangement has finitely many vertices.
4. `PseudolineNOver3LowerBou.incidences_eq_sum_vertsOn`: the number of incidences is the sum over
   the pseudolines of the number of vertices on each.
5. `PseudolineNOver3LowerBou.sum_mult_mul_pred`: `∑ r_v (r_v - 1) = n (n - 1)`.

The theorems give no numerical value for `δ`.

## Layout

- `Challenge.lean`: the definitions and the five statements, on top of Mathlib only.
- `Solution.lean`: the same five statements, proved by the library.
- `PseudolineNOver3LowerBou/Defs.lean`: the definitions.
- `Counting.lean`: the three counting identities.
- `Lines.lean`, `Conic.lean`, `Wires.lean`: examples of arrangements, and wires as simple closed
  curves.
- `Sine.lean`, `Isotropic.lean`, `Kernel.lean`, `Average.lean`: the trigonometric inequality and its
  gain at crossings of two, three or four wires.
- `Hats.lean`, `Order.lean`, `Green.lean`, `Cells.lean`: sums of weights below a height, and the
  splitting of the crossings among the cells of a grid.
- `Scale.lean`, `Mesh.lean`: a bounded scale at which these sums are nearly affine on most cells.
- `Pairs.lean`, `CellSum.lean`, `Surplus.lean`: the bound for wiring diagrams.
- `Transfer.lean`: from wiring diagrams to arrangements of pseudolines.
- `Sanity.lean`: positive and negative examples and witnesses for the arrangement and diagram
  conditions. For `WiringTheorem` it has an equivalent statement and a condition that would refute it.
- `HelperTests.lean`: positive and negative tests for the public definitions that only the proofs use.
- `Verify.lean`: prints the axioms of the compared theorems and of the library.
- `sources/proof.md`: the first written proof, by contradiction and a limit. Its last section lists
  the corrections made to it.
- `sources/verify.py`: the checks of finite ingredients that `sources/proof.md` describes in its
  Section 7. It needs NumPy and runs in about ten seconds. No proof depends on it.
- `BARRIERS.md`: the status of each theorem and of the one external hypothesis.

## Prior Work and Antecedents

- Stefan Felsner, Jacob E. Goodman, *[Pseudoline arrangements](https://www.csun.edu/~ctoth/Handbook/chap5.pdf)*, Handbook of Discrete and Computational Geometry, 3rd edition (2017), Chapter 5, Theorem 5.1.4. Every arrangement of pseudolines is isomorphic to a wiring diagram. The hypothesis `WiringTheorem` is this theorem for arrangements whose pseudolines do not all pass through one point.
- Jacob E. Goodman, *[Proof of a conjecture of Burr, Grünbaum, and Sloane](https://www.sciencedirect.com/science/article/pii/0012365X80900965)*, Discrete Mathematics 32 (1980), 27–35. A duality principle for arrangements of pseudolines. The handbook chapter attributes the wiring diagram theorem to this paper. Only the abstract was read.
- Zeye Han, *[A Note on the Weak Dirac Conjecture](https://arxiv.org/abs/1701.06266)*, Theorem 9. A point on at least ⌈n/3⌉ + 1 of the spanned lines, for n points that do not all lie on one line. By duality this is the integer bound for n straight lines that do not all pass through one point, with no cap on the multiplicities. `small_mult` extends the integer bound to n ≥ 3 pseudolines, not all through one point, but only with at most δn of them through each point, and it assumes `WiringTheorem`. Its proof averages the incidence surplus over the pseudolines and does not use Han’s argument.
- Frank de Zeeuw, *[Spanned lines and Langer's inequality](https://arxiv.org/abs/1802.08015)*, Theorem 1.1. At least n(n + 3)/3 incidences over the complex numbers when at most 2n/3 points are collinear. It applies to straight lines.
- Adrian Langer, *[Logarithmic orbifold Euler numbers of surfaces with applications](https://arxiv.org/abs/math/0012180)*, Proposition 11.3.1. The lower bound n²/3 + n for the incidences of n complex projective lines with no point on more than 2n/3 of them.
- Adrian Dumitrescu, *[The Dirac–Goodman–Pollack Conjecture](https://arxiv.org/abs/2204.06101)*, Theorems 8, 9 and 10. For pseudolines that do not all pass through one point, a pseudoline with at least n/845 vertices when n is large. Linearly many pseudolines with linearly many vertices each if every multiplicity is at most a fixed fraction of n below n. Arrangements with multiplicities at most 3 and at most n/2 + O(1) vertices on each line.
- Ben D. Lund, George B. Purdy, Justin W. Smith, *[A Pseudoline Counterexample to the Strong Dirac Conjecture](https://arxiv.org/abs/1202.3110)*, Theorem 3. Arrangements of 18j + 7 pseudolines with at most 8j + 2 vertices on each.
- I. N. Shnurnikov, *[A t_k Inequality for Arrangements of Pseudolines](https://doi.org/10.1007/s00454-015-9744-4)*, Discrete & Computational Geometry 55 (2016), 284–295. A linear inequality between the numbers of vertices of each multiplicity. Only the abstract was read.
- I. N. Shnurnikov, *[On the number of regions and multiplicities of vertices in plane arrangements](https://arxiv.org/abs/1203.1296)*, Theorem 3. The same inequality with proof, in Russian.
- Hoang-Ha Pham, Tien-Cuong Phi, *[A new progress on Weak Dirac conjecture](https://arxiv.org/abs/1607.08398)*. A point on at least n/26 + 2 spanned lines, for n ≥ 5 points that do not all lie on one line. The theorem is printed without n ≥ 5, which its proof uses. It fails for the three corners of a triangle, where every point lies on two spanned lines.
- Michael S. Payne, David R. Wood, *[Progress on Dirac's conjecture](https://arxiv.org/abs/1207.3594)*, Theorem 4. At least n²/37 incidences in the plane when at most n/37 points are collinear.
- Piotr Pokora, *[Hirzebruch-type inequalities viewed as tools in combinatorics](https://doi.org/10.37236/8335)*, Electronic Journal of Combinatorics 28(1) (2021), P1.9, Theorems 3 and 40. A survey of linear inequalities between the numbers of vertices of each multiplicity.
- Matthew E. Kroeker, Ben Lund, *[Ordinary lines, point degrees, and matroid density](https://arxiv.org/abs/2610.21415)*, Theorem 1.3. One point of large degree for complex point sets.
- Rutger Campbell, Matthew E. Kroeker, Ben Lund, *[Characterizing real-representable matroids with large average hyperplane-size](https://arxiv.org/abs/2410.05513)*, Theorem 1.3. Average sizes of hyperplanes in real-representable matroids.
- Eberhard Melchior, *[Über Vielseite der projektiven Ebene](https://zbmath.org/0025.09105)*, Deutsche Mathematik 5 (1941), 461–475. Lemma 6.1 of the written proof in [`sources/proof.md`](sources/proof.md) derives Melchior’s inequality t₂ ≥ 3 + ∑_{r ≥ 4} (r − 3)tᵣ from Euler’s formula, for n ≥ 3 pseudolines that do not all pass through one point, where tᵣ is the number of vertices of multiplicity r. The written proof uses the lemma to bound the incidences by the numbers of double and triple vertices. The Lean proof does not prove or use the inequality. In its place, `block_bound` and `le_sum_kernel` in `CellSum.lean` use m ≤ m(m − 1)/4 for each crossing of m ≥ 5 wires. Only the reviews of the article were read, because the full text was not available. Pokora’s survey, listed separately, states the inequality under Melchior’s name.
- Martin de Borbon, Dmitri Panov, *[A Miyaoka–Yau inequality for hyperplane arrangements in CP^n](https://arxiv.org/abs/2411.09573)*, Journal of the London Mathematical Society 113(4) (2026), e70525, Theorem 7.39 and Conjecture 7.42. An inequality for matroids that are representable over the complex numbers. The authors conjecture it for arrangements of pseudolines that do not all pass through one point.
- Jürgen Richter-Gebert, Günter M. Ziegler, *[Zonotopal tilings and the Bohne–Dress theorem](https://doi.org/10.1090/conm/178/01902)*, Theorem 1.7. The correspondence between zonotopal tilings and liftings of oriented matroids.
- Omer Angel, Alexander E. Holroyd, Dan Romik, Bálint Virág, *[Random sorting networks](https://arxiv.org/abs/math/0609538)*, Theorem 1. The sequence of swap positions in a uniformly random sorting network is stationary, and the rescaled position of the first swap converges in distribution to a semicircle law.
- Duncan Dauvergne, *[The Archimedean limit of random sorting networks](https://arxiv.org/abs/1802.08934)*, Theorem 1. With probability tending to 1, all rescaled trajectories in a uniformly random sorting network are uniformly close to sine curves with random amplitudes and phases.
- József Beck, *[On the lattice property of the plane and some problems of Dirac, Motzkin and Erdős in combinatorial geometry](https://www.researchwithrutgers.org/en/publications/on-the-lattice-property-of-the-plane-and-some-problems-of-dirac-m/)*, Combinatorica 3 (1983), 281–297. A point on at least c n spanned lines, for n points that do not all lie on one line. Only the abstract was read.
- Endre Szemerédi, William T. Trotter, *[Extremal problems in discrete geometry](https://doi.org/10.1007/BF02579194)*, Theorem 3. A point on more than c n spanned lines, for n points that do not all lie on one line, from an upper bound for incidences.
- Sandip Das, Siddani Bhaskara Rao, Uma kant Sahoo, *[Pseudoline arrangement graphs: degree sequences and eccentricities](https://arxiv.org/abs/2103.02283)*, Theorem 1. The degree sequences of the plane graphs of simple arrangements, in which all vertices are double points.
- Ben Green, Terence Tao, *[On sets defining few ordinary lines](https://arxiv.org/abs/1208.4714)*, Theorem 1.3. The orchard problem for large sets of real points.
- Jonathan Lenchner, Rik Sengupta, *[In Search of Melchior's Ordinary Points](https://arxiv.org/abs/2608.24656)*, Theorem 5.4. At least three double points for lines that do not all pass through one point, also for pseudolines.
- Jürgen Bokowski, Piotr Pokora, *[On the Sylvester-Gallai and the orchard problem for pseudoline arrangements](https://arxiv.org/abs/1607.05864)*, Section 3 and Proposition 1.9. Small arrangements of pseudolines with many triple points.
- Michel Hua, *[A bigon-free dichotomy for pseudoline arrangements, after a note of Grothendieck](https://hexagonmath.org/2611.00188v2)*, Abstract. Arrangements in which no two pseudolines bound a bigon. Only the abstract was read.
- David Geis, *[Combinatorics of free and simplicial line arrangements](https://arxiv.org/abs/1809.09362)*, Page 12. Double points of pseudoline arrangements whose characteristic polynomials have only real roots.
- Dickson Y. B. Annor, Michael S. Payne, *[A Note on the Number of Regions in a Line Arrangement](https://arxiv.org/abs/2205.09304)*, Abstract. At least n²/6 regions for n straight lines with at most 2n/3 through each point. No bound for the incidences. Only the abstract was read.
- Martin de Borbon, *[Point-balanced arrangements in the real projective plane and the Hirzebruch property](https://arxiv.org/abs/2610.09826)*, Abstract. Arrangements of 3k straight lines with exactly k + 1 vertices on each line. No bound for other arrangements in the abstract. Only the abstract was read.
- Ben Lund, *[Piercing spanned lines and hyperplanes](https://arxiv.org/abs/2610.25828)*, Abstract. A bound for the number of points whose spanned lines are all met by t other points. Only the abstract was read.
- Rutger Campbell, Jim Geelen, Matthew E. Kroeker, *[Average plane-size in complex-representable matroids](https://doi.org/10.1007/s00493-025-00181-z)*, Combinatorica 45 (2025), article 53, Abstract. Upper bounds for average sizes of flats. The abstract gives no lower bound for incidences. Only the abstract was read.

## Correction to the Search Log

The search log [`sources/litsearch.md`](sources/litsearch.md) is kept as it was written. Row C6 quotes
Main theorem 1 of Pham and Phi as printed, for all sets of n points that do not all lie on one line.
The proof there uses n ≥ 5, and for n = 3 the bound fails. The three corners of a triangle lie on two
spanned lines each, and 2 is less than 3/26 + 2. For n ≥ 4 the bound holds, because the theorem of
Han listed above gives ⌈n/3⌉ + 1, which is then at least n/26 + 2.

## Verification

```sh
lake build PseudolineNOver3LowerBou PseudolineNOver3LowerBou.Sanity Solution
lake env lean PseudolineNOver3LowerBou/Verify.lean
```

Companion archive page:
https://mathdiscoveries.org/results/surplus-above-n-2-3-incidences-in-pseudoline

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after the audit, with its Lean code unchanged, also carries its digest at the audit.
