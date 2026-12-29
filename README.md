# A Uniform Surplus Above n^2/3 Incidences for Low-Multiplicity Pseudoline Arrangements (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

There is an absolute constant `δ` in `(0, 1)` such that every arrangement of `n ≥ 3` pseudolines
in the real projective plane, not all through one point, in which at most `δ n` pseudolines pass
through each point has more than `(1/3 + δ) n²` incidences. Some pseudoline then contains more
than `(1/3 + δ) n` vertices, and at least `⌈n/3⌉ + 1`.

Pseudolines are arbitrary topological curves here. Nothing is assumed to be straight. This package
states and proves the result in Lean 4 with Mathlib.

## Scope and Verified Claims

`Challenge.lean` states **5** theorems and `Solution.lean` proves **5 of 5**, none of them with a
hypothesis from the literature. The topology that the main theorem needs rests on the Jordan curve
and Jordan–Schoenflies theorems of `Schoenflies/` (see Third-Party Code below). There is no `sorry` outside `Challenge.lean` and no `native_decide`, and the
only axioms are `propext`, `Classical.choice` and `Quot.sound`.

1. `PseudolineNOver3LowerBou.small_mult`: the lower bound for the incidences of an arrangement of
   pseudolines and the pseudoline with many vertices. Its proof finds a line at infinity for every
   nonempty arrangement (`lineAtInfinityTheorem`), reads off it the order of the vertices along each
   pseudoline, and compares the multiplicities and incidences with those of a wiring diagram.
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
- `Sweep.lean`: for a positive number of pseudolines, consistent orders of the vertices along
  them come from a wiring diagram.
- `Sphere.lean`, `Lift.lean`, `Plane.lean` and `Arrangement.lean` lift
  pseudolines to the sphere and draw them in the plane.
- `Tame.lean`, `Crosscut.lean`, `Straighten.lean`, `OneStep.lean` and `Infinity.lean` construct
  a line at infinity for every nonempty arrangement.
- `Sides.lean` and `Sequences.lean` read the orders of the vertices off a line at infinity.
  `Main.lean` proves the compared `small_mult` via `small_mult_unconditional`.
- `Schoenflies/`: the Jordan curve and Jordan–Schoenflies theorems, third-party code under the
  Apache License 2.0 (see Third-Party Code below).
- `Sanity.lean`: positive and negative examples and witnesses for the arrangement and diagram
  conditions. For `WiringTheorem` it has an equivalent statement and a condition that would refute it.
- `HelperTests.lean`: positive and negative tests for auxiliary definitions in the wiring bound and examples.
- `Verify.lean`: prints the axioms of the five compared declarations and supporting declarations,
  including those from the topology and the bundled Schoenflies library.
- `sources/proof.md`: the first written proof, by contradiction and a limit. Its last section lists
  the corrections made to it.
- `sources/verify.py`: the exact arithmetic checks and floating-point diagnostics described in
  Section 7 of `sources/proof.md`. It needs NumPy. No proof depends on it.
- `BARRIERS.md`: the status of each theorem, what became of the hypothesis `WiringTheorem`, and a
  comparison with the closest earlier results.

## Third-Party Code

The folder `Schoenflies/` holds 128 Lean files of
[schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean) by Álvaro Begué, at commit
`05a43d2`: the files that `Schoenflies.JordanClosed` and `Schoenflies.JordanSchoenflies` import.
They are copyright (c) 2026 Álvaro Begué and released under the Apache License 2.0, a copy of which
is `Schoenflies/LICENSE`. Every file keeps its upstream header. Every file was turned into a Lean
`module` file, and ten files were also changed for Lean and Mathlib v4.35.0, for
`autoImplicit = false` and for `module` files. Each file says so in its header, and `Schoenflies/NOTICE` lists the
changes.

## Prior Work and Antecedents

- Stefan Felsner, Jacob E. Goodman, *[Pseudoline arrangements](https://www.csun.edu/~ctoth/Handbook/chap5.pdf)*, Handbook of Discrete and Computational Geometry, 3rd edition (2017), Chapter 5, Theorem 5.1.4. Every arrangement of pseudolines is isomorphic to a wiring diagram. The alternative proof `small_mult_of_wiringTheorem` assumes this result for arrangements whose pseudolines do not all pass through one point. The compared `small_mult` uses the incidence data of a wiring diagram constructed from a line at infinity.
- Jacob E. Goodman, *[Proof of a conjecture of Burr, Grünbaum, and Sloane](https://www.sciencedirect.com/science/article/pii/0012365X80900965)*, Discrete Mathematics 32 (1980), 27–35. A duality principle for arrangements of pseudolines. We record Goodman’s wiring diagram theorem as quoted in Felsner and Goodman (2017), Theorem 5.1.4 in `README.md` under “Pseudoline arrangements”. The numbering is that of the handbook chapter. The original article was not read beyond its abstract. Lemma 2.2 of [`sources/proof.md`](sources/proof.md) gives the sweep by block reversals. For nonpencils, `wiringIncidence_of_lineAtInfinity` constructs the incidence data `WiringIncidence` used by `small_mult` from a line at infinity. The alternative proof `small_mult_of_wiringTheorem` assumes the isomorphism theorem for nonpencils.
- Zeye Han, *[A Note on the Weak Dirac Conjecture](https://arxiv.org/abs/1701.06266)*, Theorem 9. A point on at least ⌈n/3⌉ + 1 of the spanned lines, for n points in the real plane that do not all lie on one line. By duality this is the integer bound for n straight lines that do not all pass through one point, with no cap on the multiplicities. `small_mult` extends the integer bound to n ≥ 3 pseudolines, not all through one point, but only with at most δn of them through each point. Its proof averages the incidence surplus over the pseudolines and does not use Han’s argument.
- Frank de Zeeuw, *[Spanned lines and Langer's inequality](https://arxiv.org/abs/1802.08015)*, Theorem 1.1. At least n(n + 3)/3 incidences over the complex numbers when at most 2n/3 points are collinear. It applies to straight lines.
- Adrian Langer, *[Logarithmic orbifold Euler numbers of surfaces with applications](https://arxiv.org/abs/math/0012180)*, Proposition 11.3.1. The lower bound n²/3 + n for the incidences of n complex projective lines with no point on more than 2n/3 of them.
- Adrian Dumitrescu, *[The Dirac–Goodman–Pollack Conjecture](https://arxiv.org/abs/2204.06101)*, Theorems 8, 9 and 10. For pseudolines that do not all pass through one point, a pseudoline with at least n/845 vertices when n is large. Linearly many pseudolines with linearly many vertices each if every multiplicity is at most a fixed fraction of n below n. Arrangements with multiplicities at most 3 and at most n/2 + O(1) vertices on each line.
- Ben D. Lund, George B. Purdy, Justin W. Smith, *[A Pseudoline Counterexample to the Strong Dirac Conjecture](https://arxiv.org/abs/1202.3110)*, Theorem 3. Arrangements of 18j + 7 pseudolines with at most 8j + 2 vertices on each.
- I. N. Shnurnikov, *[A t_k Inequality for Arrangements of Pseudolines](https://doi.org/10.1007/s00454-015-9744-4)*, Discrete & Computational Geometry 55 (2016), 284–295. A linear inequality between the numbers of vertices of each multiplicity. Only the abstract was read.
- I. N. Shnurnikov, *[On the number of regions and multiplicities of vertices in plane arrangements](https://arxiv.org/abs/1203.1296)*, Theorem 3. The same inequality with proof, in Russian.
- Hoang-Ha Pham, Tien-Cuong Phi, *[A new progress on Weak Dirac conjecture](https://arxiv.org/abs/1607.08398)*. A point on at least n/26 + 2 spanned lines, for n ≥ 5 points that do not all lie on one line. The theorem is printed without n ≥ 5, which its proof uses. It fails for the three corners of a triangle, where every point lies on two spanned lines.
- Michael S. Payne, David R. Wood, *[Progress on Dirac's conjecture](https://arxiv.org/abs/1207.3594)*, Theorem 4. At least n²/37 incidences in the plane when at most n/37 points are collinear.
- Piotr Pokora, *[Hirzebruch-type inequalities viewed as tools in combinatorics](https://doi.org/10.37236/8335)*, Electronic Journal of Combinatorics 28(1) (2021), P1.9, Theorems 3 and 40. A survey of linear inequalities between the numbers of vertices of each multiplicity. Theorem 3 of the journal article states Melchior’s inequality for n ≥ 3 real projective lines that do not all pass through one point. Lemma 6.1 of [`sources/proof.md`](sources/proof.md) derives and uses the pseudoline version. Lean replaces this step with `block_bound` and `le_sum_kernel` in `CellSum.lean`.
- Matthew E. Kroeker, Ben Lund, *[Ordinary lines, point degrees, and matroid density](https://arxiv.org/abs/2610.21415)*, Theorem 1.3. One point of large degree for complex point sets.
- Rutger Campbell, Matthew E. Kroeker, Ben Lund, *[Characterizing real-representable matroids with large average hyperplane-size](https://arxiv.org/abs/2410.05513)*, Main Theorem. Average sizes of hyperplanes in real-representable matroids.
- Eberhard Melchior, *[Über Vielseite der projektiven Ebene](https://zbmath.org/0025.09105)*, Deutsche Mathematik 5 (1941), 461–475. We list Melchior’s inequality as quoted in Pokora (2021), Theorem 3 in `README.md` under “Hirzebruch-type inequalities viewed as tools in combinatorics”. The numbering is that of the journal edition of the survey. For real projective lines the inequality is t₂ ≥ 3 + ∑_{r ≥ 4} (r − 3)tᵣ for n ≥ 3 lines that do not all pass through one point, where tᵣ is the number of vertices of multiplicity r. The original article was not read because the full text was unavailable. Only the two reviews were read. Lemma 6.1 of [`sources/proof.md`](sources/proof.md) derives the inequality from Euler’s formula for n ≥ 3 pseudolines that do not all pass through one point. The written proof uses the lemma to bound the incidences by the numbers of double and triple vertices. The Lean proof does not prove or use the inequality. In its place, `block_bound` and `le_sum_kernel` in `CellSum.lean` use m ≤ m(m − 1)/4 for each crossing of m ≥ 5 wires.
- Martin de Borbon, Dmitri Panov, *[A Miyaoka–Yau inequality for hyperplane arrangements in CP^n](https://arxiv.org/abs/2411.09573)*, Journal of the London Mathematical Society 113(4) (2026), e70525, Theorem 7.39 and Conjecture 7.42. An inequality for simple matroids that are representable over the complex numbers. The authors conjecture it for arrangements of pseudolines that do not all pass through one point.
- Jürgen Richter-Gebert, Günter M. Ziegler, *[Zonotopal tilings and the Bohne–Dress theorem](https://doi.org/10.1090/conm/178/01902)*, Theorem 1.7. The correspondence between zonotopal tilings and liftings of oriented matroids.
- Omer Angel, Alexander E. Holroyd, Dan Romik, Bálint Virág, *[Random sorting networks](https://arxiv.org/abs/math/0609538)*, Theorem 1. The sequence of swap positions in a uniformly random sorting network is stationary, and the rescaled position of the first swap converges in distribution to a semicircle law.
- Duncan Dauvergne, *[The Archimedean limit of random sorting networks](https://arxiv.org/abs/1802.08934)*, Theorem 1. With probability tending to 1, all rescaled trajectories in a uniformly random sorting network are uniformly close to sine curves with random amplitudes and phases.
- József Beck, *[On the lattice property of the plane and some problems of Dirac, Motzkin and Erdős in combinatorial geometry](https://www.researchwithrutgers.org/en/publications/on-the-lattice-property-of-the-plane-and-some-problems-of-dirac-m/)*, Combinatorica 3 (1983), 281–297. A point on at least c n spanned lines, for n points that do not all lie on one line. Only the abstract was read.
- Endre Szemerédi, William T. Trotter, *[Extremal problems in discrete geometry](https://doi.org/10.1007/BF02579194)*, Theorem 3. A point on more than c n spanned lines, for n points that do not all lie on one line, from an upper bound for incidences.
- Sandip Das, Siddani Bhaskara Rao, Uma kant Sahoo, *[Pseudoline arrangement graphs: degree sequences and eccentricities](https://arxiv.org/abs/2103.02283)*, Theorem 1. The degree sequences of the finite plane graphs of simple arrangements in the Euclidean plane, in which all vertices are double points. The edges are the pieces between consecutive vertices, without the two unbounded pieces of each pseudoline.
- Ben Green, Terence Tao, *[On sets defining few ordinary lines](https://arxiv.org/abs/1208.4714)*, Theorem 1.3. The orchard problem for large sets of real points.
- Jonathan Lenchner, Rik Sengupta, *[In Search of Melchior's Ordinary Points](https://arxiv.org/abs/2608.24656)*, Theorem 5.4. At least three double points for lines that do not all pass through one point, also for pseudolines.
- Jürgen Bokowski, Piotr Pokora, *[On the Sylvester-Gallai and the orchard problem for pseudoline arrangements](https://arxiv.org/abs/1607.05864)*, Section 3 and Proposition 1.9. Small arrangements of pseudolines with many triple points.
- Michel Hua, *[A bigon-free dichotomy for pseudoline arrangements, after a note of Grothendieck](https://hexagonmath.org/2611.00188v2)*, Abstract. Arrangements in which no pseudoline carries exactly two vertices. Only the abstract was read.
- David Geis, *[Combinatorics of free and simplicial line arrangements](https://arxiv.org/abs/1809.09362)*, Page 12. Double points of pseudoline arrangements whose characteristic polynomials have only real roots.
- Dickson Y. B. Annor, Michael S. Payne, *[A Note on the Number of Regions in a Line Arrangement](https://arxiv.org/abs/2205.09304)*, Abstract. At least n²/6 regions for n straight lines with at most 2n/3 through each point. The abstract gives no bound for the incidences. Only the abstract was read.
- Martin de Borbon, *[Point-balanced arrangements in the real projective plane and the Hirzebruch property](https://arxiv.org/abs/2610.09826)*, Proposition 3.1 and Lemma 4.1. For n straight lines in the real projective plane that do not all pass through one point, Proposition 3.1 gives the sum of |∑ e^(2iθ)|² over all vertices as I − n(n + 3)/3 + 2‖M − (n/3)Id‖², where M is the sum of the orthogonal projections onto the lines spanned by the unit normals and ‖·‖ is the Frobenius norm. Here θ ranges over the line directions at each vertex. Lemma 4.1 treats the vanishing of the inner sum for two, three or four distinct directions. No surplus of order n² is proved there. In `Kernel.lean`, `square_sum` expands the squared modulus locally. For two, three or four angles whose cosines and sines each sum to zero, `exists_special_pair` finds two distinct indices for which the cosine of the angle difference is −1 or −1/2. The angles may repeat. The proof of `exists_kernel` uses these results through `exists_gain_fin` and `exists_gain` to modify the trigonometric kernel. Lean does not prove the global identity of Proposition 3.1.
- Ben Lund, *[Piercing spanned lines and hyperplanes](https://arxiv.org/abs/2610.25828)*, Abstract. A bound for the number of points whose spanned lines are all met by t other points. Only the abstract was read.
- Rutger Campbell, Jim Geelen, Matthew E. Kroeker, *[Average plane-size in complex-representable matroids](https://doi.org/10.1007/s00493-025-00181-z)*, Combinatorica 45 (2025), article 53, Abstract. Upper bounds for average sizes of flats. The abstract gives no lower bound for incidences. Only the abstract was read.

## Correction to a Note in the Statement Audit

`Verify.lean` asks for the axioms of 4802 declarations: the five compared theorems, 4796 other
theorems and one definition, `ArcData.localSequences` in `Sequences.lean`. The note under `scope` in
`PseudolineNOver3LowerBou/fidelity.json` counts this definition among the supporting theorems and
lemmas and says that no definition has a query of its own. Its total of 4802 is right.

## Corrections to the Search Log

The entries of the search log [`sources/litsearch.md`](sources/litsearch.md) are kept as they were written. Row C6 quotes
Main theorem 1 of Pham and Phi as printed, for all sets of n points that do not all lie on one line.
The proof there uses n ≥ 5, and for n = 3 the bound fails. The three corners of a triangle lie on two
spanned lines each, and 2 is less than 3/26 + 2. For n ≥ 4 the bound holds, because the theorem of
Han listed above gives ⌈n/3⌉ + 1, which is then at least n/26 + 2.

The summary under “Access and scope” in the log says that, apart from C3, C11, C12 and C17, the numbered
entries were checked in full-text sources. This is wrong for C24, the article of Hua. Only its abstract was
read, as row C24 itself says.

## Verification

```sh
lake build PseudolineNOver3LowerBou PseudolineNOver3LowerBou.Sanity Solution
lake env lean PseudolineNOver3LowerBou/Verify.lean
```

Companion archive page:
https://mathdiscoveries.org/results/surplus-above-n-2-3-incidences-in-pseudoline

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
