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
- `BARRIERS.md`: the status of each theorem and of the one external hypothesis.

## Prior Work and Antecedents

- Stefan Felsner, Jacob E. Goodman, *[Pseudoline arrangements](https://www.csun.edu/~ctoth/Handbook/chap5.pdf)*, Handbook of Discrete and Computational Geometry, 3rd edition (2017), Chapter 5, Theorem 5.1.4. Every arrangement of pseudolines is isomorphic to a wiring diagram. The hypothesis `WiringTheorem` is this theorem for arrangements whose pseudolines do not all pass through one point.
- Jacob E. Goodman, *[Proof of a conjecture of Burr, Grünbaum, and Sloane](https://www.sciencedirect.com/science/article/pii/0012365X80900965)*, Discrete Mathematics 32 (1980), 27–35. A duality principle for arrangements of pseudolines. The handbook chapter attributes the wiring diagram theorem to this paper. Only the abstract was read.
- Zeye Han, *[A Note on Weak Dirac Conjecture](https://arxiv.org/abs/1701.06266)*, Theorem 9. A point on at least ⌈n/3⌉ + 1 of the spanned lines. By duality this is the integer consequence for straight lines.
- Frank de Zeeuw, *[Spanned lines and Langer's inequality](https://arxiv.org/abs/1802.08015)*, Theorem 1.1. At least n(n + 3)/3 incidences over the complex numbers when at most 2n/3 points are collinear. It applies to straight lines.
- Adrian Langer, *[Logarithmic orbifold Euler numbers of surfaces with applications](https://arxiv.org/abs/math/0012180)*, Proposition 11.3.1. The lower bound n²/3 + n for the incidences of n complex projective lines with no point on more than 2n/3 of them.
- Adrian Dumitrescu, *[The Dirac–Goodman–Pollack Conjecture](https://arxiv.org/abs/2204.06101)*, Theorems 8 and 9. Linearly many pseudolines with linearly many vertices each, and the constant 1/845 for one pseudoline.
- Ben D. Lund, George B. Purdy, Justin W. Smith, *[A Pseudoline Counterexample to the Strong Dirac Conjecture](https://arxiv.org/abs/1202.3110)*, Theorem 3. Arrangements of 18j + 7 pseudolines with at most 8j + 2 vertices on each.
- I. N. Shnurnikov, *[A t_k Inequality for Arrangements of Pseudolines](https://doi.org/10.1007/s00454-015-9744-4)*, Discrete & Computational Geometry 55 (2016), 284–295, arXiv:1203.1296. A linear inequality between the numbers of vertices of each multiplicity.
- Hoang-Ha Pham, Tien-Cuong Phi, *[A new progress on Weak Dirac conjecture](https://arxiv.org/abs/1607.08398)*, Main theorem 1. A point on at least n/26 + 2 spanned lines.
- Michael S. Payne, David R. Wood, *[Progress on Dirac's conjecture](https://arxiv.org/abs/1207.3594)*, Theorem 4. At least n²/37 incidences in the plane when at most n/37 points are collinear.
- Piotr Pokora, *[Hirzebruch-type inequalities viewed as tools in combinatorics](https://arxiv.org/abs/1808.09167)*, Theorems 1.3 and 5.6. A survey of linear inequalities between the numbers of vertices of each multiplicity.
- Matthew E. Kroeker, Ben Lund, *[Ordinary lines, point degrees, and matroid density](https://arxiv.org/abs/2610.21415)*, Theorem 1.3. One point of large degree for complex point sets.
- Rutger Campbell, Matthew E. Kroeker, Ben Lund, *[Characterizing real-representable matroids with large average hyperplane-size](https://arxiv.org/abs/2410.05513)*, Theorem 1.3. Average sizes of hyperplanes in real-representable matroids.
- Eberhard Melchior, *[Über Vielseite der projektiven Ebene](https://zbmath.org/0025.09105)*, Deutsche Mathematik 5 (1941), 461–475. The source of Melchior’s inequality, which the written proof uses and the Lean proof does not need. Only the reviews were read.
- Jürgen Richter-Gebert, Günter M. Ziegler, *[Zonotopal tilings and the Bohne–Dress theorem](https://science-to-touch.com/Articles/jrg/13_BohneDress.pdf)*, Theorem 1.7. The correspondence between zonotopal tilings and liftings of oriented matroids.
- Omer Angel, Alexander E. Holroyd, Dan Romik, Bálint Virág, *[Random sorting networks](https://arxiv.org/abs/math/0609538)*, Theorem 1. The limit shape of uniformly random networks of adjacent swaps.
- Duncan Dauvergne, *[The Archimedean limit of random sorting networks](https://arxiv.org/abs/1802.08934)*, Theorem 1. Trajectories in uniformly random sorting networks follow sine curves.
- József Beck, *[On the lattice property of the plane and some problems of Dirac, Motzkin and Erdős in combinatorial geometry](https://www.researchwithrutgers.org/en/publications/on-the-lattice-property-of-the-plane-and-some-problems-of-dirac-m/)*, Combinatorica 3 (1983), 281–297. A point on at least c n spanned lines. Only the abstract was read.
- Endre Szemerédi, William T. Trotter, *[Extremal problems in discrete geometry](https://trotter.math.gatech.edu/papers/38.pdf)*, Theorem 3. A point on more than c n spanned lines, from an upper bound for incidences.
- Sandip Das, Siddani Bhaskara Rao, Uma kant Sahoo, *[Pseudoline arrangement graphs: degree sequences and eccentricities](https://arxiv.org/abs/2103.02283)*, Theorem 1. Vertex counts of simple arrangements in wiring diagrams.
- Ben Green, Terence Tao, *[On sets defining few ordinary lines](https://arxiv.org/abs/1208.4714)*, Theorem 1.3. The orchard problem for large sets of real points.
- Jonathan Lenchner, Rik Sengupta, *[In Search of Melchior's Ordinary Points](https://arxiv.org/abs/2608.24656)*, Theorem 5.4. At least three double points, also for pseudolines.
- Jürgen Bokowski, Piotr Pokora, *[On the Sylvester-Gallai and the orchard problem for pseudoline arrangements](https://arxiv.org/abs/1607.05864)*, Section 3 and Proposition 1.9. Small arrangements of pseudolines with many triple points.
- Michel Hua, *[A bigon-free dichotomy for pseudoline arrangements, after a note of Grothendieck](https://hexagonmath.org/2611.00188v2)*, Abstract. Arrangements in which no two pseudolines bound a bigon. Only the abstract was read.
- David Geis, *[Combinatorics of free and simplicial line arrangements](https://arxiv.org/abs/1809.09362)*, Page 12. Double points of pseudoline arrangements whose characteristic polynomials have only real roots.

## Verification

```sh
lake build PseudolineNOver3LowerBou PseudolineNOver3LowerBou.Sanity Solution
lake env lean PseudolineNOver3LowerBou/Verify.lean
```

Companion archive page:
https://mathdiscoveries.org/results/surplus-above-n-2-3-incidences-in-pseudoline

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
