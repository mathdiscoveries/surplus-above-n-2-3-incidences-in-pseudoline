# Formalization Status (`PseudolineNOver3LowerBou`)

**Remaining barriers: 0 of 5 compared theorems. External hypotheses: 0.**

All five compared theorems are proved. The only axioms are `propext`, `Classical.choice` and
`Quot.sound`, there is no `sorry` outside `Challenge.lean`, and there is no `native_decide`.

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `small_mult` | proved (unconditional) | `Main` |
| 2 | `small_mult_wiring` | proved (unconditional) | `Surplus` |
| 3 | `vertices_finite` | proved (unconditional) | `Counting` |
| 4 | `incidences_eq_sum_vertsOn` | proved (unconditional) | `Counting` |
| 5 | `sum_mult_mul_pred` | proved (unconditional) | `Counting` |

## `WiringTheorem`, no longer assumed

Until December 2026 `small_mult` assumed `WiringTheorem`. It no longer does; the definition and its
`Sanity.lean` tests stay, and `small_mult_of_wiringTheorem` keeps the older route.

*Every arrangement of pseudolines is isomorphic to a wiring diagram.* This is Theorem 5.1.4 in
Felsner and Goodman, *Pseudoline arrangements* (Handbook of Discrete and Computational Geometry,
3rd edition, 2017, Chapter 5), attributed there to Goodman (1980). The Lean statement leaves out
arrangements whose pseudolines all pass through one point, so it asks for less than the published
theorem gives.

- **Why it was a hypothesis.** The proof sweeps the arrangement by a moving pseudoline. This uses
  the Jordan curve theorem and the Schoenflies theorem for arbitrary continuous curves, and Mathlib
  had neither. `Schoenflies/` now brings both into the package.
- **Alternative proof.** In `Transfer.lean`, `wiringIncidence_of_wiringTheorem` derives
  `WiringIncidence` from the homeomorphism in `WiringTheorem`. The conditional
  `small_mult_of_wiringTheorem` uses that implication. None of the five compared theorems
  depends on it.
- **Proof of the compared theorem.** In `OneStep.lean`, `lineAtInfinityTheorem` gives every
  arrangement with `n > 0` a pseudoline missing every vertex and crossing each pseudoline
  exactly once. In `Main.lean`, `lineAtInfinityExists` packages this result for
  `small_mult_of_lineAtInfinity`, which uses `wiringIncidence_of_lineAtInfinity` and
  `small_mult_of_incidence`. Applying `small_mult_of_lineAtInfinity` to `lineAtInfinityExists`
  proves `small_mult_unconditional`, the proof of `small_mult`.

## The closest earlier results

No Lean proof in this package uses the results in this section. `README.md` lists them with the other
related works.

- **The integer bound.** Han, *A Note on the Weak Dirac Conjecture*, Theorem 9: for n points of the
  plane that do not all lie on one line, some point is on at least ⌈n/3⌉ + 1 of the spanned lines. By
  duality this is the integer bound of `small_mult` for straight lines, with no cap on the
  multiplicities. `small_mult` has the bound for pseudolines, but only if at most δn of them pass
  through each point. It does not use Han's argument.
- **The number of incidences.** Langer, *Logarithmic orbifold Euler numbers of surfaces with
  applications*, Proposition 11.3.1: at least n²/3 + n incidences for n complex projective lines with
  at most 2n/3 of them through each point. `small_mult` gives more than (1/3 + δ)n² for pseudolines,
  under the much stronger cap δn.
- **Pseudolines under a cap.** Dumitrescu, *The Dirac–Goodman–Pollack Conjecture*, Theorem 9: if at
  most a fixed fraction of n below n of the pseudolines pass through each point, then linearly many
  pseudolines have linearly many vertices each. This is the closest earlier result found for general
  pseudolines. It does not state the constants. `small_mult` gives one pseudoline with more than
  (1/3 + δ)n vertices.
- **Few vertices on every pseudoline.** Lund, Purdy and Smith, *A Pseudoline Counterexample to the
  Strong Dirac Conjecture*, Theorem 3: for each positive integer j, an arrangement of n = 18j + 7
  pseudolines with at most 8j + 2 vertices on each. By their Section 3.1, (n − 1)/3 of these
  pseudolines pass through one vertex, so the cap δn of `small_mult` does not hold there if δ < 1/3
  and n is large. Their Problem 3 asks for infinitely many arrangements in which no vertex is on a
  number of pseudolines of order n and every pseudoline has at most n/(2 + ε) vertices for some
  ε > 0. `small_mult` shows that in such a family, for large n, some pseudoline has more than
  (1/3 + δ)n vertices. This limits ε and leaves open whether such a family exists.
- **A surplus when at most six pseudolines meet.** Here tᵣ is the number of vertices of multiplicity
  r. Melchior, *Über Vielseite der projektiven Ebene*: ∑ (3 − r)tᵣ ≥ 3 for n ≥ 3 pseudolines that do
  not all pass through one point. Only the reviews of this article were read. Shnurnikov, *On the
  number of regions and multiplicities of vertices in plane arrangements*, Theorem 3, and *A t_k
  Inequality for Arrangements of Pseudolines*: t₂ + (3/2)t₃ ≥ 8 + ∑_{r ≥ 4} (2r − 15/2)tᵣ if no vertex
  has multiplicity n, n − 1 or n − 2. The paper adds 5/7 of the first inequality and 4/7 of the
  second. For n ≥ 9 pseudolines with at most six through each point this gives at least
  (5/14)n(n − 1) incidences, and 5/14 is more than 1/3. The same sum fails for multiplicity 7. The cap
  δn of `small_mult` lets the multiplicities grow with n, but it covers these cases only for large n.
  Melchior's inequality is also Lemma 6.1 of `sources/proof.md`, the first written proof. The proof in
  the paper and the Lean proofs use neither inequality.
- **Families of straight lines.** Dumitrescu, Theorem 10: infinitely many arrangements of
  n straight lines with at most three lines through each vertex and at most n/2 + O(1) vertices on
  each line. The paper uses this theorem in the written proof of its corollary on families without
  rich vertices, to show δ ≤ 1/6. That corollary is not one of the five compared theorems, and it is
  not proved in Lean.
- **The defect at small crossings.** De Borbon, *Point-balanced arrangements in the real projective
  plane and the Hirzebruch property*, gives an identity for n nonconcurrent straight lines in the
  real projective plane. In Proposition 3.1 the sum of |∑ e^(2iθ)|² over all vertices equals
  I − n(n + 3)/3 + 2‖M − (n/3)Id‖², where θ ranges over the line directions at each vertex,
  M is the sum of the orthogonal projections onto the lines spanned by the unit normals and
  ‖·‖ is the Frobenius norm. Lemma 4.1 treats the cases of two, three and four distinct
  directions with sum zero. `Kernel.lean` treats the same sums, also for
  equal directions, and uses them to change the kernel. That paper proves no surplus of order n².
