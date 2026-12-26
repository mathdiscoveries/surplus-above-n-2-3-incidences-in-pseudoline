# Search log

> This package omits the external script described here.

Claim: A Uniform Surplus Above n^2/3 Incidences for Low-Multiplicity Pseudoline Arrangements
Role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-23T08:27:31Z | hexagon |  |  | pseudoline arrangements Dirac incidence lower bound | 0 | 0 | records/20261223T082731Z-hexagon-pseudoline-arrangements-dirac-incidence.json |
| 2026-12-23T08:27:36Z | datacite |  |  | Lund AND (conjecture OR pseudolines) | 36 | 10 | records/20261223T082736Z-datacite-lund-and-conjecture-or-pseudolines.json |
| 2026-12-23T08:28:21Z | oeis |  |  | pseudoline arrangements | 10+ | 10 | records/20261223T082821Z-oeis-pseudoline-arrangements.json |
| 2026-12-23T08:28:32Z | scholar |  | novelty | rank three oriented matroid point degrees average line size weak Dirac |  | 10 | records/20261223T082831Z-scholar-rank-three-oriented-matroid-point-degree.json |
| 2026-12-23T08:28:42Z | core |  | novelty | sorting networks random pair crossing block size allowable sequences | 13345166 | 10 | records/20261223T082841Z-core-sorting-networks-random-pair-crossing-bl.json |
| 2026-12-23T08:29:14Z | hexagon |  |  | simple pseudoline arrangements number of vertices exact | 1 | 1 | records/20261223T082914Z-hexagon-simple-pseudoline-arrangements-number-of.json |
| 2026-12-23T08:29:27Z | hexagon |  |  | Böröczky configurations ordinary lines triple lines exact | 0 | 0 | records/20261223T082927Z-hexagon-b-r-czky-configurations-ordinary-lines-t.json |
| 2026-12-23T08:29:36Z | hexagon |  |  | pseudoline arrangements double and triple points orchard problem | 0 | 0 | records/20261223T082936Z-hexagon-pseudoline-arrangements-double-and-tripl.json |
| 2026-12-23T08:35:38Z | hexagon |  |  | straight lines with double and triple points Green Tao orchard problem | 0 | 0 | records/20261223T083538Z-hexagon-straight-lines-with-double-and-triple-po.json |
| 2026-12-23T09:06:29Z | arxiv |  |  | all:pseudoline AND all:Dirac | 2 | 2 | records/20261223T090629Z-arxiv-all-pseudoline-and-all-dirac.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | web | https://arxiv.org/pdf/2204.06101 | A. Dumitrescu, The Dirac–Goodman–Pollack Conjecture, Discrete & Computational Geometry 72 (2024), 728–742, doi:10.1007/s00454-023-00487-z, arXiv:2204.06101 | relative | Theorem 9: “there exist Ω(n) pseudolines whose local sequences have length (i.e., half-period) Ω(n).” Same cap, no product of constants above 1/3. Theorem 8 gives 1/845 for one wire for large n. |
| C2 | web | https://arxiv.org/pdf/1202.3110 | B. Lund, G. B. Purdy, J. W. Smith, A Pseudoline Counterexample to the Strong Dirac Conjecture, Electronic Journal of Combinatorics (2014), arXiv:1202.3110 | relative | Theorem 3: “n = 18j+7 pseudolines such that no pseudoline is incident to more than 8j + 2 vertices.” This upper bound tends to 4/9 after normalization and does not force failure for arbitrarily small δ. |
| C3 | web | https://doi.org/10.1007/s00454-015-9744-4 | I. N. Shnurnikov, A t_k Inequality for Arrangements of Pseudolines, Discrete & Computational Geometry 55(2) (2016), 284–295, doi:10.1007/s00454-015-9744-4, arXiv:1203.1296 | relative | Journal abstract only: “t_2+1.5t_3\ge 8+\sum _{k\ge 4}(2k-7.5)t_k” for M≤n−3. Shnurnikov bounds a linear combination and regions, leaving the quadratic pair weights uncontrolled at growing k. Full arXiv text under a different title gives the same inequality. |
| C4 | web | https://arxiv.org/pdf/1701.06266 | Z. Han, A Note on Weak Dirac Conjecture, Electronic Journal of Combinatorics (2017), arXiv:1701.06266 | relative | Theorem 9: “a point incident to at least ⌈n/3⌉ + 1 lines”. Matches the integer consequence for straight lines only and does not control the average by a fixed surplus. |
| C5 | web | https://arxiv.org/pdf/1802.08015 | F. de Zeeuw, Spanned lines and Langer's inequality, arXiv:1802.08015 | relative | Theorem 1.1: “with at most 2n/3 points collinear” gives Σ iℓᵢ ≥ n(n+3)/3 over C². Dual straight lines only, normalized gain 1/n. |
| C6 | web | https://arxiv.org/pdf/1607.08398 | A new progress on Weak Dirac conjecture, arXiv:1607.08398 | relative | Main theorem 1: “a point in at least n/26 +2 lines”. Real point sets, one point, smaller coefficient. |
| C7 | web | https://arxiv.org/pdf/1808.09167 | Hirzebruch-type inequalities viewed as tools in combinatorics, arXiv:1808.09167 | relative | Theorem 5.6: “t_d = t_{d−1} = t_{d−2} = t_{d−3} = 0.” Restates the linear Shnurnikov inequality with this stronger exclusion. Theorem 1.3 states Melchior for real lines. Neither supplies the surplus. |
| C8 | web | https://arxiv.org/pdf/1207.3594 | M. S. Payne, D. R. Wood, Progress on Dirac's conjecture, Zbl 1297.52005 | relative | Theorem 4: “at least n²/37 point-line incidences” for at most n/37 collinear in the plane. Smaller coefficient even on straight lines. |
| C9 | web | https://arxiv.org/pdf/2610.21415 | Kroeker, Lund, Ordinary lines, point degrees, and matroid density, arXiv:2610.21415 | relative | Theorem 1.3: “d_P(p) ≥ n + 1 − 2n/(d + 1)”. Affine dimension two gives one complex point of degree ≥ n/3+1. No arbitrary oriented representation or mean surplus. |
| C10 | web | https://arxiv.org/pdf/2410.05513 | Campbell, Kroeker, Lund, Characterizing real-representable matroids with large average hyperplane-size, arXiv:2410.05513 | relative | Theorem 1.3: “b_k(t) = Θ_k(t)”. Even the γ-Beck extension controls size averaged over hyperplanes, whereas I/n averages over elements and needs an explicit constant. |
| C11 | web | https://zbmath.org/0025.09105 | E. Melchior, Über Vielseite der projektiven Ebene, Deutsche Mathematik 5 (1941), 461–475 | relative | JFM 67.0733.04 review (abstract only), “Ein Vielseit ist die Figur von \(n\) (reellen) Geraden in der projektiven Ebene” and “die die Ebene in lauter Dreiecke aufteilen”. Kneser’s JFM 67.0733.04 review of Melchior (abstract only) describes real projective lines and studies triangular decompositions after general preliminaries, giving no uniform incidence surplus for arbitrary pseudolines. The accompanying Zbl 0025.09105 review uses I=0 for a different invariant. |
| C12 | web | https://www.sciencedirect.com/science/article/pii/0012365X80900965 | J. E. Goodman, Proof of a conjecture of Burr, Grünbaum, and Sloane, Discrete Mathematics 32 (1980), 27–35 | relative | Goodman (abstract only) establishes “a duality principle for arrangements of pseudolines” equating orchard optima, which concerns triples rather than total incidence. |
| C13 | web | https://www.csun.edu/~ctoth/Handbook/chap5.pdf | S. Felsner, J. E. Goodman, Pseudoline Arrangements, Handbook of Discrete and Computational Geometry, chapter 5 | relative | Theorem 5.1.4: “Every arrangement of pseudolines is isomorphic to a wiring diagram.” Transfers the model, provides no minimum sum of block lengths. |
| C14 | web | https://science-to-touch.com/Articles/jrg/13_BohneDress.pdf | J. Richter-Gebert, G. M. Ziegler, Zonotopal tilings and the Bohne–Dress theorem, Contemporary Mathematics 178 (1994), 211–232 | relative | Theorem 1.7: “there are canonical bijections” between weak and strong tilings and oriented matroid liftings. The correspondence gives no incidence estimate. |
| C15 | web | https://arxiv.org/pdf/math/0609538 | O. Angel, A. E. Holroyd, D. Romik, B. Virág, Random sorting networks, Advances in Mathematics 215 (2007), 839–868 | relative | Theorem 1: “Stationarity and semicircle law” for uniform networks of adjacent swaps. Only pair crossings and a distributional statement, without general block reversals. |
| C16 | web | https://arxiv.org/pdf/1802.08934 | D. Dauvergne, The Archimedean limit of random sorting networks, arXiv:1802.08934 | relative | Theorem 1: “Sine curve limit”. Uniform random sorting network trajectories concern pair swaps, without a worst-case estimate for multiple crossings. |
| C17 | web | https://www.researchwithrutgers.org/en/publications/on-the-lattice-property-of-the-plane-and-some-problems-of-dirac-m/ | J. Beck, On the lattice property of the plane and some problems of Dirac, Motzkin and Erdős in combinatorial geometry, Combinatorica 3 (1983), 281–297 | relative | Beck (abstract only) says “for some point of S the number of connecting lines through it exceeds c · n” and bounds distinct lines under a collinearity cap, without a specified average surplus or arbitrary pseudolines. |
| C18 | web | https://trotter.math.gatech.edu/papers/38.pdf | E. Szemerédi, W. T. Trotter, Extremal problems in discrete geometry, Combinatorica 3 (1983), 381–392 | relative | Theorem 3: “There exists a constant c₃>0” giving one point on more than c₃n spanned lines in the plane. Theorem 1 is an incidence upper bound. Neither gives the required mean. |
| C19 | web | https://arxiv.org/pdf/math/0012180 | A. Langer, Logarithmic orbifold Euler numbers of surfaces with applications, Proceedings of the London Mathematical Society 86 (2003), 358–396 | relative | Proposition 11.3.1, (11.3.1.1): “Σ_{r≥2} rt_r ≥ ⌈k²/3 + k⌉” if no r>2k/3 occurs. Complex projective lines only. With k=n the additive n gives no fixed quadratic surplus. |
| C20 | web | https://arxiv.org/pdf/2103.02283 | Das, Rao and Sahoo, Pseudoline arrangement graphs: degree sequences and eccentricities | relative | Theorem 1: “d₃ = 2(n − d₂) and d₄ = n(n − 5)/2 + d₂”. Simple wiring diagrams have n(n−1)/2 vertices by summing the three counts, each of multiplicity two. |
| C21 | web | https://arxiv.org/pdf/1208.4714 | Green and Tao, On sets defining few ordinary lines | relative | Theorem 1.3: “no more than ⌊n(n − 3)/6⌋ + 1 lines that are 3-rich” for sufficiently large real planar sets, tight by cubic examples. Dual straight arrangements with double and triple points have I=n(n−1)−3t₃. |
| C22 | web | https://arxiv.org/pdf/2608.24656 | Jonathan Lenchner and Rik Sengupta, In Search of Melchior’s Ordinary Points | relative | Theorem 5.4 and following extension: “there must be at least three ordinary points.” Also applies to pseudolines, a constant lower bound on double crossings only. |
| C23 | web | https://arxiv.org/pdf/1607.05864 | Bokowski and Pokora, On the Sylvester-Gallai and the orchard problem for pseudoline arrangements | relative | Section 3: “12 pseudolines, 19 triple points, and 9 double points”. This gives I=75 and M/n=1/4, outside arbitrarily small caps. Proposition 1.9 excludes 26 triple points on 13 pseudolines, also a finite case. |
| C24 | web | https://hexagonmath.org/2611.00188v2 | Michel Hua, A bigon-free dichotomy for pseudoline arrangements, after a note of Grothendieck | relative | Hua (abstract only) treats arrangements “without bigonal pseudolines” and guarantees one of a few small configurations apart from a four-line case, with no quantitative incidence sum in the abstract. |
| C25 | arxiv | https://arxiv.org/pdf/1809.09362 | Combinatorics of free and simplicial line arrangements | relative | Page 12 restricts the Dirac–Motzkin discussion to “real pseudoline arrangements whose characteristic polynomials have only real roots.” This concerns double points with an extra polynomial hypothesis, not a total incidence surplus under the multiplicity cap. |

## Unavailable

## Not searched

- export.arxiv.org initially deferred, subsequently searched (see Searches). Initial deferral under the specified cooldown until 2026-12-23T08:43:38Z. Used arxiv.org web results and paper PDFs.
- Unindexed seminar notes and print-only material excluded. Initial C11 attempts before the successful review retrieval follow. Google Books volume 5 did not expose pp. 461–475, Archive.org title search returned zero, MathSciNet MR0004476 required access, and the zbMATH API record 0025.09105 had empty editorial contributions and links. The original article remains unavailable. Both reviews were read.

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

## Restatements

A. Oriented matroids. Under rank-three topological representation, take any simple rank-three oriented matroid on n ≥ 3 elements. Rank-two flats are crossings and elements are pseudolines. For some universal 0 < δ < 1, largest flat size ≤ δn implies the sum of rank-two flat sizes exceeds (1/3+δ)n².

B. Probability. For each such non-pencil projective arrangement of n ≥ 3 wires in a wiring diagram, sample an unordered wire pair uniformly. Let R be the size of the block reversed when they cross. There exists 0 < δ < 1 such that if R ≤ δn almost surely then E[1/(R−1)] > (1/3+δ)n/(n−1), since blocks are sampled proportional to their pair counts. Multiwire reversals allowed, each pair crosses once. In both languages the mean number of flats or blocks per element exceeds (1/3+δ)n, yielding the stated integer consequence.

A. Scholar query “rank three oriented matroid point degrees average line size weak Dirac” returned ten records including C20, restricted to simple arrangements. The arXiv follow-up led to C9–C10. No matching oriented-matroid bound identified there.

B. CORE query “sorting networks random pair crossing block size allowable sequences” returned ten broad matches including genome rearrangements and allowable sequences, without the required expectation inequality. The arXiv follow-up found random adjacent-swap models C15–C16.

## arXiv (web search fallback)

UTC records the time of logging. Returned counts refer to web result entries, including repeated works.

| time_utc | query | returned | outcome |
|---|---|---|---|
| 2026-12-23T08:36:27Z | site:arxiv.org pseudoline arrangements weak Dirac n/3 incidences Lund | 9 | ok |
| 2026-12-23T08:36:27Z | site:arxiv.org oriented matroid point degrees average line size Kroeker | 7 | ok |
| 2026-12-23T08:36:27Z | site:arxiv.org sorting networks random pair crossing block size allowable sequences | 6 | ok |

## Special cases

Scope is a class. The same parameter can always be reduced, so the comparisons below use 0 < δ ≤ 1/12. This is a sufficient range for comparing the two cases only.

- “simple pseudoline arrangements number of vertices exact” (Hexagon 1, web 16). For simple pseudoline arrangements, Theorem 1 of Das, Rao and Sahoo (C20, arXiv:2103.02283) gives a vertex count of n(n−1)/2 by summing the degree counts in the wiring diagram (C13), hence I=n(n−1) agrees with the strict bound whenever 2≤δn, including equality in the cap.
- “straight lines with double and triple points Green Tao orchard problem” (Hexagon 0, web 14). For straight lines with double and triple points, Theorem 1.3 of Green and Tao (C21, arXiv:1208.4714) gives the sharp minimum I=n(n−1)−3(⌊n(n−3)/6⌋+1) for sufficiently large n by duality and Proposition 2.6 on cubic subgroups, agreeing with the strict bound for 3≤δn. In the remaining finite range the sharp theorem is not invoked. Each crossing accounts for at most twice its incidence weight in the ordered pair count, so I≥n(n−1)/2 in this subclass, sufficient even at n=3/δ.
- “pseudoline arrangements double and triple points orchard problem” (Hexagon 0, web 16) also returned C23. The straight-line extremum has not been attributed to nonstretchable arrangements. The Böröczky family with half its points at infinity (Green and Tao, discussion following Theorem 1.2) was excluded because the dual pencil has size n/2.

## Access and scope

C3 journal abstract only plus full preprint. C12 and C17 abstract only via indexed publisher and institutional abstract text. C11 uses the JFM review as an abstract, with both reviews saved in records/melchior.html. Other numbered entries checked in full-text sources. C7 and C23 provide supplementary context only. No mathematical probes used.


## C11 access follow-up

Searches for “Über Vielseite der projektiven Ebene” with “abstract” and MR0004476, German searches for “Vielseite” with “Satz” and “Doppelpunkte”, and volume searches targeting HathiTrust, GDZ, DigiZeitschriften and Archive.org yielded no original passage. Wikimedia Commons' Deutsche Mathematik 1941 category lists only two images, neither the article. C22's abstract attributes a guarantee of at least three ordinary points to Melchior for nonconcurrent real lines. This is independent secondary evidence only. The later JFM retrieval supplies the accepted review.

## Additional source checks

- Web searches for “Über Vielseite der projektiven Ebene” with reprint, translation and original PDF, and “Deutsche Mathematik” Band 5 1940 1941 digital library scan Melchior Göttingen “461” yielded secondary discussions but no readable original for C11. The final C11 entry uses the review retrieved directly from the supplied zbMATH page.
- Web queries for pseudolines “weak Dirac” pseudoline arrangements n/3 incidences 2026 average inequality oriented matroids and “pseudoline arrangements” “Langer” incidence lower bound pseudolines n² 2026 returned C2, C4, C6, C7, C9 and related material without a direct implication identified.
- C3 original abstract at https://doi.org/10.1007/s00454-015-9744-4 states “which holds if no more than \(n-3\) pseudolines intersect at one point.” C3's displayed inequality above uses normalized mathematical typography.
