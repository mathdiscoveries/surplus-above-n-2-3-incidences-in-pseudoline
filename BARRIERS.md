# Formalization Status (`PseudolineNOver3LowerBou`)

**Remaining barriers: 0 of 5 compared theorems. External hypotheses: 1.**

All five compared theorems are proved. The only axioms are `propext`, `Classical.choice` and
`Quot.sound`, there is no `sorry` outside `Challenge.lean`, and there is no `native_decide`.

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `small_mult` | proved from the published theorem `WiringTheorem` | `Transfer` |
| 2 | `small_mult_wiring` | proved (unconditional) | `Surplus` |
| 3 | `vertices_finite` | proved (unconditional) | `Counting` |
| 4 | `incidences_eq_sum_vertsOn` | proved (unconditional) | `Counting` |
| 5 | `sum_mult_mul_pred` | proved (unconditional) | `Counting` |

## The external hypothesis `WiringTheorem`

*Every arrangement of pseudolines is isomorphic to a wiring diagram.* This is Theorem 5.1.4 in
Felsner and Goodman, *Pseudoline arrangements* (Handbook of Discrete and Computational Geometry,
3rd edition, 2017, Chapter 5), attributed there to Goodman (1980). The Lean statement leaves out
arrangements whose pseudolines all pass through one point, so it asks for less than the published
theorem gives.

- **Why it is not proved here.** The proof sweeps the arrangement by a moving pseudoline. This uses
  the Jordan curve theorem and the Schoenflies theorem for arbitrary continuous curves, and Mathlib
  has neither.
- **What it is used for.** It is used once, in `Transfer.lean`, to replace an arrangement by a wiring
  diagram. The multiplicities and the incidences are then compared in Lean.
- **What does not depend on it.** The bound for wiring diagrams and the three counting identities.
- **What would remove it.** A proof of the topological sweep for arbitrary pseudolines in Lean.
