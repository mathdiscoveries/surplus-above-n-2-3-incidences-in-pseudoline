/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Sequences
public import PseudolineNOver3LowerBou.OneStep

@[expose] public section

/-! # The main theorem through a line at infinity

The compared theorem `small_mult` lives here rather than in `Transfer.lean`, because its proof
without `WiringTheorem` uses this library, which itself imports `Transfer.lean`.

The route: a line at infinity for every nonempty arrangement (`LineAtInfinityExists`) gives
`WiringIncidence` (`wiringIncidence_of_lineAtInfinity`, `Sequences.lean`), and `WiringIncidence`
gives the bound (`small_mult_of_incidence`, `Transfer.lean`). `LineAtInfinityExists` is
`lineAtInfinityTheorem` (`OneStep.lean`) restated, so `small_mult_unconditional` needs no
hypothesis, and the compared `small_mult` is that theorem. `small_mult_of_wiringTheorem`
(`Transfer.lean`) keeps the older route from the published `WiringTheorem`. -/

namespace PseudolineNOver3LowerBou

/-- Every arrangement of `n > 0` pseudolines has a line at infinity: a pseudoline that misses
every vertex and crosses each pseudoline of the arrangement exactly once. -/
def LineAtInfinityExists : Prop :=
  ∀ (n : ℕ) (A : PseudolineArrangement n), 0 < n → Nonempty (LineAtInfinity A)

/-- Every arrangement of `n > 0` pseudolines has a line at infinity (`lineAtInfinityTheorem`). -/
theorem lineAtInfinityExists : LineAtInfinityExists := by
  intro n A hn
  obtain ⟨L, hL, hv, hm⟩ := lineAtInfinityTheorem n A hn
  exact ⟨⟨L, hL, hv, hm⟩⟩

/-- The surplus above `n ^ 2 / 3` for pseudoline arrangements of small multiplicity, assuming
only that every nonempty arrangement has a line at infinity. -/
theorem small_mult_of_lineAtInfinity (h : LineAtInfinityExists) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (n : ℕ) (A : PseudolineArrangement n),
      3 ≤ n → ¬ A.IsPencil → (A.maxMult : ℝ) ≤ δ * n →
        (1 / 3 + δ) * (n : ℝ) ^ 2 < A.incidences ∧
        ∃ l, (1 / 3 + δ) * (n : ℝ) < A.vertsOn l ∧ ⌈(n : ℚ) / 3⌉₊ + 1 ≤ A.vertsOn l :=
  small_mult_of_incidence (wiringIncidence_of_lineAtInfinity h)

/-- The surplus above `n ^ 2 / 3` for pseudoline arrangements of small multiplicity, with no
hypothesis. -/
theorem small_mult_unconditional :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (n : ℕ) (A : PseudolineArrangement n),
      3 ≤ n → ¬ A.IsPencil → (A.maxMult : ℝ) ≤ δ * n →
        (1 / 3 + δ) * (n : ℝ) ^ 2 < A.incidences ∧
        ∃ l, (1 / 3 + δ) * (n : ℝ) < A.vertsOn l ∧ ⌈(n : ℚ) / 3⌉₊ + 1 ≤ A.vertsOn l :=
  small_mult_of_lineAtInfinity lineAtInfinityExists

/-- The surplus above `n ^ 2 / 3` for pseudoline arrangements of small multiplicity. -/
theorem small_mult :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (n : ℕ) (A : PseudolineArrangement n),
      3 ≤ n → ¬ A.IsPencil → (A.maxMult : ℝ) ≤ δ * n →
        (1 / 3 + δ) * (n : ℝ) ^ 2 < A.incidences ∧
        ∃ l, (1 / 3 + δ) * (n : ℝ) < A.vertsOn l ∧ ⌈(n : ℚ) / 3⌉₊ + 1 ≤ A.vertsOn l :=
  small_mult_unconditional

end PseudolineNOver3LowerBou
