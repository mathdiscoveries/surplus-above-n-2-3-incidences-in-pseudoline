/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Incidences in pseudoline arrangements without rich vertices: statements

The projective plane carries its quotient topology and pseudolines are arbitrary
topological curves in it. Nothing is assumed to be straight. The theorem names are
those of the proofs imported by `Solution.lean`. -/

@[expose] public section

namespace PseudolineNOver3LowerBou

/-! ## The projective plane -/

/-- The real projective plane: the lines through the origin of `ℝ³`. -/
def RP2 : Type := Projectivization ℝ (Fin 3 → ℝ)

/-- The quotient topology of the nonzero vectors of `ℝ³` modulo scaling. -/
noncomputable instance RP2.instTopologicalSpace : TopologicalSpace RP2 :=
  TopologicalSpace.coinduced
    (fun v : {v : Fin 3 → ℝ // v ≠ 0} => (Projectivization.mk ℝ v.1 v.2 : RP2)) inferInstance

/-- The nonzero vector `v` gives homogeneous coordinates of the point `p`. -/
def Represents (v : Fin 3 → ℝ) (p : RP2) : Prop :=
  ∃ hv : v ≠ 0, Projectivization.mk ℝ v hv = p

/-! ## Pseudolines and their arrangements -/

/-- A simple closed curve: the image of a loop `γ` on `[0, 1]` that is injective
on `[0, 1)`. -/
def IsSimpleClosedCurve (L : Set RP2) : Prop :=
  ∃ γ : ℝ → RP2, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧
    Set.InjOn γ (Set.Ico 0 1) ∧ γ '' Set.Icc 0 1 = L

/-- A pseudoline: a simple closed curve whose complement is connected. -/
def IsPseudoline (L : Set RP2) : Prop :=
  IsSimpleClosedCurve L ∧ IsConnected Lᶜ

/-- The curves `K` and `L` cross at `p`: some homeomorphism from an open
neighbourhood of `p` onto an open set of `ℝ²` takes `p` to the origin, `K` to the
line `x = 0` and `L` to the line `y = 0`. -/
def CrossesAt (K L : Set RP2) (p : RP2) : Prop :=
  ∃ e : OpenPartialHomeomorph RP2 (ℝ × ℝ), p ∈ e.source ∧ e p = (0, 0) ∧
    ∀ q ∈ e.source, (q ∈ K ↔ (e q).1 = 0) ∧ (q ∈ L ↔ (e q).2 = 0)

/-- An arrangement of `n` pseudolines: `n` distinct pseudolines such that every
two of them meet in exactly one point and cross there. -/
structure PseudolineArrangement (n : ℕ) where
  /-- The pseudolines, labelled by `Fin n`. -/
  curve : Fin n → Set RP2
  /-- Every curve is a pseudoline. -/
  isPseudoline : ∀ i, IsPseudoline (curve i)
  /-- The pseudolines are distinct. -/
  distinct : Function.Injective curve
  /-- Every two pseudolines meet in exactly one point and cross there. -/
  crossing : ∀ i j, i ≠ j → ∃ p, curve i ∩ curve j = {p} ∧ CrossesAt (curve i) (curve j) p

namespace PseudolineArrangement

variable {n : ℕ} (A : PseudolineArrangement n)

/-- All the pseudolines pass through one point. -/
def IsPencil : Prop := ∃ p, ∀ i, p ∈ A.curve i

/-- The vertices: the points lying on at least two of the pseudolines. -/
def vertices : Set RP2 := {p | ∃ i j, i ≠ j ∧ p ∈ A.curve i ∧ p ∈ A.curve j}

/-- The multiplicity `r_p`: the number of pseudolines through `p`. -/
noncomputable def mult (p : RP2) : ℕ := {i | p ∈ A.curve i}.ncard

/-- The largest multiplicity `M` of a vertex. There are finitely many vertices
(`vertices_finite`), so this is a maximum as soon as there is a vertex. -/
noncomputable def maxMult : ℕ := sSup (A.mult '' A.vertices)

/-- The number of incidences `I`: the sum of the multiplicities of the vertices.
The sum is finite by `vertices_finite`. -/
noncomputable def incidences : ℕ := ∑ᶠ p ∈ A.vertices, A.mult p

/-- The number of vertices on the pseudoline `l`. -/
noncomputable def vertsOn (l : Fin n) : ℕ := (A.vertices ∩ A.curve l).ncard

end PseudolineArrangement

/-! ## Wiring diagrams -/

/-- The combinatorial data of a wiring diagram with `n` wires. The diagram is read
from left to right. After `s` crossings wire `i` runs at height `pos s i`. The wires
are labelled upwards on the left and downwards on the right. Crossing `s` reverses
the wires that run at the consecutive heights `lo s, …, hi s` and leaves the others
where they are. Two wires that cross are in their original order just before, so
every two wires cross exactly once. Only `pos s` for `s ≤ len` and `lo s`, `hi s`
for `s < len` carry information. -/
structure WiringDiagram (n : ℕ) where
  /-- The number of crossings. -/
  len : ℕ
  /-- The height of each wire after a given number of crossings. -/
  pos : ℕ → Equiv.Perm (Fin n)
  /-- The lowest height taking part in a crossing. -/
  lo : ℕ → Fin n
  /-- The highest height taking part in a crossing. -/
  hi : ℕ → Fin n
  /-- At least two wires take part in each crossing. -/
  lo_lt_hi : ∀ s < len, lo s < hi s
  /-- On the left the heights are the labels. -/
  start : ∀ i, pos 0 i = i
  /-- On the right the order is reversed. -/
  finish : ∀ i, pos len i = Fin.rev i
  /-- A wire taking part in crossing `s` moves to the mirror image of its height. -/
  move : ∀ s < len, ∀ i, lo s ≤ pos s i → pos s i ≤ hi s →
    (pos (s + 1) i : ℕ) + pos s i = lo s + hi s
  /-- The other wires keep their heights. -/
  stay : ∀ s < len, ∀ i, pos s i < lo s ∨ hi s < pos s i → pos (s + 1) i = pos s i
  /-- Wires taking part in a crossing are in increasing order before it. -/
  increasing : ∀ s < len, ∀ i j, lo s ≤ pos s i → pos s i < pos s j → pos s j ≤ hi s → i < j

/-- The heights `0, …, n - 1` are placed symmetrically about `0` inside `(-1, 1)`,
at the points `(2k + 1) / n - 1`. -/
noncomputable def level (n : ℕ) (k : Fin n) : ℝ := (2 * (k : ℝ) + 1) / n - 1

namespace WiringDiagram

variable {n : ℕ} (W : WiringDiagram n)

/-- The number of wires taking part in crossing `s`. -/
def mult (s : ℕ) : ℕ :=
  (Finset.univ.filter fun i => W.lo s ≤ W.pos s i ∧ W.pos s i ≤ W.hi s).card

/-- The number of incidences: the sum over the crossings of the number of wires. -/
def incidences : ℕ := ∑ s ∈ Finset.range W.len, W.mult s

/-- The number of crossings in which wire `i` takes part. -/
def crossingsOn (i : Fin n) : ℕ :=
  ((Finset.range W.len).filter fun s => W.lo s ≤ W.pos s i ∧ W.pos s i ≤ W.hi s).card

/-- The drawing of wire `i` over `-1 ≤ x ≤ 1`. The interval is cut into `len` equal
parts, one for each crossing, and the wire is linear on each part. It is horizontal
there unless it takes part in the crossing, and the wires taking part all pass
through the middle of the reversed block. -/
noncomputable def height (i : Fin n) (x : ℝ) : ℝ :=
  let t : ℝ := (x + 1) * W.len / 2
  level n (W.pos ⌊t⌋₊ i) +
    (t - ⌊t⌋₊) * (level n (W.pos (⌊t⌋₊ + 1) i) - level n (W.pos ⌊t⌋₊ i))

/-- Wire `i` as a curve in the projective plane. The square `[-1, 1]²` with opposite
boundary points identified is a projective plane, and
`(x, y) ↦ [x : y : 1 - max |x| |y|]` is an explicit identification with `RP2`. Wire
`i` starts at `(-1, level i)` and ends at the opposite point `(1, -level i)`, so it
closes up. -/
def wire (i : Fin n) : Set RP2 :=
  {p | ∃ x ∈ Set.Icc (-1 : ℝ) 1,
    Represents ![x, W.height i x, 1 - max |x| |W.height i x|] p}

end WiringDiagram

/-- Theorem 5.1.4 in Felsner and Goodman (2017), *Pseudoline arrangements*, due to
Goodman (1980): every arrangement of pseudolines, not all through one point, is
isomorphic to a wiring diagram. An isomorphism is a homeomorphism of the projective
plane taking each pseudoline to the corresponding wire, and `σ` numbers the
pseudolines in the order of the wires. This is a published theorem that Mathlib does
not have. It is used only as an explicit hypothesis. -/
def WiringTheorem : Prop :=
  ∀ (n : ℕ) (A : PseudolineArrangement n), ¬ A.IsPencil →
    ∃ (W : WiringDiagram n) (σ : Equiv.Perm (Fin n)) (e : RP2 ≃ₜ RP2),
      ∀ i, e '' A.curve i = W.wire (σ i)

/-! ## Main results -/

/-- **Theorem.** There is an absolute constant `δ` in `(0, 1)` such that every
arrangement of `n ≥ 3` pseudolines, not all through one point, with `M ≤ δ n` has
`I > (1/3 + δ) n²`. Some pseudoline then contains more than `(1/3 + δ) n` vertices,
and at least `⌈n/3⌉ + 1`. The hypothesis `h` is the published theorem that every
arrangement of pseudolines, not all through one point, is isomorphic to a wiring
diagram. -/
theorem small_mult (h : WiringTheorem) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (n : ℕ) (A : PseudolineArrangement n),
      3 ≤ n → ¬ A.IsPencil → (A.maxMult : ℝ) ≤ δ * n →
        (1 / 3 + δ) * (n : ℝ) ^ 2 < A.incidences ∧
        ∃ l, (1 / 3 + δ) * (n : ℝ) < A.vertsOn l ∧ ⌈(n : ℚ) / 3⌉₊ + 1 ≤ A.vertsOn l := by
  sorry

/-- The same bound for wiring diagrams, with no hypothesis from the literature. -/
theorem small_mult_wiring :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (n : ℕ) (W : WiringDiagram n),
      3 ≤ n → (∀ s < W.len, (W.mult s : ℝ) ≤ δ * n) →
        (1 / 3 + δ) * (n : ℝ) ^ 2 < W.incidences ∧
        ∃ i, (1 / 3 + δ) * (n : ℝ) < W.crossingsOn i ∧
          ⌈(n : ℚ) / 3⌉₊ + 1 ≤ W.crossingsOn i := by
  sorry

/-! ## Counting identities -/

/-- An arrangement has finitely many vertices. -/
theorem vertices_finite {n : ℕ} (A : PseudolineArrangement n) : A.vertices.Finite := by
  sorry

/-- `I` is also the sum, over the pseudolines, of the number of vertices on each. -/
theorem incidences_eq_sum_vertsOn {n : ℕ} (A : PseudolineArrangement n) :
    A.incidences = ∑ l, A.vertsOn l := by
  sorry

/-- Every pair of pseudolines meets exactly once, so `∑ r_v (r_v - 1) = n (n - 1)`. -/
theorem sum_mult_mul_pred {n : ℕ} (A : PseudolineArrangement n) :
    ∑ᶠ p ∈ A.vertices, A.mult p * (A.mult p - 1) = n * (n - 1) := by
  sorry

end PseudolineNOver3LowerBou
