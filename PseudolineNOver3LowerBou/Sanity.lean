/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Counting
public import PseudolineNOver3LowerBou.Conic
public import PseudolineNOver3LowerBou.Surplus
public import PseudolineNOver3LowerBou.Transfer
public import PseudolineNOver3LowerBou.Wires
public import PseudolineNOver3LowerBou.Main
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tests of the definitions

The tests include positive and negative examples and witnesses for the arrangement
and diagram conditions. For `WiringTheorem` they give an equivalent statement and a
condition that would refute it. The curves in the tests are written out in
homogeneous coordinates `[x : y : z]`. See `HelperTests.lean` for tests of auxiliary definitions. -/

public section

namespace PseudolineNOver3LowerBou.Sanity

open Set WiringDiagram

/-! ## Homogeneous coordinates and the projective plane -/

/-- Scaling a coordinate vector does not change its point. -/
theorem represents_smul {v : Fin 3 → ℝ} {p : RP2} (h : Represents v p) {c : ℝ} (hc : c ≠ 0) :
    Represents (c • v) p := h.of_smul hc rfl

/-- Two coordinate vectors of one point are proportional. -/
theorem represents_proportional {v w : Fin 3 → ℝ} {p : RP2} (hv : Represents v p)
    (hw : Represents w p) : ∃ c : ℝ, c ≠ 0 ∧ v = c • w := hv.exists_smul hw

/-- Every nonzero vector gives a point. -/
theorem represents_exists {v : Fin 3 → ℝ} (hv : v ≠ 0) : ∃ p : RP2, Represents v p :=
  ⟨pt v hv, represents_mk v hv⟩

/-- Every point has coordinates. -/
theorem represents_surjective (p : RP2) : ∃ v : Fin 3 → ℝ, Represents v p := exists_represents p

/-- The zero vector gives no point. -/
theorem not_represents_zero (p : RP2) : ¬ Represents 0 p := fun h => h.ne_zero rfl

/-- `[1 : 0 : 0]` and `[0 : 1 : 0]` are different points. -/
theorem points_ne {p q : RP2} (hp : Represents ![1, 0, 0] p) (hq : Represents ![0, 1, 0] q) :
    p ≠ q := by
  rintro rfl
  obtain ⟨c, -, h⟩ := hp.exists_smul hq
  have := congrFun h 0
  simp at this

/-- The projective plane has two different points. -/
theorem rp2_nontrivial : ∃ p q : RP2, p ≠ q := by
  have h1 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have h2 : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  exact ⟨pt _ h1, pt _ h2, points_ne (represents_mk _ h1) (represents_mk _ h2)⟩

/-- `RP2` is not a one-point space. -/
theorem not_subsingleton_rp2 : ¬ Subsingleton RP2 := fun h => by
  obtain ⟨p, q, hpq⟩ := rp2_nontrivial
  exact hpq (h.elim p q)

/-- A set of points is open exactly when the nonzero vectors over it form an open set. -/
theorem isOpen_iff_vectors (U : Set RP2) :
    @IsOpen RP2 RP2.instTopologicalSpace U ↔
      IsOpen {v : {v : Fin 3 → ℝ // v ≠ 0} | ∃ p ∈ U, Represents v p} := by
  rw [← isQuotientMap_mk.isOpen_preimage]
  refine iff_of_eq (congrArg IsOpen (Set.ext fun v => ?_))
  exact ⟨fun h => ⟨_, h, represents_mk _ v.2⟩,
    fun ⟨p, hp, h⟩ => (congrArg (· ∈ U) ((represents_mk _ v.2).unique h)).mpr hp⟩

/-- The topology is not the indiscrete one: the complement of the line `x = 0` is open. -/
theorem topology_ne_top : RP2.instTopologicalSpace ≠ ⊤ := by
  intro h
  have ho : @IsOpen RP2 RP2.instTopologicalSpace (line (normal 0 0))ᶜ := isOpen_compl_line _
  rw [h, TopologicalSpace.isOpen_top_iff] at ho
  have h1 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have h2 : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have m1 : pt _ h1 ∉ line (normal 0 0) := by
    rw [mem_line (represents_mk _ h1), dot_normal]; simp
  have m2 : pt _ h2 ∈ line (normal 0 0) := by
    rw [mem_line (represents_mk _ h2), dot_normal]; simp
  rcases ho with h | h
  · exact notMem_empty (pt _ h1) (h ▸ m1)
  · exact (h ▸ mem_univ (pt _ h2) : pt _ h2 ∈ (line (normal 0 0))ᶜ) m2

/-! ## Simple closed curves, pseudolines and crossings -/

private theorem line_eq (s t : ℝ) :
    {p | ∃ v, Represents v p ∧ v 0 + s * v 1 + t * v 2 = 0} = line (normal s t) := by
  ext p
  simp only [line, dot_normal]

private theorem conic_eq :
    {p | ∃ v, Represents v p ∧ v 0 ^ 2 + v 1 ^ 2 = v 2 ^ 2} = cone On := rfl

/-- The line `x + s y + t z = 0` is a simple closed curve. -/
theorem line_isSimpleClosedCurve (s t : ℝ) :
    IsSimpleClosedCurve {p | ∃ v, Represents v p ∧ v 0 + s * v 1 + t * v 2 = 0} :=
  line_eq s t ▸ isSimpleClosedCurve_line s t

/-- The conic `x² + y² = z²` is a simple closed curve. -/
theorem conic_isSimpleClosedCurve :
    IsSimpleClosedCurve {p | ∃ v, Represents v p ∧ v 0 ^ 2 + v 1 ^ 2 = v 2 ^ 2} :=
  conic_eq ▸ isSimpleClosedCurve_conic

/-- A single point is not a simple closed curve. -/
theorem not_isSimpleClosedCurve_singleton (p : RP2) : ¬ IsSimpleClosedCurve {p} := by
  rintro ⟨γ, -, -, hinj, h⟩
  have h0 : γ 0 = p := (h ▸ mem_image_of_mem γ (by simp) : γ 0 ∈ ({p} : Set RP2))
  have h1 : γ (1 / 2) = p :=
    (h ▸ mem_image_of_mem γ (by constructor <;> norm_num) : γ (1 / 2) ∈ ({p} : Set RP2))
  have := hinj (by simp) (by constructor <;> norm_num) (h0.trans h1.symm)
  norm_num at this

/-- The empty set is not a simple closed curve. -/
theorem not_isSimpleClosedCurve_empty : ¬ IsSimpleClosedCurve ∅ := by
  rintro ⟨γ, -, -, -, h⟩
  exact notMem_empty (γ 0) (h ▸ mem_image_of_mem γ (by simp))

/-- The line `x + s y + t z = 0` is a pseudoline. -/
theorem line_isPseudoline (s t : ℝ) :
    IsPseudoline {p | ∃ v, Represents v p ∧ v 0 + s * v 1 + t * v 2 = 0} :=
  line_eq s t ▸ isPseudoline_line s t

/-- The conic `x² + y² = z²` is not a pseudoline: it separates the projective plane. -/
theorem conic_not_isPseudoline :
    ¬ IsPseudoline {p | ∃ v, Represents v p ∧ v 0 ^ 2 + v 1 ^ 2 = v 2 ^ 2} :=
  conic_eq ▸ not_isPseudoline_conic

/-- Two lines with different slopes cross where they meet. -/
theorem lines_crossesAt {s t s' t' : ℝ} (h : s ≠ s') {p : RP2}
    (hp : p ∈ {p | ∃ v, Represents v p ∧ v 0 + s * v 1 + t * v 2 = 0})
    (hp' : p ∈ {p | ∃ v, Represents v p ∧ v 0 + s' * v 1 + t' * v 2 = 0}) :
    CrossesAt {p | ∃ v, Represents v p ∧ v 0 + s * v 1 + t * v 2 = 0}
      {p | ∃ v, Represents v p ∧ v 0 + s' * v 1 + t' * v 2 = 0} p := by
  rw [line_eq] at hp hp' ⊢
  rw [line_eq]
  have h1 : p ∈ line (normal s t) ∩ line (normal s' t') := ⟨hp, hp'⟩
  rw [lines_inter (cross_normal h), mem_singleton_iff] at h1
  rw [h1]
  exact lines_cross _

/-- The conic `x² + y² = z²` and its tangent `x = z` meet at `[1 : 0 : 1]` but do not
cross there. -/
theorem conic_not_crossesAt_tangent {p : RP2} (hp : Represents ![1, 0, 1] p) :
    ¬ CrossesAt {p | ∃ v, Represents v p ∧ v 0 ^ 2 + v 1 ^ 2 = v 2 ^ 2}
      {p | ∃ v, Represents v p ∧ v 0 + 0 * v 1 + (-1) * v 2 = 0} p := by
  rw [line_eq]
  exact not_crossesAt_tangent hp

/-! ## Arrangements -/

/-- For every `n` the lines `x + i y + i² z = 0`, `i < n`, form an arrangement. -/
theorem generic_arrangement_exists (n : ℕ) : ∃ A : PseudolineArrangement n,
    ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + i ^ 2 * v 2 = 0} :=
  ⟨genericLines n, fun _ => (line_eq _ _).symm⟩

/-- For every `n` the lines `x + i y = 0`, `i < n`, form an arrangement. -/
theorem pencil_arrangement_exists (n : ℕ) : ∃ A : PseudolineArrangement n,
    ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + 0 * v 2 = 0} :=
  ⟨pencilLines n, fun _ => (line_eq _ _).symm⟩

/-- No arrangement contains the conic `x² + y² = z²`. -/
theorem not_arrangement_with_conic (n : ℕ) : ¬ ∃ (A : PseudolineArrangement n) (i : Fin n),
    A.curve i = {p | ∃ v, Represents v p ∧ v 0 ^ 2 + v 1 ^ 2 = v 2 ^ 2} := by
  rintro ⟨A, i, h⟩
  exact conic_not_isPseudoline (h ▸ A.isPseudoline i)

/-- No arrangement contains the same curve twice. -/
theorem not_arrangement_with_repetition (n : ℕ) : ¬ ∃ (A : PseudolineArrangement n)
    (i j : Fin n), i ≠ j ∧ A.curve i = A.curve j := by
  rintro ⟨A, i, j, hij, h⟩
  exact hij (A.distinct h)

private theorem eq_generic {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + i ^ 2 * v 2 = 0}) :
    A = genericLines n :=
  arrangement_ext fun i => (hA i).trans (line_eq _ _)

/-- Three or more lines `x + i y + i² z = 0` do not all pass through one point. -/
theorem generic_not_isPencil {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + i ^ 2 * v 2 = 0})
    (hn : 3 ≤ n) : ¬ A.IsPencil :=
  eq_generic hA ▸ genericLines_not_pencil hn

/-- Exactly two of the lines `x + i y + i² z = 0` pass through each vertex. -/
theorem generic_mult {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + i ^ 2 * v 2 = 0})
    {p : RP2} (hp : p ∈ A.vertices) : A.mult p = 2 := by
  obtain rfl := eq_generic hA
  exact genericLines_mult hp

/-- The lines `x = 0` and `x + y + z = 0` meet in the vertex `[0 : 1 : -1]`. -/
theorem generic_vertex {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + i ^ 2 * v 2 = 0})
    (hn : 2 ≤ n) {p : RP2} (hp : Represents ![0, 1, -1] p) :
    p ∈ A.vertices := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, ?_, ?_⟩ <;> rw [hA]
  · exact ⟨_, hp, by simp⟩
  · exact ⟨_, hp, by simp⟩

/-- The point `[1 : 0 : 0]` lies on none of the lines `x + i y + i² z = 0`. -/
theorem generic_not_vertex {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + i ^ 2 * v 2 = 0})
    {p : RP2} (hp : Represents ![1, 0, 0] p) : ¬ p ∈ A.vertices := by
  obtain rfl := eq_generic hA
  rintro ⟨i, -, -, h, -⟩
  have h' : p ∈ line (normal (i : ℝ) ((i : ℝ) ^ 2)) := h
  rw [mem_line hp, dot_normal] at h'
  simp at h'

/-- The largest multiplicity in this arrangement is `2`. -/
theorem generic_maxMult {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + i ^ 2 * v 2 = 0})
    (hn : 2 ≤ n) : A.maxMult = 2 := by
  have h1 : (![0, 1, -1] : Fin 3 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have hv := generic_vertex hA hn (represents_mk _ h1)
  have h2 := generic_mult hA hv
  have hle : A.maxMult ≤ 2 := eq_generic hA ▸ genericLines_maxMult_le n
  refine le_antisymm hle (h2 ▸ le_csSup ?_ (mem_image_of_mem _ hv))
  exact ((vertices_finite A).image _).bddAbove

/-- The largest multiplicity in this arrangement is not the number of lines. -/
theorem generic_maxMult_ne {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + i ^ 2 * v 2 = 0})
    (hn : 3 ≤ n) : A.maxMult ≠ n := by
  rw [generic_maxMult hA (by omega)]; omega

/-- This arrangement has `n (n - 1)` incidences. -/
theorem generic_incidences {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + i ^ 2 * v 2 = 0}) :
    A.incidences = n * (n - 1) :=
  eq_generic hA ▸ genericLines_incidences n

/-- Each line of this arrangement contains `n - 1` vertices. -/
theorem generic_vertsOn {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + i ^ 2 * v 2 = 0})
    (l : Fin n) : A.vertsOn l = n - 1 :=
  eq_generic hA ▸ genericLines_vertsOn l

/-- A line of this arrangement does not contain `n` vertices. -/
theorem generic_vertsOn_ne {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + i ^ 2 * v 2 = 0})
    (l : Fin n) : A.vertsOn l ≠ n := by
  rw [generic_vertsOn hA]
  have := l.pos
  omega

private theorem eq_pencil {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + 0 * v 2 = 0}) :
    A = pencilLines n :=
  arrangement_ext fun i => (hA i).trans (line_eq _ _)

/-- The lines `x + i y = 0` all pass through one point. -/
theorem pencil_isPencil {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + 0 * v 2 = 0}) :
    A.IsPencil := eq_pencil hA ▸ pencilLines_isPencil n

/-- The only vertex of the pencil is `[0 : 0 : 1]`. -/
theorem pencil_vertices {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + 0 * v 2 = 0})
    (hn : 2 ≤ n) {p : RP2} (hp : Represents ![0, 0, 1] p) :
    A.vertices = {p} := eq_pencil hA ▸ pencilLines_vertices hn hp

/-- All `n` lines pass through `[0 : 0 : 1]`. -/
theorem pencil_mult {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + 0 * v 2 = 0})
    {p : RP2} (hp : Represents ![0, 0, 1] p) : A.mult p = n :=
  eq_pencil hA ▸ pencilLines_mult hp

/-- The multiplicity of a vertex need not be `2`. -/
theorem pencil_mult_ne {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + 0 * v 2 = 0})
    (hn : 3 ≤ n) {p : RP2} (hp : Represents ![0, 0, 1] p) : A.mult p ≠ 2 := by
  rw [pencil_mult hA hp]; omega

/-- The largest multiplicity of the pencil is `n`. -/
theorem pencil_maxMult {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + 0 * v 2 = 0})
    (hn : 2 ≤ n) : A.maxMult = n := eq_pencil hA ▸ pencilLines_maxMult hn

/-- The pencil has `n` incidences. -/
theorem pencil_incidences {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + 0 * v 2 = 0})
    (hn : 2 ≤ n) : A.incidences = n := eq_pencil hA ▸ pencilLines_incidences hn

/-- The number of incidences of the pencil is not `n (n - 1)`. -/
theorem pencil_incidences_ne {n : ℕ} {A : PseudolineArrangement n}
    (hA : ∀ i, A.curve i = {p | ∃ v, Represents v p ∧ v 0 + i * v 1 + 0 * v 2 = 0})
    (hn : 3 ≤ n) : A.incidences ≠ n * (n - 1) := by
  rw [pencil_incidences hA (by omega)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have : 3 + m - 1 = m + 2 := by omega
  rw [this]
  nlinarith

/-- Two pseudolines always form a pencil. -/
theorem two_isPencil (A : PseudolineArrangement 2) : A.IsPencil := by
  obtain ⟨p, hp, -⟩ := A.crossing 0 1 (by decide)
  have h : p ∈ A.curve 0 ∩ A.curve 1 := hp ▸ mem_singleton p
  refine ⟨p, fun i => ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2

/-! ## Wiring diagrams -/

/-- For `n = 5` the bottom, middle and top levels are `-4/5`, `0` and `4/5`. -/
theorem level_five : level 5 0 = -4 / 5 ∧ level 5 2 = 0 ∧ level 5 4 = 4 / 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [level]

/-- The levels are different from each other. -/
theorem level_ne {n : ℕ} {j k : Fin n} (h : j ≠ k) : level n j ≠ level n k :=
  fun e => h (level_injective n e)

/-- There is a wiring diagram with three wires and three crossings of two wires. It
has `6` incidences, and every wire takes part in two crossings. -/
theorem three_wires_exist : ∃ W : WiringDiagram 3, W.len = 3 ∧ (∀ s < 3, W.mult s = 2) ∧
    W.incidences = 6 ∧ ∀ i, W.crossingsOn i = 2 :=
  ⟨threeWires, rfl, by decide, by decide, by decide⟩

/-- There is a wiring diagram with one crossing of all the wires. -/
theorem one_crossing_exists {n : ℕ} (hn : 2 ≤ n) :
    ∃ W : WiringDiagram n, W.len = 1 ∧ W.mult 0 = n ∧ W.incidences = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨oneCrossing m, rfl, oneCrossing_mult m, ?_⟩
  have h : (oneCrossing m).incidences = (oneCrossing m).mult 0 := Finset.sum_range_one _
  rw [h, oneCrossing_mult]

/-- Two or more wires cannot run without a crossing. -/
theorem not_wiring_without_crossing {n : ℕ} (hn : 2 ≤ n) : ¬ ∃ W : WiringDiagram n, W.len = 0 := by
  rintro ⟨W, h⟩
  exact W.len_ne_zero hn h

/-- A crossing never has just one wire. -/
theorem wiring_mult_ne_one {n : ℕ} (W : WiringDiagram n) {s : ℕ} (hs : s < W.len) :
    W.mult s ≠ 1 := by
  have := W.two_le_mult hs
  omega

/-- With two or more wires there are incidences. -/
theorem wiring_incidences_ne_zero {n : ℕ} (hn : 2 ≤ n) (W : WiringDiagram n) :
    W.incidences ≠ 0 := W.incidences_ne_zero hn

/-- A wire that is not the middle one takes part in some crossing. -/
theorem wiring_crossingsOn_ne_zero {n : ℕ} (W : WiringDiagram n) {i : Fin n}
    (hi : i ≠ Fin.rev i) : W.crossingsOn i ≠ 0 := W.crossingsOn_ne_zero hi

/-- Wire `i` starts at its level on the left and ends at the opposite level on the
right. -/
theorem height_ends {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    W.height i (-1) = level n i ∧ W.height i 1 = -level n i :=
  ⟨W.height_neg_one i, W.height_one i⟩

/-- Different wires start at different heights. -/
theorem height_ne {n : ℕ} (W : WiringDiagram n) {i j : Fin n} (h : i ≠ j) :
    W.height i (-1) ≠ W.height j (-1) := by
  rw [W.height_neg_one, W.height_neg_one]
  exact level_ne h

/-- A wire stays strictly between the bottom and the top of the square. -/
theorem abs_height_lt_one {n : ℕ} (W : WiringDiagram n) (i : Fin n) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) : |W.height i x| < 1 := W.abs_height_lt i hx.1

/-- Every wire is drawn as a simple closed curve. -/
theorem wire_isSimpleClosedCurve {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    IsSimpleClosedCurve (W.wire i) := W.isSimpleClosedCurve_wire i

/-- If all the wires cross at once, they all pass through the centre of the square. -/
theorem centre_mem_wire {n : ℕ} (W : WiringDiagram n) (h : W.len = 1) (i : Fin n) {p : RP2}
    (hp : Represents ![0, 0, 1] p) : p ∈ W.wire i := W.centre_mem_wire h i hp

/-- No wire passes through the point `[0 : 1 : 0]`, the middle of the top side. -/
theorem top_not_mem_wire {n : ℕ} (W : WiringDiagram n) (i : Fin n) {p : RP2}
    (hp : Represents ![0, 1, 0] p) : ¬ p ∈ W.wire i := W.top_not_mem_wire i hp

/-! ## A line at infinity for a pencil -/

/-- Lemma 2.1 also applies when the three lines are concurrent. -/
theorem pencil_has_lineAtInfinity :
    ∃ (A : PseudolineArrangement 3) (L : Set RP2), A.IsPencil ∧ IsLineAtInfinity A L := by
  obtain ⟨L, hL⟩ := lineAtInfinityTheorem 3 (pencilLines 3) (by decide)
  exact ⟨pencilLines 3, L, pencilLines_isPencil 3, hL⟩

/-- An original line fails the vertex avoidance test. -/
theorem pencil_member_not_lineAtInfinity (A : PseudolineArrangement 3) (hA : A.IsPencil)
    (i : Fin 3) : ¬ IsLineAtInfinity A (A.curve i) := by
  obtain ⟨p, hp⟩ := hA
  exact fun h => h.2.1 p (hp i) ⟨0, 1, by decide, hp 0, hp 1⟩

/-! ## The wiring theorem -/

/-- The wiring theorem without labels: a homeomorphism takes the set of pseudolines
to the set of wires. -/
theorem wiringTheorem_iff : WiringTheorem ↔
    ∀ (n : ℕ) (A : PseudolineArrangement n), ¬ A.IsPencil →
      ∃ (W : WiringDiagram n) (e : RP2 ≃ₜ RP2),
        range (fun i => e '' A.curve i) = range W.wire := by
  refine forall_congr' fun n => forall_congr' fun A => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨W, σ, e, h⟩
    refine ⟨W, e, ?_⟩
    rw [funext h]
    exact σ.surjective.range_comp W.wire
  · rintro ⟨W, e, h⟩
    have hf : ∀ i, ∃ j, W.wire j = e '' A.curve i := fun i => by
      have : e '' A.curve i ∈ range W.wire := h ▸ mem_range_self i
      exact this
    choose f hf using hf
    have hinj : Function.Injective f := fun i j hij =>
      A.distinct (e.injective.image_injective ((hf i).symm.trans (hij ▸ hf j)))
    exact ⟨W, Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), e, fun i => (hf i).symm⟩

/-- An arrangement, not a pencil, that no homeomorphism takes to a wiring diagram
would refute the wiring theorem. -/
theorem not_wiringTheorem_of_counterexample {n : ℕ} (A : PseudolineArrangement n)
    (hA : ¬ A.IsPencil)
    (h : ∀ (W : WiringDiagram n) (σ : Equiv.Perm (Fin n)) (e : RP2 ≃ₜ RP2),
      ∃ i, e '' A.curve i ≠ W.wire (σ i)) : ¬ WiringTheorem := by
  intro hw
  obtain ⟨W, σ, e, he⟩ := hw n A hA
  obtain ⟨i, hi⟩ := h W σ e
  exact hi (he i)

/-! ## Witnesses for the arrangement and diagram conditions -/

private theorem exists_large (δ : ℝ) (hδ : 0 < δ) : ∃ n : ℕ, 3 ≤ n ∧ (2 : ℝ) ≤ δ * n := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 / δ)
  refine ⟨m + 3, by omega, ?_⟩
  rw [div_le_iff₀ hδ] at hm
  push_cast
  nlinarith

/-- For every `δ > 0` some arrangement satisfies the size, nonpencil and multiplicity
conditions of `small_mult`. -/
theorem small_mult_hypotheses (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (A : PseudolineArrangement n), 3 ≤ n ∧ ¬ A.IsPencil ∧ (A.maxMult : ℝ) ≤ δ * n := by
  obtain ⟨n, h3, hn⟩ := exists_large δ hδ
  refine ⟨n, genericLines n, h3, genericLines_not_pencil h3, le_trans ?_ hn⟩
  exact_mod_cast genericLines_maxMult_le n

/-- For every `δ > 0` some wiring diagram satisfies all the hypotheses of
`small_mult_wiring`. -/
theorem small_mult_wiring_hypotheses (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (W : WiringDiagram n), 3 ≤ n ∧ ∀ s < W.len, (W.mult s : ℝ) ≤ δ * n := by
  obtain ⟨n, h3, hn⟩ := exists_large δ hδ
  obtain ⟨W, hW⟩ := exists_simple_wiring (n := n) (by omega)
  refine ⟨n, W, h3, fun s hs => ?_⟩
  rw [hW s hs]
  exact_mod_cast hn

/-- An arrangement exists, as `vertices_finite` assumes. -/
theorem vertices_finite_nonvacuous :
    ∃ (n : ℕ) (_A : PseudolineNOver3LowerBou.PseudolineArrangement n), True :=
  ⟨3, genericLines 3, trivial⟩

/-- An arrangement exists, as `incidences_eq_sum_vertsOn` assumes. -/
theorem incidences_eq_sum_vertsOn_nonvacuous :
    ∃ (n : ℕ) (_A : PseudolineNOver3LowerBou.PseudolineArrangement n), True :=
  ⟨3, genericLines 3, trivial⟩

/-- An arrangement exists, as `sum_mult_mul_pred` assumes. -/
theorem sum_mult_mul_pred_nonvacuous :
    ∃ (n : ℕ) (_A : PseudolineNOver3LowerBou.PseudolineArrangement n), True :=
  ⟨3, genericLines 3, trivial⟩

end PseudolineNOver3LowerBou.Sanity
