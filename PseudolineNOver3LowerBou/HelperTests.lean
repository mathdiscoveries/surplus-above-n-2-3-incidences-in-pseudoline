/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.CellSum
public import PseudolineNOver3LowerBou.Conic
public import PseudolineNOver3LowerBou.Sine
public import PseudolineNOver3LowerBou.Wires
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tests of the public definitions that only the proofs use

Each public definition that only the proofs use has a positive and a negative test. The definitions
of the statement are tested in `Sanity.lean`. -/

public section

namespace PseudolineNOver3LowerBou.HelperTests

open Set WiringDiagram

/-! ## Points, lines and the conic -/

/-- Doubling a nonzero vector gives the same projective point. -/
theorem pt_smul {v : Fin 3 → ℝ} (hv : v ≠ 0) (h : (2 : ℝ) • v ≠ 0) : pt ((2 : ℝ) • v) h = pt v hv :=
  (represents_mk _ h).unique ((represents_mk v hv).of_smul two_ne_zero rfl)

/-- `[1 : 0 : 0]` and `[0 : 1 : 0]` are different points. -/
theorem pt_ne (h : ![(1 : ℝ), 0, 0] ≠ 0) (h' : ![(0 : ℝ), 1, 0] ≠ 0) : pt _ h ≠ pt _ h' := by
  intro e
  obtain ⟨c, -, hc⟩ := (represents_mk _ h).exists_smul (e ▸ represents_mk _ h')
  simpa using congrFun hc 0

theorem dot_holds : dot ![1, 2, 3] ![4, 5, 6] = 32 := by simp [dot]; norm_num

theorem dot_fails : dot ![1, 2, 3] ![4, 5, 6] ≠ 0 := by rw [dot_holds]; norm_num

theorem line_holds {p : RP2} (hp : Represents ![1, -1, 0] p) : p ∈ line ![1, 1, 1] := by
  rw [mem_line hp]; simp [dot]

theorem line_fails {p : RP2} (hp : Represents ![1, 1, 0] p) : ¬ p ∈ line ![1, 1, 1] := by
  rw [mem_line hp]; simp [dot]

theorem normal_holds : normal 2 3 = ![1, 2, 3] := rfl

theorem normal_fails : normal 2 3 ≠ ![1, 3, 2] := fun h => by
  have := congrFun h 1
  norm_num [normal] at this

theorem cross_holds : cross ![1, 0, 0] ![0, 1, 0] = ![0, 0, 1] := by simp [cross]

/-- The cross product is not commutative. -/
theorem cross_fails : cross ![0, 1, 0] ![1, 0, 0] ≠ ![0, 0, 1] := fun h => by
  have := congrFun h 2
  norm_num [cross] at this

theorem solve_holds : solve ![1, 0, 0] ![0, 1, 0] 2 3 1 = ![2, 3, 1] := by simp [solve, cross]

theorem solve_fails : solve ![1, 0, 0] ![0, 1, 0] 2 3 1 ≠ ![3, 2, 1] := fun h => by
  have := congrFun (solve_holds.symm.trans h) 0
  norm_num at this

theorem rep_holds (p : RP2) : Represents (rep p) p := represents_rep p

theorem rep_fails (p : RP2) : rep p ≠ 0 := (represents_rep p).ne_zero

/-- In the chart of the two coordinate lines `[4 : 6 : 2]` has coordinates `(2, 3)`. -/
theorem chart_holds {p : RP2} (hp : Represents ![4, 6, 2] p) :
    chart ![1, 0, 0] ![0, 1, 0] p = (2, 3) := by
  rw [chart_eq _ _ hp]; norm_num [dot, cross]

theorem chart_fails {p : RP2} (hp : Represents ![4, 6, 2] p) :
    chart ![1, 0, 0] ![0, 1, 0] p ≠ (4, 6) := by
  rw [chart_holds hp]; norm_num

theorem chartHomeo_holds (hc : cross ![1, 0, 0] ![0, 1, 0] ≠ 0) {p : RP2}
    (hp : Represents ![0, 0, 1] p) : p ∈ (chartHomeo _ _ hc).source := by
  rw [chartHomeo_source, mem_compl_iff, mem_line hp]; simp [dot, cross]

theorem chartHomeo_fails (hc : cross ![1, 0, 0] ![0, 1, 0] ≠ 0) {p : RP2}
    (hp : Represents ![1, 0, 0] p) : ¬ p ∈ (chartHomeo _ _ hc).source := by
  rw [chartHomeo_source, mem_compl_iff, mem_line hp]; simp [dot, cross]

theorem linesOf_holds {n : ℕ} (s t : Fin n → ℝ) (hs : Function.Injective s) (i : Fin n) :
    (linesOf s t hs).curve i = line ![1, s i, t i] := rfl

theorem linesOf_fails {n : ℕ} (s t : Fin n → ℝ) (hs : Function.Injective s) (i : Fin n) {p : RP2}
    (hp : Represents ![1, 0, 0] p) : ¬ p ∈ (linesOf s t hs).curve i := by
  rw [linesOf_holds, mem_line hp]; simp [dot]

theorem genericLines_holds : (genericLines 4).incidences = 12 := genericLines_incidences 4

theorem genericLines_fails : ¬ (genericLines 4).IsPencil := genericLines_not_pencil (by norm_num)

theorem pencilLines_holds : (pencilLines 4).IsPencil := pencilLines_isPencil 4

theorem pencilLines_fails : (pencilLines 4).incidences ≠ 12 := by
  rw [pencilLines_incidences (by norm_num)]; norm_num

theorem on_holds : On ![3, 4, 5] := by norm_num [On]

theorem on_fails : ¬ On ![0, 0, 1] := by norm_num [On]

theorem inside_holds : Inside ![0, 0, 1] := by norm_num [Inside]

theorem inside_fails : ¬ Inside ![3, 4, 5] := by norm_num [Inside]

theorem outside_holds : Outside ![1, 1, 1] := by norm_num [Outside]

theorem outside_fails : ¬ Outside ![3, 4, 5] := by norm_num [Outside]

theorem cone_holds {p : RP2} (hp : Represents ![3, 4, 5] p) : p ∈ cone On :=
  (mem_cone on_smul hp).2 on_holds

theorem cone_fails {p : RP2} (hp : Represents ![0, 0, 1] p) : ¬ p ∈ cone On :=
  fun h => on_fails ((mem_cone on_smul hp).1 h)

/-! ## Weights on the wires -/

/-- Halfway between `0` and `1` the function through the squares has the value `1/2`. -/
theorem polyline_holds : polyline (fun s => (s : ℝ) ^ 2) (1 / 2) = 1 / 2 := by
  rw [polyline_eq _ (s := 0) (by norm_num) (by norm_num)]; norm_num

theorem polyline_fails : polyline (fun s => (s : ℝ) ^ 2) (1 / 2) ≠ (1 / 2) ^ 2 := by
  rw [polyline_holds]; norm_num

theorem threeWires_holds : threeWires.len = 3 ∧ threeWires.incidences = 6 := ⟨rfl, by decide⟩

theorem threeWires_fails : threeWires.pos 1 ≠ threeWires.pos 2 := by decide

theorem oneCrossing_holds : (oneCrossing 1).mult 0 = 3 := oneCrossing_mult 1

theorem oneCrossing_fails : (oneCrossing 1).len ≠ 3 := by decide

theorem block_holds : threeWires.block 0 = {0, 1} := by decide

theorem block_fails : ¬ 2 ∈ threeWires.block 0 := by decide

theorem slope_holds : slope (1 : Fin 2) = 1 / 2 := by norm_num [slope]

theorem slope_fails : slope (0 : Fin 2) ≠ 1 / 2 := by norm_num [slope]

/-- Two wires run below height `2`, so their weights `1` add up to `2`. -/
theorem below_holds : threeWires.below (fun _ => 1) 2 0 = 2 := by
  have h : (Finset.univ.filter fun x : Fin 3 => (x : ℕ) ≤ 1).card = 2 := by decide
  norm_num [below, Finset.sum_filter, Fin.sum_univ_three, threeWires, h]

theorem below_fails : threeWires.below (fun _ => 1) 1 0 ≠ 2 := by
  norm_num [below, Finset.sum_filter, Fin.sum_univ_three, threeWires]

/-- The square with corners `(c, s)` and `(c + 1, s + 1)` has signed area `1`. -/
theorem quad_holds (c s : ℕ) : quad (fun c _ => (c : ℝ)) (fun _ s => (s : ℝ)) c s = 1 := by
  simp only [quad]; push_cast; ring

/-- Exchanging the coordinates changes the sign. -/
theorem quad_fails (c s : ℕ) : quad (fun _ s => (s : ℝ)) (fun c _ => (c : ℝ)) c s ≠ 1 := by
  have : quad (fun _ s => (s : ℝ)) (fun c _ => (c : ℝ)) c s = -1 := by
    simp only [quad]; push_cast; ring
  rw [this]; norm_num

private theorem offDiag_two : ((oneCrossing 0).block 0).offDiag = {(0, 1), (1, 0)} := by decide

theorem pairing_holds : (oneCrossing 0).pairing (fun _ => 1) slope 0 = 1 / 2 := by
  rw [pairing, offDiag_two, Finset.sum_pair (by decide)]; norm_num [slope]

theorem pairing_fails : (oneCrossing 0).pairing slope (fun _ => 1) 0 ≠ 1 / 2 := by
  rw [pairing, offDiag_two, Finset.sum_pair (by decide)]; norm_num [slope]

theorem hat_holds : hat 2 (5 / 2) = 1 / 2 := by norm_num [hat]

theorem hat_fails : hat 2 (5 / 2) ≠ hat 2 2 := by norm_num [hat]

theorem tent_holds : tent (1, 2) (1 / 2) (5 / 2) = 1 / 4 := by norm_num [tent, hat]

theorem tent_fails : tent (1, 2) (1 / 2) (5 / 2) ≠ tent (2, 1) (1 / 2) (5 / 2) := by
  norm_num [tent, hat]

theorem hatWeight_holds : hatWeight 2 1 0 1 = 1 / 2 := by norm_num [hatWeight, hat, slope]

theorem hatWeight_fails : hatWeight 2 1 0 0 ≠ hatWeight 2 1 1 0 := by
  norm_num [hatWeight, hat, slope]

/-- With the single hat weight `1` a crossing of two wires has two ordered pairs. -/
theorem pairSum_holds : (oneCrossing 0).pairSum 0 (fun _ => 1) 0 0 = 2 := by
  have h : Finset.range (oneCrossing 0).len = {0} := rfl
  rw [pairSum, h, Finset.sum_singleton, offDiag_two, Finset.sum_pair (by decide)]
  norm_num [hatWeight, hat]

theorem pairSum_fails : (oneCrossing 0).pairSum 0 (fun _ => 0) 0 0 ≠ 2 := by
  norm_num [pairSum]

theorem sinCoeff_holds : sinCoeff (fun _ => 1) 0 = 2 / Real.pi := by
  rw [sinCoeff_one_eq]; norm_num

theorem sinCoeff_fails : sinCoeff (fun _ => 0) 0 ≠ 2 / Real.pi := by
  have := Real.pi_pos
  simp only [sinCoeff, mul_zero, zero_mul, intervalIntegral.integral_zero]
  positivity

end PseudolineNOver3LowerBou.HelperTests
