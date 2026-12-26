/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Counting vertices of an arrangement -/

public section

namespace PseudolineNOver3LowerBou

open Finset

open scoped Classical in
theorem mult_eq_card {n : ℕ} (A : PseudolineArrangement n) (p : RP2) :
    A.mult p = (univ.filter fun i => p ∈ A.curve i).card := by
  unfold PseudolineArrangement.mult
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- An arrangement has finitely many vertices. -/
theorem vertices_finite {n : ℕ} (A : PseudolineArrangement n) : A.vertices.Finite := by
  have h : ∀ i j, (if i = j then ∅ else A.curve i ∩ A.curve j : Set RP2).Finite := by
    intro i j
    split_ifs with hij
    · exact Set.finite_empty
    · obtain ⟨p, hp, -⟩ := A.crossing i j hij
      rw [hp]
      exact Set.finite_singleton p
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j => h i j).subset ?_
  rintro p ⟨i, j, hij, hi, hj⟩
  simp only [Set.mem_iUnion]
  exact ⟨i, j, by rw [ite_eq_right hij]; exact ⟨hi, hj⟩⟩

/-- `I` is also the sum, over the pseudolines, of the number of vertices on each. -/
theorem incidences_eq_sum_vertsOn {n : ℕ} (A : PseudolineArrangement n) :
    A.incidences = ∑ l, A.vertsOn l := by
  classical
  have hv := vertices_finite A
  have h : ∀ l, A.vertsOn l = (hv.toFinset.filter fun p => p ∈ A.curve l).card := by
    intro l
    unfold PseudolineArrangement.vertsOn
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  unfold PseudolineArrangement.incidences
  rw [finsum_mem_eq_finite_toFinset_sum _ hv]
  simp only [h, mult_eq_card, card_filter]
  exact sum_comm

/-- Every pair of pseudolines meets exactly once, so `∑ r_v (r_v - 1) = n (n - 1)`. -/
theorem sum_mult_mul_pred {n : ℕ} (A : PseudolineArrangement n) :
    ∑ᶠ p ∈ A.vertices, A.mult p * (A.mult p - 1) = n * (n - 1) := by
  classical
  have hv := vertices_finite A
  rw [finsum_mem_eq_finite_toFinset_sum _ hv]
  have key : ∀ i j, ∃ p, i ≠ j → A.curve i ∩ A.curve j = {p} := by
    intro i j
    by_cases hij : i = j
    · exact ⟨(Projectivization.mk ℝ (fun _ => 1) (fun h => one_ne_zero (congrFun h 0)) : RP2),
        fun h => absurd hij h⟩
    · obtain ⟨p, hp, -⟩ := A.crossing i j hij
      exact ⟨p, fun _ => hp⟩
  choose f hf using key
  have hmem : ∀ i j, i ≠ j → ∀ p, f i j = p ↔ p ∈ A.curve i ∧ p ∈ A.curve j := by
    intro i j hij p
    rw [← Set.mem_inter_iff, hf i j hij, Set.mem_singleton_iff, eq_comm]
  have hmaps : ((univ : Finset (Fin n)).offDiag : Set (Fin n × Fin n)).MapsTo
      (fun x => f x.1 x.2) hv.toFinset := by
    rintro ⟨i, j⟩ hx
    have hij : i ≠ j := by simpa using hx
    have := (hmem i j hij _).1 rfl
    exact hv.mem_toFinset.2 ⟨i, j, hij, this.1, this.2⟩
  have hc := card_eq_sum_card_fiberwise hmaps
  rw [offDiag_card, card_univ, Fintype.card_fin] at hc
  rw [Nat.mul_sub_one, hc]
  refine sum_congr rfl fun p _ => ?_
  rw [mult_eq_card, Nat.mul_sub_one, ← offDiag_card]
  congr 1
  ext ⟨i, j⟩
  simp only [mem_offDiag, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hi, hj, hij⟩
    exact ⟨hij, (hmem i j hij p).2 ⟨hi, hj⟩⟩
  · rintro ⟨hij, hp⟩
    exact ⟨((hmem i j hij p).1 hp).1, ((hmem i j hij p).1 hp).2, hij⟩

end PseudolineNOver3LowerBou
