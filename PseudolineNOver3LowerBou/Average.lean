/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging a pair sum over independent choices -/

public section

namespace PseudolineNOver3LowerBou

private theorem sum_offDiag_ite {ι : Type*} [DecidableEq ι] (B : Finset ι) (f : ι → ι → ℝ) :
    ∑ x ∈ B.offDiag, f x.1 x.2 = ∑ i ∈ B, ∑ j ∈ B, if i = j then 0 else f i j := by
  have e : B.offDiag = (B ×ˢ B).filter fun x => x.1 ≠ x.2 := by
    ext x; simp [Finset.mem_offDiag, and_assoc]
  rw [← Finset.sum_product', e, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x.1 = x.2 <;> simp [h]

private theorem sum_insert_ite {ι : Type*} [DecidableEq ι] {B : Finset ι} {a : ι} (ha : a ∉ B)
    (f : ι → ι → ℝ) :
    (∑ i ∈ insert a B, ∑ j ∈ insert a B, if i = j then 0 else f i j)
      = ∑ i ∈ B, (f i a + f a i) + ∑ i ∈ B, ∑ j ∈ B, if i = j then 0 else f i j := by
  have h1 : ∀ i ∈ B, (∑ j ∈ insert a B, if i = j then 0 else f i j)
      = f i a + ∑ j ∈ B, if i = j then 0 else f i j := by
    intro i hi
    rw [Finset.sum_insert ha, ite_eq_right (fun h : i = a => ha (h ▸ hi))]
  have h2 : (∑ j ∈ B, if a = j then 0 else f a j) = ∑ j ∈ B, f a j :=
    Finset.sum_congr rfl fun j hj => ite_eq_right (fun h : a = j => ha (h ▸ hj))
  rw [Finset.sum_insert ha, Finset.sum_congr rfl h1, Finset.sum_insert ha, h2,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [ite_true]
  ring

private theorem average_aux {ι κ : Type*} [DecidableEq ι] [Fintype κ] {μ : ι → κ → ℝ}
    (hμ : ∀ i p, 0 ≤ μ i p) (hμ1 : ∀ i, ∑ p, μ i p = 1) (f : κ → κ → ℝ) (B : Finset ι) :
    ∀ (L : ι → κ → ℝ) (c : ℝ),
      (∀ P : ι → κ, c ≤ ∑ i ∈ B, L i (P i)
        + ∑ i ∈ B, ∑ j ∈ B, if i = j then 0 else f (P i) (P j)) →
      c ≤ ∑ i ∈ B, ∑ p, μ i p * L i p
        + ∑ i ∈ B, ∑ j ∈ B, if i = j then 0 else ∑ p, ∑ q, μ i p * μ j q * f p q := by
  induction B using Finset.induction_on with
  | empty =>
    intro L c h
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · simpa using h (fun i => (hι.false i).elim)
    · have : Nonempty κ := by
        by_contra hκ
        rw [not_nonempty_iff] at hκ
        have := hμ1 i
        simp at this
      simpa using h (fun _ => this.some)
  | insert a B ha ih =>
    intro L c h
    have step : ∀ r, c - L a r ≤ ∑ i ∈ B, ∑ p, μ i p * (L i p + (f p r + f r p))
        + ∑ i ∈ B, ∑ j ∈ B, if i = j then 0 else ∑ p, ∑ q, μ i p * μ j q * f p q := by
      intro r
      refine ih (fun i p => L i p + (f p r + f r p)) (c - L a r) fun P => ?_
      have hP := h (Function.update P a r)
      rw [sum_insert_ite ha, Finset.sum_insert ha] at hP
      have e : ∀ i ∈ B, Function.update P a r i = P i := fun i hi =>
        Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _
      have e1 : ∑ i ∈ B, L i (Function.update P a r i) = ∑ i ∈ B, L i (P i) :=
        Finset.sum_congr rfl fun i hi => by rw [e i hi]
      have e2 : ∑ i ∈ B, (f (Function.update P a r i) (Function.update P a r a)
          + f (Function.update P a r a) (Function.update P a r i))
          = ∑ i ∈ B, (f (P i) r + f r (P i)) :=
        Finset.sum_congr rfl fun i hi => by rw [e i hi, Function.update_self]
      have e3 : (∑ i ∈ B, ∑ j ∈ B, if i = j then 0 else
          f (Function.update P a r i) (Function.update P a r j))
          = ∑ i ∈ B, ∑ j ∈ B, if i = j then 0 else f (P i) (P j) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [e i hi, e j hj]
      rw [e1, e2, e3, Function.update_self] at hP
      rw [Finset.sum_add_distrib]
      linarith
    have hs := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (step r) (hμ a r)
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hμ1, one_mul, one_mul, one_mul] at hs
    rw [sum_insert_ite ha, Finset.sum_insert ha, Finset.sum_add_distrib]
    have c1 : ∑ r, μ a r * ∑ i ∈ B, ∑ p, μ i p * f p r
        = ∑ i ∈ B, ∑ p, ∑ q, μ i p * μ a q * f p q := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have c2 : ∑ r, μ a r * ∑ i ∈ B, ∑ p, μ i p * f r p
        = ∑ i ∈ B, ∑ p, ∑ q, μ a p * μ i q * f p q := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [c1, c2] at hs
    linarith

/-- If every deterministic choice `P` gives a pair sum of at least `c`, then so does the average
over independent choices with probability weights `μ i`. -/
theorem le_average {ι κ : Type*} [DecidableEq ι] [Fintype κ] {μ : ι → κ → ℝ}
    (hμ : ∀ i p, 0 ≤ μ i p) (hμ1 : ∀ i, ∑ p, μ i p = 1) (f : κ → κ → ℝ) (B : Finset ι) {c : ℝ}
    (h : ∀ P : ι → κ, c ≤ ∑ x ∈ B.offDiag, f (P x.1) (P x.2)) :
    c ≤ ∑ x ∈ B.offDiag, ∑ p, ∑ q, μ x.1 p * μ x.2 q * f p q := by
  have := average_aux hμ hμ1 f B (fun _ _ => 0) c fun P => by
    have := h P
    rw [sum_offDiag_ite B fun i j => f (P i) (P j)] at this
    simpa using this
  rw [sum_offDiag_ite B fun i j => ∑ p, ∑ q, μ i p * μ j q * f p q]
  simpa using this

end PseudolineNOver3LowerBou
