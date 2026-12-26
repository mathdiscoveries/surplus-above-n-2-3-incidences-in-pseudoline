/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! # Piecewise linear hat functions on the integer grid -/

public section

namespace PseudolineNOver3LowerBou

/-- The hat function centred at the natural number `p`, with support `(p - 1, p + 1)`. -/
@[expose] noncomputable def hat (p : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (x - p + 1)) - max 0 (min 1 (x - p))

private theorem clamp_mono {x y : ℝ} (h : x ≤ y) :
    max 0 (min 1 x) ≤ max 0 (min 1 y) :=
  max_le_max le_rfl (min_le_min le_rfl h)

theorem hat_nonneg (p : ℕ) (x : ℝ) : 0 ≤ hat p x :=
  sub_nonneg.2 (clamp_mono (by linarith))

theorem hat_le_one (p : ℕ) (x : ℝ) : hat p x ≤ 1 := by
  have h1 : max 0 (min 1 (x - p + 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h2 : 0 ≤ max 0 (min 1 (x - p)) := le_max_left _ _
  rw [hat]; linarith

theorem abs_sub_lt_one_of_hat_ne_zero {p : ℕ} {x : ℝ} (h : hat p x ≠ 0) : |x - p| < 1 := by
  by_contra hc
  apply h
  rw [hat]
  rcases le_abs.1 (not_lt.1 hc) with h1 | h1
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)]; simp
  · rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]; simp

theorem sum_hat {k : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ k) :
    ∑ p ∈ Finset.range (k + 1), hat p x = 1 := by
  have h : ∀ m : ℕ, ∑ p ∈ Finset.range m, hat p x
      = max 0 (min 1 (x + 1)) - max 0 (min 1 (x - m + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hat]
      push_cast
      rw [show x - ((m : ℝ) + 1) + 1 = x - m by ring]
      ring
  rw [h, min_eq_left (by linarith), max_eq_right zero_le_one, max_eq_left]
  · simp
  · push_cast
    exact (min_le_right _ _).trans (by linarith)

private theorem abs_clamp_sub (x y : ℝ) :
    |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

theorem abs_hat_sub_le (p : ℕ) (x y : ℝ) : |hat p x - hat p y| ≤ 2 * |x - y| := by
  have h1 := abs_clamp_sub (x - p + 1) (y - p + 1)
  have h2 := abs_clamp_sub (x - p) (y - p)
  rw [show x - p + 1 - (y - p + 1) = x - y by ring] at h1
  rw [show x - p - (y - p) = x - y by ring] at h2
  rw [hat, hat]
  calc _ = |(max 0 (min 1 (x - p + 1)) - max 0 (min 1 (y - p + 1)))
        - (max 0 (min 1 (x - p)) - max 0 (min 1 (y - p)))| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith

private theorem sum_clamp (K : ℕ) (x : ℝ) :
    ∑ p ∈ Finset.range K, max 0 (min 1 (x - p)) = max 0 (min (K : ℝ) x) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    push_cast
    rcases le_total x 0 with h | h
    · rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_left h, max_eq_left (by linarith)]; simp
    · rcases le_total x K with h' | h'
      · rw [min_eq_right h', min_eq_right (a := (1 : ℝ)) (by linarith),
          min_eq_right (by linarith), max_eq_left (b := x - K) (by linarith)]; simp
      · rw [min_eq_left h', max_eq_right hK]
        rcases le_total x (K + 1) with h2 | h2
        · rw [min_eq_right (by linarith), min_eq_right h2, max_eq_right (by linarith),
            max_eq_right h]; ring
        · rw [min_eq_left (by linarith), min_eq_left h2, max_eq_right (by linarith),
            max_eq_right (by linarith)]

private theorem sum_abs_clamp (K : ℕ) (x y : ℝ) :
    ∑ p ∈ Finset.range K, |max 0 (min 1 (x - p)) - max 0 (min 1 (y - p))| ≤ |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm x y]
    refine le_trans (le_of_eq ?_) (this y x (le_of_not_ge h))
    exact Finset.sum_congr rfl fun p _ => abs_sub_comm _ _
  have e : ∀ p ∈ Finset.range K, |max 0 (min 1 (x - p)) - max 0 (min 1 (y - p))|
      = max 0 (min 1 (x - p)) - max 0 (min 1 (y - p)) := fun p _ =>
    abs_of_nonneg (sub_nonneg.2 (clamp_mono (by linarith)))
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, sum_clamp, sum_clamp]
  refine (le_abs_self _).trans ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

theorem sum_abs_hat_sub_le (K : ℕ) (x y : ℝ) :
    ∑ p ∈ Finset.range K, |hat p x - hat p y| ≤ 2 * |x - y| := by
  have h1 := sum_abs_clamp K (x + 1) (y + 1)
  have h2 := sum_abs_clamp K x y
  rw [show x + 1 - (y + 1) = x - y by ring] at h1
  calc _ ≤ ∑ p ∈ Finset.range K, (|max 0 (min 1 (x + 1 - p)) - max 0 (min 1 (y + 1 - p))|
        + |max 0 (min 1 (x - p)) - max 0 (min 1 (y - p))|) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [hat, hat, show x - p + 1 = x + 1 - p by ring, show y - p + 1 = y + 1 - p by ring]
        calc _ = |(max 0 (min 1 (x + 1 - p)) - max 0 (min 1 (y + 1 - p)))
              - (max 0 (min 1 (x - p)) - max 0 (min 1 (y - p)))| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
    _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith

/-- The product hat function on the plane centred at the grid point `(a, b)`. -/
@[expose] noncomputable def tent (Q : ℕ × ℕ) (x y : ℝ) : ℝ := hat Q.1 x * hat Q.2 y

theorem tent_nonneg (Q : ℕ × ℕ) (x y : ℝ) : 0 ≤ tent Q x y :=
  mul_nonneg (hat_nonneg _ _) (hat_nonneg _ _)

theorem tent_le_one (Q : ℕ × ℕ) (x y : ℝ) : tent Q x y ≤ 1 :=
by
  have h1 := mul_le_mul_of_nonneg_left (hat_le_one Q.2 y) (hat_nonneg Q.1 x)
  rw [mul_one] at h1
  exact h1.trans (hat_le_one _ _)

theorem abs_sub_lt_one_of_tent_ne_zero {Q : ℕ × ℕ} {x y : ℝ} (h : tent Q x y ≠ 0) :
    |x - Q.1| < 1 ∧ |y - Q.2| < 1 :=
  ⟨abs_sub_lt_one_of_hat_ne_zero (left_ne_zero_of_mul h),
    abs_sub_lt_one_of_hat_ne_zero (right_ne_zero_of_mul h)⟩

theorem sum_tent {N : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ N) (hy : 0 ≤ y) (hy' : y ≤ N) :
    ∑ Q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), tent Q x y = 1 := by
  rw [Finset.sum_product]
  simp only [tent, ← Finset.mul_sum]
  rw [sum_hat hy hy']
  simpa using sum_hat hx hx'

theorem sum_abs_tent_sub_le {N : ℕ} {x y x' y' : ℝ} (hx : 0 ≤ x') (hx' : x' ≤ N)
    (hy : 0 ≤ y) (hy' : y ≤ N) :
    ∑ Q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), |tent Q x y - tent Q x' y'|
      ≤ 2 * |x - x'| + 2 * |y - y'| := by
  have h : ∀ Q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
      |tent Q x y - tent Q x' y'|
        ≤ |hat Q.1 x - hat Q.1 x'| * hat Q.2 y + hat Q.1 x' * |hat Q.2 y - hat Q.2 y'| := by
    intro Q _
    rw [tent, tent]
    calc _ = |(hat Q.1 x - hat Q.1 x') * hat Q.2 y
          + hat Q.1 x' * (hat Q.2 y - hat Q.2 y')| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ = _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hat_nonneg Q.2 y), abs_of_nonneg (hat_nonneg Q.1 x')]
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
  simp only [← Finset.mul_sum]
  rw [sum_hat hy hy', ← Finset.sum_mul, ← Finset.sum_mul, sum_hat hx hx']
  have h1 := sum_abs_hat_sub_le (N + 1) x x'
  have h2 := sum_abs_hat_sub_le (N + 1) y y'
  simp only [mul_one, one_mul]
  linarith

end PseudolineNOver3LowerBou
