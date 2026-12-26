/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Isotropic position for finitely many vectors in the plane

Among the linear maps of determinant one, the total length of the images of finitely many vectors
that span the plane has a minimum. The first order conditions at the minimum say that the doubled
directions, weighted by length, balance. -/

public section

namespace PseudolineNOver3LowerBou

open Real

private theorem deriv_shear (w a : ℝ) (hw : 0 ≤ w) :
    HasDerivAt (fun s : ℝ => √((w * cos a + s * (w * sin a)) ^ 2 + (w * sin a) ^ 2))
      (w * sin (2 * a) / 2) 0 := by
  have e : (fun s : ℝ => √((w * cos a + s * (w * sin a)) ^ 2 + (w * sin a) ^ 2))
      = fun s : ℝ => w * √((cos a + s * sin a) ^ 2 + sin a ^ 2) := by
    funext s
    rw [show (w * cos a + s * (w * sin a)) ^ 2 + (w * sin a) ^ 2
      = w ^ 2 * ((cos a + s * sin a) ^ 2 + sin a ^ 2) by ring, sqrt_mul (sq_nonneg w),
      sqrt_sq hw]
  have h1 : HasDerivAt (fun s : ℝ => (cos a + s * sin a) ^ 2 + sin a ^ 2)
      (2 * (cos a * sin a)) 0 := by
    have h3 : HasDerivAt (fun s : ℝ => cos a + s * sin a) (sin a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (sin a)).const_add (cos a)
    have h := (h3.pow 2).add_const (sin a ^ 2)
    convert h using 1
    simp [mul_assoc]
  have h0 : (cos a + 0 * sin a) ^ 2 + sin a ^ 2 = 1 := by
    rw [zero_mul, add_zero]; exact cos_sq_add_sin_sq a
  have h2 := h1.sqrt (by rw [h0]; exact one_ne_zero)
  rw [e]
  convert h2.const_mul w using 1
  rw [h0, sqrt_one, sin_two_mul]; ring

private theorem deriv_scale (w a : ℝ) (hw : 0 ≤ w) :
    HasDerivAt (fun s : ℝ => √((exp s * (w * cos a)) ^ 2 + (exp (-s) * (w * sin a)) ^ 2))
      (w * cos (2 * a)) 0 := by
  have e : (fun s : ℝ => √((exp s * (w * cos a)) ^ 2 + (exp (-s) * (w * sin a)) ^ 2))
      = fun s : ℝ => w * √((exp s * cos a) ^ 2 + (exp (-s) * sin a) ^ 2) := by
    funext s
    rw [show (exp s * (w * cos a)) ^ 2 + (exp (-s) * (w * sin a)) ^ 2
      = w ^ 2 * ((exp s * cos a) ^ 2 + (exp (-s) * sin a) ^ 2) by ring, sqrt_mul (sq_nonneg w),
      sqrt_sq hw]
  have h1 : HasDerivAt (fun s : ℝ => (exp s * cos a) ^ 2 + (exp (-s) * sin a) ^ 2)
      (2 * (cos a ^ 2 - sin a ^ 2)) 0 := by
    have h3 : HasDerivAt (fun s : ℝ => exp (-s)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).exp
    have h4 : HasDerivAt (fun s : ℝ => exp s) 1 0 := by simpa using Real.hasDerivAt_exp 0
    have h := ((h4.mul_const (cos a)).pow 2).add ((h3.mul_const (sin a)).pow 2)
    convert h using 1
    simp; ring
  have h0 : (exp 0 * cos a) ^ 2 + (exp (-0) * sin a) ^ 2 = 1 := by
    simp
  have h2 := h1.sqrt (by rw [h0]; exact one_ne_zero)
  rw [e]
  convert h2.const_mul w using 1
  rw [h0, sqrt_one, cos_two_mul']; ring

private noncomputable def total {ι : Type*} [Fintype ι] (x y : ι → ℝ) (A : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  ∑ p, √((A.1 * x p + A.2.1 * y p) ^ 2 + (A.2.2.1 * x p + A.2.2.2 * y p) ^ 2)

private theorem exists_min {ι : Type*} [Fintype ι] (x y : ι → ℝ) {i j : ι}
    (hD : x i * y j - x j * y i ≠ 0) :
    ∃ A : ℝ × ℝ × ℝ × ℝ, A.1 * A.2.2.2 - A.2.1 * A.2.2.1 = 1 ∧
      ∀ B : ℝ × ℝ × ℝ × ℝ, B.1 * B.2.2.2 - B.2.1 * B.2.2.1 = 1 → total x y A ≤ total x y B := by
  have hc : Continuous (total x y) := by unfold total; fun_prop
  set R := total x y (1, 0, 0, 1) with hR
  let s : Set (ℝ × ℝ × ℝ × ℝ) :=
    {A | A.1 * A.2.2.2 - A.2.1 * A.2.2.1 = 1} ∩ {A | total x y A ≤ R}
  have hs1 : IsClosed s := (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_le hc continuous_const)
  set D := x i * y j - x j * y i with hDdef
  set C := R * (|x i| + |x j| + |y i| + |y j|) / |D| with hC
  have hs2 : s ⊆ Metric.closedBall 0 C := by
    rintro ⟨a, b, c, d⟩ ⟨-, hA⟩
    have hA : total x y (a, b, c, d) ≤ R := hA
    have hD' : 0 < |D| := abs_pos.2 hD
    have hterm : ∀ p, √((a * x p + b * y p) ^ 2 + (c * x p + d * y p) ^ 2) ≤ R := fun p =>
      le_trans (Finset.single_le_sum
        (f := fun p => √((a * x p + b * y p) ^ 2 + (c * x p + d * y p) ^ 2))
        (fun p _ => sqrt_nonneg _) (Finset.mem_univ p)) hA
    have h1 : ∀ p, |a * x p + b * y p| ≤ R := fun p =>
      (abs_le_sqrt (by nlinarith [sq_nonneg (c * x p + d * y p)])).trans (hterm p)
    have h2 : ∀ p, |c * x p + d * y p| ≤ R := fun p =>
      (abs_le_sqrt (by nlinarith [sq_nonneg (a * x p + b * y p)])).trans (hterm p)
    have hR0 : 0 ≤ R := (abs_nonneg _).trans (h1 i)
    have key : ∀ e f : ℝ, |e * x i + f * y i| ≤ R → |e * x j + f * y j| ≤ R →
        |e| ≤ C ∧ |f| ≤ C := by
      intro e f he hf
      have b1 : ∀ r t : ℝ, |r| ≤ R → |r * t| ≤ R * |t| := fun r t hr => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      have n1 := mul_nonneg hR0 (abs_nonneg (x i))
      have n2 := mul_nonneg hR0 (abs_nonneg (x j))
      have n3 := mul_nonneg hR0 (abs_nonneg (y i))
      have n4 := mul_nonneg hR0 (abs_nonneg (y j))
      constructor
      · rw [hC, le_div_iff₀ hD', ← abs_mul,
          show e * D = (e * x i + f * y i) * y j - (e * x j + f * y j) * y i by rw [hDdef]; ring]
        refine (abs_sub _ _).trans ?_
        have := b1 _ (y j) he
        have := b1 _ (y i) hf
        linarith
      · rw [hC, le_div_iff₀ hD', ← abs_mul,
          show f * D = (e * x j + f * y j) * x i - (e * x i + f * y i) * x j by rw [hDdef]; ring]
        refine (abs_sub _ _).trans ?_
        have := b1 _ (x j) he
        have := b1 _ (x i) hf
        linarith
    obtain ⟨k1, k2⟩ := key a b (h1 i) (h1 j)
    obtain ⟨k3, k4⟩ := key c d (h2 i) (h2 j)
    rw [mem_closedBall_zero_iff]
    simp only [Prod.norm_def, Real.norm_eq_abs]
    exact max_le k1 (max_le k2 (max_le k3 k4))
  have hs : IsCompact s := (isCompact_closedBall _ _).of_isClosed_subset hs1 hs2
  have hI : ((1, 0, 0, 1) : ℝ × ℝ × ℝ × ℝ) ∈ s := by
    constructor
    · change (1 : ℝ) * 1 - 0 * 0 = 1; norm_num
    · exact le_refl R
  obtain ⟨A, hA, hmin⟩ := hs.exists_isMinOn ⟨_, hI⟩ hc.continuousOn
  refine ⟨A, hA.1, fun B hB => ?_⟩
  by_cases h : total x y B ≤ R
  · exact hmin (show B ∈ s from ⟨hB, h⟩)
  · exact (show total x y A ≤ R from hA.2).trans (not_le.1 h).le

/-- Finitely many vectors `(x p, y p)` in the plane have nonnegative weights `w p` and angles `θ p`
that describe the absolute values of all their pairwise determinants and for which the weighted
unit vectors at the angles `θ p` cancel. -/
theorem exists_isotropic {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ∃ w θ : ι → ℝ, (∀ p, 0 ≤ w p) ∧
      (∀ p q, |x p * y q - x q * y p| = w p * w q * |sin ((θ p - θ q) / 2)|) ∧
      ∑ p, w p * cos (θ p) = 0 ∧ ∑ p, w p * sin (θ p) = 0 := by
  by_cases h : ∀ i j, x i * y j - x j * y i = 0
  · exact ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun p q => by rw [h]; simp, by simp, by simp⟩
  push Not at h
  obtain ⟨i, j, hD⟩ := h
  obtain ⟨⟨a, b, c, d⟩, hdet, hmin⟩ := exists_min x y hD
  have hdet : a * d - b * c = 1 := hdet
  have hpol : ∀ p, ∃ w t : ℝ, 0 ≤ w ∧ a * x p + b * y p = w * cos t ∧
      c * x p + d * y p = w * sin t := by
    intro p
    let z : ℂ := ⟨a * x p + b * y p, c * x p + d * y p⟩
    exact ⟨‖z‖, Complex.arg z, norm_nonneg _, (Complex.norm_mul_cos_arg z).symm,
      (Complex.norm_mul_sin_arg z).symm⟩
  choose w t hw hu hv using hpol
  refine ⟨w, fun p => 2 * t p, hw, fun p q => ?_, ?_, ?_⟩
  · have e : x p * y q - x q * y p = -(w p * w q * sin ((2 * t p - 2 * t q) / 2)) := by
      rw [show (2 * t p - 2 * t q) / 2 = t p - t q by ring, sin_sub]
      linear_combination -(x p * y q - x q * y p) * hdet + (c * x q + d * y q) * hu p
        + w p * cos (t p) * hv q - (c * x p + d * y p) * hu q - w q * cos (t q) * hv p
    rw [e, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (hw p) (hw q))]
  · have hmin' : IsLocalMin (fun s : ℝ => ∑ p,
        √((exp s * (w p * cos (t p))) ^ 2 + (exp (-s) * (w p * sin (t p))) ^ 2)) 0 := by
      refine Filter.Eventually.of_forall fun s => ?_
      have h := hmin (exp s * a, exp s * b, exp (-s) * c, exp (-s) * d) (by
        change exp s * a * (exp (-s) * d) - exp s * b * (exp (-s) * c) = 1
        have : exp s * exp (-s) = 1 := by rw [← exp_add]; simp
        linear_combination (a * d - b * c) * this + hdet)
      have e : ∀ p, exp s * a * x p + exp s * b * y p = exp s * (w p * cos (t p)) := fun p => by
        rw [← hu]; ring
      have e' : ∀ p, exp (-s) * c * x p + exp (-s) * d * y p = exp (-s) * (w p * sin (t p)) :=
        fun p => by rw [← hv]; ring
      simp only [total, e, e', hu, hv] at h
      simpa using h
    exact hmin'.hasDerivAt_eq_zero
      (HasDerivAt.fun_sum fun p _ => deriv_scale (w p) (t p) (hw p))
  · have hmin' : IsLocalMin (fun s : ℝ => ∑ p,
        √((w p * cos (t p) + s * (w p * sin (t p))) ^ 2 + (w p * sin (t p)) ^ 2)) 0 := by
      refine Filter.Eventually.of_forall fun s => ?_
      have h := hmin (a + s * c, b + s * d, c, d) (by
        change (a + s * c) * d - (b + s * d) * c = 1
        linear_combination hdet)
      have e : ∀ p, (a + s * c) * x p + (b + s * d) * y p
          = w p * cos (t p) + s * (w p * sin (t p)) := fun p => by
        rw [← hu, ← hv]; ring
      simp only [total, e, hu, hv] at h
      simpa using h
    have h := hmin'.hasDerivAt_eq_zero
      (HasDerivAt.fun_sum fun p _ => deriv_shear (w p) (t p) (hw p))
    rw [← Finset.sum_div] at h
    linarith

end PseudolineNOver3LowerBou
