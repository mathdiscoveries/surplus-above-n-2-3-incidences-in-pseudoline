/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cosine series of `|sin u|` times a polynomial in `cos 2u` -/

public section

namespace PseudolineNOver3LowerBou

open Real MeasureTheory intervalIntegral

/-- The `m`-th cosine coefficient of `sin u * g u` on `[0, π]`, for a `π`-periodic `g`. -/
@[expose] noncomputable def sinCoeff (g : ℝ → ℝ) (m : ℤ) : ℝ :=
  1 / π * ∫ u in (0 : ℝ)..π, sin u * g u * cos (2 * m * u)

private theorem den_ne (m : ℤ) : (1 - 4 * (m : ℝ) ^ 2) ≠ 0 := by
  intro h
  have h1 : (1 - 4 * m ^ 2 : ℤ) = 0 := by exact_mod_cast h
  omega

private theorem integral_exp_sin (m : ℤ) :
    ∫ x in (0 : ℝ)..π, Complex.exp (-(2 * m * Complex.I) * x) * Complex.sin x
      = 2 / (1 - 4 * (m : ℂ) ^ 2) := by
  have hd : (1 - 4 * (m : ℂ) ^ 2) ≠ 0 := by exact_mod_cast den_ne m
  set a : ℂ := -(2 * m * Complex.I) with ha
  have ha2 : a ^ 2 + 1 = 1 - 4 * (m : ℂ) ^ 2 := by
    rw [ha]; ring_nf; rw [Complex.I_sq]; ring
  have key : ∀ x ∈ Set.uIcc (0 : ℝ) π, HasDerivAt
      (fun x : ℝ => Complex.exp (a * x) * (a * Complex.sin x - Complex.cos x)
        / (1 - 4 * (m : ℂ) ^ 2))
      (Complex.exp (a * x) * Complex.sin x) x := by
    intro x _
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (a * z) * (a * Complex.sin z - Complex.cos z)
        / (1 - 4 * (m : ℂ) ^ 2)) (Complex.exp (a * x) * Complex.sin x) (x : ℂ) := by
      have e1 : HasDerivAt (fun z : ℂ => Complex.exp (a * z)) (Complex.exp (a * x) * a) (x : ℂ) := by
        simpa using ((hasDerivAt_id (x : ℂ)).const_mul a).cexp
      have e2 : HasDerivAt (fun z : ℂ => a * Complex.sin z - Complex.cos z)
          (a * Complex.cos x - -Complex.sin x) (x : ℂ) :=
        ((Complex.hasDerivAt_sin _).const_mul a).sub (Complex.hasDerivAt_cos _)
      convert (e1.mul e2).div_const (1 - 4 * (m : ℂ) ^ 2) using 1
      rw [eq_div_iff hd, ← ha2]; ring
    exact h1.comp_ofReal
  rw [integral_eq_sub_of_hasDerivAt key (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e : Complex.exp (a * π) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨-m, by rw [ha]; push_cast; ring⟩
  rw [e]
  simp
  ring

private theorem sinCoeff_one (m : ℤ) :
    sinCoeff (fun _ => 1) m = 2 / π / (1 - 4 * (m : ℝ) ^ 2) := by
  have h := congrArg Complex.re (integral_exp_sin m)
  have e : ∀ x : ℝ, (Complex.exp (-(2 * m * Complex.I) * x) * Complex.sin x)
      = Complex.exp (-(2 * m * Complex.I) * x) * Complex.sin x := fun _ => rfl
  have hi : IntervalIntegrable (fun x : ℝ =>
      Complex.exp (-(2 * m * Complex.I) * x) * Complex.sin x) volume 0 π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 := Complex.reCLM.intervalIntegral_comp_comm hi
  have h3 : ∀ x : ℝ, Complex.reCLM (Complex.exp (-(2 * m * Complex.I) * x) * Complex.sin x)
      = sin x * 1 * cos (2 * m * x) := by
    intro x
    rw [show -(2 * m * Complex.I) * x = ((-(2 * m * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.ofReal_sin, Complex.reCLM_apply, Complex.re_mul_ofReal,
      Complex.exp_ofReal_mul_I_re, cos_neg]
    ring
  rw [sinCoeff]
  simp only [h3] at h2
  rw [h2, Complex.reCLM_apply, h]
  have : (2 / (1 - 4 * (m : ℂ) ^ 2)) = ((2 / (1 - 4 * (m : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]
  field_simp

private theorem summable_aux (C : ℝ) : Summable fun m : ℤ => C / (1 + (m : ℝ) ^ 2) := by
  have h : Summable fun m : ℤ => |C| * (1 / (m : ℝ) ^ 2) :=
    ((Real.summable_one_div_int_pow (p := 2)).2 (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually h ?_
  have : ({0} : Set ℤ)ᶜ ∈ Filter.cofinite := (Set.finite_singleton 0).compl_mem_cofinite
  filter_upwards [this] with m hm
  have hm : (m : ℝ) ≠ 0 := by simpa using hm
  have hm2 : 0 < (m : ℝ) ^ 2 := by positivity
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (a := 1 + (m : ℝ) ^ 2) (by positivity),
    div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hm2 (by linarith)) (abs_nonneg _)

private theorem abs_sinCoeff_one (m : ℤ) :
    |sinCoeff (fun _ => 1) m| ≤ 2 / (1 + (m : ℝ) ^ 2) := by
  have hπ : 2 / π ≤ 1 := by rw [div_le_one pi_pos]; exact two_le_pi
  have hπ0 : 0 ≤ 2 / π := by positivity
  rw [sinCoeff_one, abs_div, abs_of_nonneg hπ0]
  have h : (1 + (m : ℝ) ^ 2) / 2 ≤ |1 - 4 * (m : ℝ) ^ 2| := by
    rcases eq_or_ne m 0 with rfl | hm
    · norm_num
    · have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : 1 ≤ m ^ 2 := by have := pow_pos (abs_pos.2 hm) 2; rw [sq_abs] at this; omega
        exact_mod_cast this
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hp : 0 < (1 + (m : ℝ) ^ 2) := by positivity
  calc _ ≤ 1 / |1 - 4 * (m : ℝ) ^ 2| := by gcongr
    _ ≤ 1 / ((1 + (m : ℝ) ^ 2) / 2) := one_div_le_one_div_of_le (by positivity) h
    _ = _ := by rw [one_div_div]

private theorem hasSum_abs_sin_Ico {u : ℝ} (hu : u ∈ Set.Ico 0 π) :
    HasSum (fun m : ℤ => sinCoeff (fun _ => 1) m * cos (2 * m * u)) (sin u) := by
  have : Fact (0 < π) := ⟨pi_pos⟩
  have hc : Continuous (AddCircle.liftIco π 0 fun x : ℝ => (sin x : ℂ)) :=
    AddCircle.liftIco_continuous (by simp) (by fun_prop)
  let f : C(AddCircle π, ℂ) := ⟨_, hc⟩
  have hf : ∀ m, fourierCoeff f m = ((sinCoeff (fun _ => 1) m : ℝ) : ℂ) := by
    intro m
    change fourierCoeff (AddCircle.liftIco π 0 fun x : ℝ => (sin x : ℂ)) m = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral, sinCoeff_one]
    have e : ∀ x : ℝ, fourier (-m) (x : AddCircle (0 + π - 0)) • (sin x : ℂ)
        = Complex.exp (-(2 * m * Complex.I) * x) * Complex.sin x := by
      intro x
      rw [fourier_coe_apply, smul_eq_mul, Complex.ofReal_sin]
      congr 2
      have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
      push_cast
      field_simp
      ring
    simp only [e]
    rw [show (0 + π : ℝ) = π by ring, integral_exp_sin]
    rw [Complex.real_smul]
    push_cast
    rw [sub_zero]
    ring
  have hs : Summable (fourierCoeff f) := by
    refine Summable.of_norm_bounded (summable_aux 2) fun m => ?_
    rw [hf, Complex.norm_real]
    exact abs_sinCoeff_one m
  have h := has_pointwise_sum_fourier_series_of_summable hs (u : AddCircle π)
  have h' := Complex.hasSum_re h
  have e : f (u : AddCircle π) = (sin u : ℂ) :=
    AddCircle.liftIco_coe_apply (p := π) (a := (0 : ℝ)) (f := fun x : ℝ => (sin x : ℂ))
      (by rw [zero_add]; exact hu)
  rw [e, Complex.ofReal_re] at h'
  refine h'.congr_fun ?_ |> fun h => h
  intro m
  rw [hf, fourier_coe_apply, smul_eq_mul, Complex.re_ofReal_mul]
  congr 1
  have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [show 2 * (π : ℂ) * Complex.I * m * u / π = ((2 * m * u : ℝ) : ℂ) * Complex.I by
    push_cast; field_simp, Complex.exp_ofReal_mul_I_re]

private theorem hasSum_abs_sin (u : ℝ) :
    HasSum (fun m : ℤ => sinCoeff (fun _ => 1) m * cos (2 * m * u)) |sin u| := by
  set v := toIcoMod pi_pos 0 u with hv
  have hv' : v ∈ Set.Ico 0 π := by simpa using toIcoMod_mem_Ico pi_pos 0 u
  obtain ⟨j, hj⟩ : ∃ j : ℤ, u = v + j * π :=
    ⟨toIcoDiv pi_pos 0 u, by
      have := toIcoMod_add_toIcoDiv_zsmul pi_pos 0 u
      rw [zsmul_eq_mul] at this; exact this.symm⟩
  have h := hasSum_abs_sin_Ico hv'
  have e1 : |sin u| = sin v := by
    rw [hj, sin_add_int_mul_pi, abs_mul]
    have : |((-1 : ℝ)) ^ j| = 1 := by rw [abs_zpow]; simp
    rw [this, one_mul, abs_of_nonneg (sin_nonneg_of_mem_Icc ⟨hv'.1, hv'.2.le⟩)]
  have e2 : ∀ m : ℤ, cos (2 * m * u) = cos (2 * m * v) := by
    intro m
    rw [hj, show 2 * (m : ℝ) * (v + j * π) = 2 * m * v + ((m * j : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, cos_add_int_mul_two_pi]
  rw [e1]
  simpa only [e2] using h

private theorem sinCoeff_mul_cos {g : ℝ → ℝ} (hg : Continuous g) (m : ℤ) :
    sinCoeff (fun u => g u * cos (2 * u)) m
      = 1 / 2 * (sinCoeff g (m + 1) + sinCoeff g (m - 1)) := by
  have e : ∀ u : ℝ, sin u * (g u * cos (2 * u)) * cos (2 * m * u)
      = 1 / 2 * (sin u * g u * cos (2 * ((m + 1 : ℤ) : ℝ) * u)
        + sin u * g u * cos (2 * ((m - 1 : ℤ) : ℝ) * u)) := by
    intro u
    have h1 : 2 * ((m + 1 : ℤ) : ℝ) * u = 2 * m * u + 2 * u := by push_cast; ring
    have h2 : 2 * ((m - 1 : ℤ) : ℝ) * u = 2 * m * u - 2 * u := by push_cast; ring
    rw [h1, h2, cos_add, cos_sub]; ring
  rw [sinCoeff, sinCoeff, sinCoeff]
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

theorem sinCoeff_add {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (m : ℤ) :
    sinCoeff (fun u => g u + h u) m = sinCoeff g m + sinCoeff h m := by
  rw [sinCoeff, sinCoeff, sinCoeff, ← mul_add, ← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  congr 2
  funext u; ring

theorem sinCoeff_const_mul (c : ℝ) (g : ℝ → ℝ) (m : ℤ) :
    sinCoeff (fun u => c * g u) m = c * sinCoeff g m := by
  have e : ∀ u : ℝ, sin u * (c * g u) * cos (2 * m * u) = c * (sin u * g u * cos (2 * m * u)) :=
    fun u => by ring
  rw [sinCoeff, sinCoeff]
  simp only [e]
  rw [intervalIntegral.integral_const_mul]; ring

private theorem shift_bound (m : ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    1 / (1 + ((m + s : ℤ) : ℝ) ^ 2) ≤ 3 / (1 + (m : ℝ) ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases hs with rfl | rfl <;> push_cast
  · nlinarith [sq_nonneg (2 * (m : ℝ) + 3)]
  · nlinarith [sq_nonneg (2 * (m : ℝ) - 3)]

/-- For a polynomial `P`, the function `|sin u| * P (cos 2u)` is the sum of its cosine series,
and the coefficients decay quadratically. -/
theorem hasSum_abs_sin_mul (P : Polynomial ℝ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ, |sinCoeff (fun u => P.eval (cos (2 * u))) m|
      ≤ C / (1 + (m : ℝ) ^ 2)) ∧
    ∀ u : ℝ, HasSum (fun m : ℤ => sinCoeff (fun u => P.eval (cos (2 * u))) m * cos (2 * m * u))
      (|sin u| * P.eval (cos (2 * u))) := by
  have hcont : ∀ Q : Polynomial ℝ, Continuous fun u : ℝ => Q.eval (cos (2 * u)) := fun Q =>
    Q.continuous.comp (by fun_prop)
  induction P using Polynomial.induction_on with
  | C a =>
    have e : ∀ m, sinCoeff (fun u => (Polynomial.C a).eval (cos (2 * u))) m
        = a * sinCoeff (fun _ => 1) m := by
      intro m
      rw [← sinCoeff_const_mul]; simp
    refine ⟨⟨|a| * 2, by positivity, fun m => ?_⟩, fun u => ?_⟩
    · rw [e, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (abs_sinCoeff_one m) (abs_nonneg _)
    · simp only [e, mul_assoc a]
      rw [Polynomial.eval_C, mul_comm]
      exact (hasSum_abs_sin u).mul_left a
  | add P Q hP hQ =>
    obtain ⟨⟨C, hC, hP1⟩, hP2⟩ := hP
    obtain ⟨⟨D, hD, hQ1⟩, hQ2⟩ := hQ
    have e : ∀ m, sinCoeff (fun u => (P + Q).eval (cos (2 * u))) m
        = sinCoeff (fun u => P.eval (cos (2 * u))) m
          + sinCoeff (fun u => Q.eval (cos (2 * u))) m := by
      intro m
      rw [← sinCoeff_add (hcont P) (hcont Q)]; simp
    refine ⟨⟨C + D, by positivity, fun m => ?_⟩, fun u => ?_⟩
    · rw [e, add_div]
      exact (abs_add_le _ _).trans (add_le_add (hP1 m) (hQ1 m))
    · simp only [e, add_mul]
      rw [Polynomial.eval_add, mul_add]
      exact (hP2 u).add (hQ2 u)
  | monomial j a h =>
    set P : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ j with hP
    obtain ⟨⟨C, hC, hP1⟩, hP2⟩ := h
    have e : ∀ m, sinCoeff (fun u => (Polynomial.C a * Polynomial.X ^ (j + 1)).eval
        (cos (2 * u))) m
        = 1 / 2 * (sinCoeff (fun u => P.eval (cos (2 * u))) (m + 1)
          + sinCoeff (fun u => P.eval (cos (2 * u))) (m - 1)) := by
      intro m
      rw [← sinCoeff_mul_cos (hcont P)]
      congr 1; ext u
      rw [pow_succ, ← mul_assoc, Polynomial.eval_mul, Polynomial.eval_X]
    refine ⟨⟨3 * C, by positivity, fun m => ?_⟩, fun u => ?_⟩
    · rw [e]
      have h1 := hP1 (m + 1)
      have h2 := hP1 (m - 1)
      have h3 := mul_le_mul_of_nonneg_left (shift_bound m 1 (Or.inl rfl)) hC
      have h4 := mul_le_mul_of_nonneg_left (shift_bound m (-1) (Or.inr rfl)) hC
      rw [mul_one_div] at h3 h4
      rw [← sub_eq_add_neg] at h4
      have h5 : C * (3 / (1 + (m : ℝ) ^ 2)) = 3 * C / (1 + (m : ℝ) ^ 2) := by ring
      rw [h5] at h3 h4
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h6 := abs_add_le (sinCoeff (fun u => P.eval (cos (2 * u))) (m + 1))
        (sinCoeff (fun u => P.eval (cos (2 * u))) (m - 1))
      linarith
    · have h := hP2 u
      set b := sinCoeff (fun u => P.eval (cos (2 * u))) with hb
      -- multiply by the cosine and reindex the two shifted series
      have hsum : Summable fun m : ℤ => b m * sin (2 * m * u) := by
        refine Summable.of_norm_bounded (summable_aux C) fun m => ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (hP1 m)
      obtain ⟨σ, hσ⟩ := hsum
      have g1 : HasSum (fun m : ℤ => b m * cos (2 * ((m - 1 : ℤ) : ℝ) * u))
          (|sin u| * P.eval (cos (2 * u)) * cos (2 * u) + σ * sin (2 * u)) := by
        refine ((h.mul_right (cos (2 * u))).add (hσ.mul_right (sin (2 * u)))).congr_fun ?_ |>
          fun h => h
        intro m
        rw [show 2 * ((m - 1 : ℤ) : ℝ) * u = 2 * m * u - 2 * u by push_cast; ring, cos_sub]
        ring
      have g2 : HasSum (fun m : ℤ => b m * cos (2 * ((m + 1 : ℤ) : ℝ) * u))
          (|sin u| * P.eval (cos (2 * u)) * cos (2 * u) - σ * sin (2 * u)) := by
        refine ((h.mul_right (cos (2 * u))).sub (hσ.mul_right (sin (2 * u)))).congr_fun ?_ |>
          fun h => h
        intro m
        rw [show 2 * ((m + 1 : ℤ) : ℝ) * u = 2 * m * u + 2 * u by push_cast; ring, cos_add]
        ring
      have g1' := (Equiv.addRight (1 : ℤ)).hasSum_iff.2 g1
      have g2' := (Equiv.addRight (-1 : ℤ)).hasSum_iff.2 g2
      have g := (g1'.add g2').mul_left (1 / 2)
      have e3 : |sin u| * (Polynomial.C a * Polynomial.X ^ (j + 1)).eval (cos (2 * u))
          = 1 / 2 * (|sin u| * P.eval (cos (2 * u)) * cos (2 * u) + σ * sin (2 * u)
            + (|sin u| * P.eval (cos (2 * u)) * cos (2 * u) - σ * sin (2 * u))) := by
        rw [pow_succ, ← mul_assoc, Polynomial.eval_mul, Polynomial.eval_X]; ring
      rw [e3]
      refine g.congr_fun ?_ |> fun h => h
      intro m
      rw [e]
      simp only [Function.comp, Equiv.coe_addRight, add_sub_cancel_right,
        ← sub_eq_add_neg]
      rw [show (m - 1 + 1 : ℤ) = m by ring]
      ring

theorem sinCoeff_one_eq (m : ℤ) :
    sinCoeff (fun _ => 1) m = -(2 / π) / (4 * (m : ℝ) ^ 2 - 1) := by
  rw [sinCoeff_one, ← neg_sub, div_neg, neg_div]

/-- The coefficients of `|sin u| * (cos 2u + 1/3)`. -/
theorem sinCoeff_cos_add_third (m : ℤ) :
    sinCoeff (fun u => cos (2 * u) + 1 / 3) m
      = 1 / 2 * (sinCoeff (fun _ => 1) (m + 1) + sinCoeff (fun _ => 1) (m - 1))
        + 1 / 3 * sinCoeff (fun _ => 1) m := by
  rw [sinCoeff_add (g := fun u => cos (2 * u)) (h := fun _ => 1 / 3) (by fun_prop) (by fun_prop),
    ← sinCoeff_mul_cos (g := fun _ => (1 : ℝ)) (by fun_prop), ← sinCoeff_const_mul]
  simp

end PseudolineNOver3LowerBou
