/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Sine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-! # The trigonometric kernel

The kernel `cos + 1/3 + β (h - 1/1000)` has a nonpositive double sum against `|sin|` in isotropic
position, and yields a uniform gain at every crossing of two, three or four lines. -/

public section

namespace PseudolineNOver3LowerBou

open Real MeasureTheory intervalIntegral Polynomial

/-! ## The bump polynomial -/

private noncomputable def bump (N : ℕ) : ℝ[X] :=
  (1 - C (4 / 9) * (X + C (1 / 2)) ^ 2) ^ N + (1 - C (1 / 4) * (X + C 1) ^ 2) ^ N

private theorem bump_eval (N : ℕ) (x : ℝ) : (bump N).eval x
    = (1 - 4 / 9 * (x + 1 / 2) ^ 2) ^ N + (1 - 1 / 4 * (x + 1) ^ 2) ^ N := by
  simp [bump]

private theorem base_mem {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 1) :
    (0 ≤ 1 - 4 / 9 * (x + 1 / 2) ^ 2 ∧ 1 - 4 / 9 * (x + 1 / 2) ^ 2 ≤ 1) ∧
      (0 ≤ 1 - 1 / 4 * (x + 1) ^ 2 ∧ 1 - 1 / 4 * (x + 1) ^ 2 ≤ 1) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x + 1 / 2), sq_nonneg (x + 1)]

private theorem bump_nonneg (N : ℕ) {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 1) :
    0 ≤ (bump N).eval x := by
  obtain ⟨⟨a, -⟩, b, -⟩ := base_mem h0 h1
  rw [bump_eval]; positivity

private theorem bump_le (N : ℕ) {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 1) :
    (bump N).eval x ≤ 2 := by
  obtain ⟨⟨a, a'⟩, b, b'⟩ := base_mem h0 h1
  rw [bump_eval]
  linarith [pow_le_one₀ (n := N) a a', pow_le_one₀ (n := N) b b']

private theorem one_le_bump (N : ℕ) {x : ℝ} (hx : x = -1 ∨ x = -1 / 2) :
    1 ≤ (bump N).eval x := by
  rw [bump_eval]
  rcases hx with rfl | rfl
  · have : (0 : ℝ) ≤ (1 - 4 / 9 * (-1 + 1 / 2) ^ 2) ^ N := by norm_num
    norm_num at this ⊢
  · have : (0 : ℝ) ≤ (1 - 1 / 4 * (-1 / 2 + 1) ^ 2) ^ N := by norm_num
    norm_num at this ⊢

private theorem ae_cos_ne (c : ℝ) : ∀ᵐ u : ℝ, u ∈ Set.Icc 0 π → cos u ≠ c := by
  have h : {u : ℝ | u ∈ Set.Icc 0 π ∧ cos u = c}.Subsingleton := by
    rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩
    exact injOn_cos hu hv (hu'.trans hv'.symm)
  have h2 : volume {u : ℝ | u ∈ Set.Icc 0 π ∧ cos u = c} = 0 := h.measure_zero _
  rw [ae_iff]
  convert h2 using 2
  ext u
  simp only [Set.mem_ofPred_eq, Classical.not_imp, not_not]

private theorem tendsto_bump_integral :
    Filter.Tendsto (fun N : ℕ => ∫ u in (0 : ℝ)..π, sin u * (bump N).eval (cos (2 * u)) * cos 0)
      Filter.atTop (nhds 0) := by
  have key : Filter.Tendsto
      (fun N : ℕ => ∫ u in (0 : ℝ)..π, sin u * (bump N).eval (cos (2 * u)) * cos 0)
      Filter.atTop (nhds (∫ u in (0 : ℝ)..π, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
      ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall fun N => Continuous.aestronglyMeasurable ?_
      have := (bump N).continuous
      fun_prop
    · refine Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun u _ => ?_
      rw [cos_zero, mul_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (bump_nonneg N (neg_one_le_cos _) (cos_le_one _))]
      calc _ ≤ 1 * (bump N).eval (cos (2 * u)) :=
            mul_le_mul_of_nonneg_right (abs_sin_le_one u)
              (bump_nonneg N (neg_one_le_cos _) (cos_le_one _))
        _ ≤ 2 := by rw [one_mul]; exact bump_le N (neg_one_le_cos _) (cos_le_one _)
    · filter_upwards [ae_cos_ne 0, ae_cos_ne (1 / 2), ae_cos_ne (-1 / 2)] with u h1 h2 h3 hu
      rw [Set.uIoc_of_le pi_pos.le] at hu
      have hu' : u ∈ Set.Icc 0 π := ⟨hu.1.le, hu.2⟩
      have h1 := h1 hu'
      have h2 := h2 hu'
      have h3 := h3 hu'
      obtain ⟨⟨a, -⟩, b, -⟩ := base_mem (neg_one_le_cos (2 * u)) (cos_le_one (2 * u))
      have n1 : cos (2 * u) + 1 / 2 ≠ 0 := by
        rw [cos_two_mul]
        intro h
        have : (cos u - 1 / 2) * (cos u - -1 / 2) = 0 := by linear_combination h / 2
        rcases mul_eq_zero.1 this with h | h
        · exact h2 (sub_eq_zero.1 h)
        · exact h3 (sub_eq_zero.1 h)
      have n2 : cos (2 * u) + 1 ≠ 0 := by
        rw [cos_two_mul]
        intro h
        have : cos u ^ 2 = 0 := by linear_combination h / 2
        exact h1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      have p1 : 0 < (cos (2 * u) + 1 / 2) ^ 2 := by positivity
      have p2 : 0 < (cos (2 * u) + 1) ^ 2 := by positivity
      have t1 := tendsto_pow_atTop_nhds_zero_of_lt_one a (by linarith)
      have t2 := tendsto_pow_atTop_nhds_zero_of_lt_one b (by linarith)
      have t := ((t1.add t2).const_mul (sin u)).mul_const (cos 0)
      simpa only [bump_eval, add_zero, mul_zero, zero_mul] using t
  simpa using key

private theorem exists_bump : ∃ N : ℕ,
    sinCoeff (fun u => (bump N).eval (cos (2 * u))) 0 ≤ 1 / 1000 * (2 / π) := by
  have h := tendsto_bump_integral.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000 * 2))
  obtain ⟨N, hN⟩ := h.exists
  refine ⟨N, ?_⟩
  rw [sinCoeff]
  have e : ∀ u : ℝ, cos (2 * ((0 : ℤ) : ℝ) * u) = cos 0 := fun u => by simp
  simp only [e]
  have := mul_le_mul_of_nonneg_left hN.le (by positivity : (0 : ℝ) ≤ 1 / π)
  refine this.trans (le_of_eq ?_)
  ring

/-! ## The double sum in isotropic position -/

private theorem sinCoeff_third_le (m : ℤ) (h1 : m ≠ 1) (h2 : m ≠ -1) :
    (m = 0 ∧ sinCoeff (fun u => cos (2 * u) + 1 / 3) m = 0) ∨
      sinCoeff (fun u => cos (2 * u) + 1 / 3) m ≤ -(1 / (6 * π)) / (1 + (m : ℝ) ^ 2) := by
  have hπ := pi_pos
  rcases eq_or_ne m 0 with rfl | h0
  · left
    refine ⟨rfl, ?_⟩
    rw [sinCoeff_cos_add_third, sinCoeff_one_eq, sinCoeff_one_eq, sinCoeff_one_eq]
    norm_num
    field_simp
    norm_num
  · right
    have hneg : ∀ j : ℤ, j ≠ 0 → sinCoeff (fun _ => 1) j ≤ 0 := by
      intro j hj
      rw [sinCoeff_one_eq]
      have : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
        have : 1 ≤ j ^ 2 := by have := pow_pos (abs_pos.2 hj) 2; rw [sq_abs] at this; omega
        exact_mod_cast this
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (by linarith)
    have a1 := hneg (m + 1) (by omega)
    have a2 := hneg (m - 1) (by omega)
    have hm : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : 1 ≤ m ^ 2 := by have := pow_pos (abs_pos.2 h0) 2; rw [sq_abs] at this; omega
      exact_mod_cast this
    have a3 : sinCoeff (fun _ => 1) m ≤ -(1 / (2 * π)) / (1 + (m : ℝ) ^ 2) := by
      rw [sinCoeff_one_eq, neg_div, neg_div, neg_le_neg_iff, div_div, div_div,
        div_le_div_iff₀ (by positivity) (mul_pos hπ (by linarith))]
      nlinarith
    rw [sinCoeff_cos_add_third]
    have : -(1 / (6 * π)) / (1 + (m : ℝ) ^ 2) = 1 / 3 * (-(1 / (2 * π)) / (1 + (m : ℝ) ^ 2)) := by
      field_simp; norm_num
    rw [this]
    linarith

private theorem double_sum_cos {ι : Type*} [Fintype ι] (w θ : ι → ℝ) (m : ℤ) :
    ∑ p, ∑ q, w p * w q * cos (2 * m * ((θ p - θ q) / 2))
      = (∑ p, w p * cos (m * θ p)) ^ 2 + (∑ p, w p * sin (m * θ p)) ^ 2 := by
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show 2 * (m : ℝ) * ((θ p - θ q) / 2) = m * θ p - m * θ q by ring, cos_sub]
  ring

private theorem double_sum_nonpos {ι : Type*} [Fintype ι] {g : ℝ → ℝ} {b : ℤ → ℝ}
    (hg : ∀ u, HasSum (fun m : ℤ => b m * cos (2 * m * u)) (g u))
    (hb : ∀ m : ℤ, m ≠ 1 → m ≠ -1 → b m ≤ 0) {w θ : ι → ℝ}
    (h1 : ∑ p, w p * cos (θ p) = 0) (h2 : ∑ p, w p * sin (θ p) = 0) :
    ∑ p, ∑ q, w p * w q * g ((θ p - θ q) / 2) ≤ 0 := by
  have h : HasSum (fun m : ℤ => ∑ p, ∑ q, w p * w q * (b m * cos (2 * m * ((θ p - θ q) / 2))))
      (∑ p, ∑ q, w p * w q * g ((θ p - θ q) / 2)) :=
    hasSum_sum fun p _ => hasSum_sum fun q _ => (hg _).mul_left _
  refine hasSum_le (fun m => ?_) h hasSum_zero
  have e : ∑ p, ∑ q, w p * w q * (b m * cos (2 * m * ((θ p - θ q) / 2)))
      = b m * ((∑ p, w p * cos (m * θ p)) ^ 2 + (∑ p, w p * sin (m * θ p)) ^ 2) := by
    rw [← double_sum_cos, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e]
  by_cases hm : m = 1 ∨ m = -1
  · have h0 : (∑ p, w p * cos (m * θ p)) ^ 2 + (∑ p, w p * sin (m * θ p)) ^ 2 = 0 := by
      rcases hm with rfl | rfl
      · simp [h1, h2]
      · simp [h1, h2]
    rw [h0, mul_zero]
  · push Not at hm
    exact mul_nonpos_of_nonpos_of_nonneg (hb m hm.1 hm.2) (by positivity)

/-! ## Small sets of unit vectors -/

private theorem exists_special_pair {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4) (θ : Fin r → ℝ)
    (h1 : ∑ i, cos (θ i) = 0) (h2 : ∑ i, sin (θ i) = 0) :
    ∃ i j, i ≠ j ∧ (cos (θ i - θ j) = -1 ∨ cos (θ i - θ j) = -1 / 2) := by
  rcases hr with rfl | rfl | rfl
  · refine ⟨0, 1, by decide, Or.inl ?_⟩
    rw [Fin.sum_univ_two] at h1 h2
    rw [cos_sub]
    linear_combination cos (θ 0) * h1 + sin (θ 0) * h2 - cos_sq_add_sin_sq (θ 0)
  · refine ⟨0, 1, by decide, Or.inr ?_⟩
    rw [Fin.sum_univ_three] at h1 h2
    rw [cos_sub]
    have e1 : cos (θ 2) = -(cos (θ 0) + cos (θ 1)) := by linear_combination h1
    have e2 : sin (θ 2) = -(sin (θ 0) + sin (θ 1)) := by linear_combination h2
    have e := cos_sq_add_sin_sq (θ 2)
    rw [e1, e2] at e
    linear_combination e / 2 - cos_sq_add_sin_sq (θ 0) / 2 - cos_sq_add_sin_sq (θ 1) / 2
  · rw [Fin.sum_univ_four] at h1 h2
    -- pass to complex numbers of modulus one
    let z : Fin 4 → ℂ := fun i => ⟨cos (θ i), sin (θ i)⟩
    let c : Fin 4 → ℂ := fun i => ⟨cos (θ i), -sin (θ i)⟩
    have hz : ∀ i, z i * c i = 1 := by
      intro i
      apply Complex.ext
      · simp only [z, c, Complex.mul_re, Complex.one_re]
        linear_combination cos_sq_add_sin_sq (θ i)
      · simp only [z, c, Complex.mul_im, Complex.one_im]; ring
    have s1 : z 0 + z 1 + z 2 + z 3 = 0 := by
      apply Complex.ext
      · simpa [z] using h1
      · simpa [z] using h2
    have s2 : c 0 + c 1 + c 2 + c 3 = 0 := by
      apply Complex.ext
      · simpa [c] using h1
      · simp only [c, Complex.add_im, Complex.zero_im]; linear_combination -h2
    have key : (z 0 + z 1) * ((z 0 + z 2) * (z 0 + z 3)) = 0 := by
      have e4 : z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3
          = z 0 * z 1 * z 2 * z 3 * (c 0 + c 1 + c 2 + c 3) := by
        linear_combination -(z 0 * z 1 * z 2) * hz 3 - (z 0 * z 1 * z 3) * hz 2
          - (z 0 * z 2 * z 3) * hz 1 - (z 1 * z 2 * z 3) * hz 0
      rw [s2, mul_zero] at e4
      linear_combination z 0 ^ 2 * s1 + e4
    have fin : ∀ j, z 0 + z j = 0 → cos (θ 0 - θ j) = -1 := by
      intro j hj
      have a1 := congrArg Complex.re hj
      have a2 := congrArg Complex.im hj
      simp only [z, Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] at a1 a2
      rw [cos_sub]
      linear_combination cos (θ 0) * a1 + sin (θ 0) * a2 - cos_sq_add_sin_sq (θ 0)
    rcases mul_eq_zero.1 key with h | h
    · exact ⟨0, 1, by decide, Or.inl (fin 1 h)⟩
    · rcases mul_eq_zero.1 h with h | h
      · exact ⟨0, 2, by decide, Or.inl (fin 2 h)⟩
      · exact ⟨0, 3, by decide, Or.inl (fin 3 h)⟩

private theorem square_sum {ι : Type*} [DecidableEq ι] (B : Finset ι) (θ : ι → ℝ) :
    (∑ i ∈ B, cos (θ i)) ^ 2 + (∑ i ∈ B, sin (θ i)) ^ 2
      = B.card + ∑ x ∈ B.offDiag, cos (θ x.1 - θ x.2) := by
  have h : ∑ x ∈ B ×ˢ B, cos (θ x.1 - θ x.2)
      = ∑ x ∈ B.diag, cos (θ x.1 - θ x.2) + ∑ x ∈ B.offDiag, cos (θ x.1 - θ x.2) := by
    rw [← Finset.sum_union (Finset.disjoint_diag_offDiag B), Finset.diag_union_offDiag]
  have h2 : ∑ x ∈ B.diag, cos (θ x.1 - θ x.2) = B.card := by
    rw [Finset.sum_diag]; simp
  rw [← h2, ← h, Finset.sum_product, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => (cos_sub _ _).symm

private theorem exists_reduced (t : ℝ) :
    ∃ t' ∈ Set.Icc (0 : ℝ) (2 * π), cos t' = cos t ∧ sin t' = sin t := by
  have h2 := two_pi_pos
  have h := toIcoMod_mem_Ico h2 0 t
  have h3 := toIcoMod_add_toIcoDiv_zsmul h2 0 t
  rw [zsmul_eq_mul] at h3
  refine ⟨toIcoMod h2 0 t, ⟨h.1, ?_⟩, ?_, ?_⟩
  · simpa using h.2.le
  · conv_rhs => rw [← h3]
    rw [cos_add_int_mul_two_pi]
  · conv_rhs => rw [← h3]
    rw [sin_add_int_mul_two_pi]

private theorem exists_gain_fin (N : ℕ) {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ τ → ∀ θ : Fin r → ℝ,
      β / 2 ≤ (∑ i, cos (θ i)) ^ 2 + (∑ i, sin (θ i)) ^ 2
        + β * ∑ x ∈ (Finset.univ : Finset (Fin r)).offDiag,
          (bump N).eval (cos (θ x.1 - θ x.2)) := by
  let g : (Fin r → ℝ) → ℝ := fun θ => (∑ i, cos (θ i)) ^ 2 + (∑ i, sin (θ i)) ^ 2
  let h : (Fin r → ℝ) → ℝ := fun θ =>
    ∑ x ∈ (Finset.univ : Finset (Fin r)).offDiag, (bump N).eval (cos (θ x.1 - θ x.2))
  have hg : Continuous g := by fun_prop
  have hb : Continuous fun x : ℝ => (bump N).eval x := (bump N).continuous
  have hh : Continuous h := continuous_finsetSum _ fun x _ => hb.comp (by fun_prop)
  have h0 : ∀ θ, 0 ≤ h θ := fun θ => Finset.sum_nonneg fun x _ =>
    bump_nonneg N (neg_one_le_cos _) (cos_le_one _)
  have g0 : ∀ θ, 0 ≤ g θ := fun θ => by positivity
  let s : Set (Fin r → ℝ) :=
    (Set.univ.pi fun _ => Set.Icc (0 : ℝ) (2 * π)) ∩ {θ | h θ ≤ 1 / 2}
  have hs : IsCompact s := (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_le hh continuous_const)
  have hτ : ∃ τ : ℝ, 0 < τ ∧ ∀ θ ∈ s, τ ≤ g θ := by
    rcases s.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun θ hθ => by rw [he] at hθ; exact absurd hθ (Set.notMem_empty _)⟩
    · obtain ⟨θ₀, hθ₀, hmin⟩ := hs.exists_isMinOn hne hg.continuousOn
      refine ⟨g θ₀, lt_of_le_of_ne (g0 _) fun hz => ?_, fun θ hθ => hmin hθ⟩
      have hz : (∑ i, cos (θ₀ i)) ^ 2 + (∑ i, sin (θ₀ i)) ^ 2 = 0 := hz.symm
      have z1 : ∑ i, cos (θ₀ i) = 0 := by
        have : (∑ i, cos (θ₀ i)) ^ 2 = 0 := le_antisymm (by
          linarith [sq_nonneg (∑ i, sin (θ₀ i))]) (sq_nonneg _)
        exact (pow_eq_zero_iff two_ne_zero).1 this
      have z2 : ∑ i, sin (θ₀ i) = 0 := by
        have : (∑ i, sin (θ₀ i)) ^ 2 = 0 := le_antisymm (by
          linarith [sq_nonneg (∑ i, cos (θ₀ i))]) (sq_nonneg _)
        exact (pow_eq_zero_iff two_ne_zero).1 this
      obtain ⟨i, j, hij, hc⟩ := exists_special_pair hr θ₀ z1 z2
      have hsl := Finset.single_le_sum
        (f := fun x : Fin r × Fin r => (bump N).eval (cos (θ₀ x.1 - θ₀ x.2)))
        (s := (Finset.univ : Finset (Fin r)).offDiag) (a := (i, j))
        (fun x _ => bump_nonneg N (neg_one_le_cos _) (cos_le_one _))
        (Finset.mem_offDiag.2 ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
      have h1 : 1 ≤ h θ₀ := (one_le_bump N hc).trans hsl
      have h2 : h θ₀ ≤ 1 / 2 := hθ₀.2
      linarith
  obtain ⟨τ, hτ0, hτ⟩ := hτ
  refine ⟨τ, hτ0, fun β hβ hβτ θ => ?_⟩
  choose θ' hθ' hcos hsin using fun i => exists_reduced (θ i)
  have e1 : (∑ i, cos (θ i)) ^ 2 + (∑ i, sin (θ i)) ^ 2 = g θ' := by
    simp only [g, hcos, hsin]
  have e2 : ∑ x ∈ (Finset.univ : Finset (Fin r)).offDiag, (bump N).eval (cos (θ x.1 - θ x.2))
      = h θ' := by
    simp only [h, cos_sub, hcos, hsin]
  rw [e1, e2]
  by_cases hle : h θ' ≤ 1 / 2
  · have := hτ θ' ⟨fun i _ => hθ' i, hle⟩
    have := mul_nonneg hβ (h0 θ')
    linarith
  · have := mul_le_mul_of_nonneg_left (not_le.1 hle).le hβ
    have := g0 θ'
    linarith

private theorem exists_gain (N : ℕ) : ∃ τ : ℝ, 0 < τ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ τ →
    ∀ (n : ℕ) (B : Finset (Fin n)) (θ : Fin n → ℝ), 2 ≤ B.card →
      (if B.card ≤ 4 then β / 8 * B.card else 0) - B.card
        ≤ ∑ x ∈ B.offDiag, (cos (θ x.1 - θ x.2) + β * (bump N).eval (cos (θ x.1 - θ x.2))) := by
  obtain ⟨τ₂, p2, h2⟩ := exists_gain_fin N (r := 2) (by simp)
  obtain ⟨τ₃, p3, h3⟩ := exists_gain_fin N (r := 3) (by simp)
  obtain ⟨τ₄, p4, h4⟩ := exists_gain_fin N (r := 4) (by simp)
  refine ⟨min τ₂ (min τ₃ τ₄), lt_min p2 (lt_min p3 p4), fun β hβ hβτ n B θ hB => ?_⟩
  have b2 := hβτ.trans (min_le_left _ _)
  have b3 := (hβτ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have b4 := (hβτ.trans (min_le_right _ _)).trans (min_le_right _ _)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq := square_sum B θ
  split_ifs with hc
  · obtain ⟨r, hr⟩ : ∃ r, B.card = r := ⟨_, rfl⟩
    have hr' : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    have key : ∀ θ : Fin r → ℝ, β / 2 ≤ (∑ i, cos (θ i)) ^ 2 + (∑ i, sin (θ i)) ^ 2
        + β * ∑ x ∈ (Finset.univ : Finset (Fin r)).offDiag,
          (bump N).eval (cos (θ x.1 - θ x.2)) := by
      rcases hr' with rfl | rfl | rfl
      exacts [h2 β hβ b2, h3 β hβ b3, h4 β hβ b4]
    let e := B.orderEmbOfFin hr
    have hmap : B = Finset.univ.map e.toEmbedding := (Finset.map_orderEmbOfFin_univ B hr).symm
    have k := key (θ ∘ e)
    have s1 : ∀ f : ℝ → ℝ, ∑ i, f ((θ ∘ e) i) = ∑ i ∈ B, f (θ i) := fun f => by
      conv_rhs => rw [hmap]
      rw [Finset.sum_map]; rfl
    have s2 : ∑ x ∈ (Finset.univ : Finset (Fin r)).offDiag,
        (bump N).eval (cos ((θ ∘ e) x.1 - (θ ∘ e) x.2))
        = ∑ x ∈ B.offDiag, (bump N).eval (cos (θ x.1 - θ x.2)) := by
      refine Finset.sum_bij (fun x _ => (e x.1, e x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_offDiag] at hx ⊢
        exact ⟨B.orderEmbOfFin_mem hr _, B.orderEmbOfFin_mem hr _,
          fun h => hx.2.2 (e.injective h)⟩
      · intro x _ y _ hxy
        rw [Prod.mk.injEq] at hxy
        exact Prod.ext (e.injective hxy.1) (e.injective hxy.2)
      · intro y hy
        rw [Finset.mem_offDiag] at hy
        have m : ∀ i ∈ B, ∃ a, e a = i := fun i hi => by
          rw [hmap] at hi
          obtain ⟨a, -, ha⟩ := Finset.mem_map.1 hi
          exact ⟨a, ha⟩
        obtain ⟨a, ha⟩ := m _ hy.1
        obtain ⟨b, hb⟩ := m _ hy.2.1
        refine ⟨(a, b), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩, ?_⟩
        · intro hab
          have hab : a = b := hab
          exact hy.2.2 (by rw [← ha, ← hb, hab])
        · exact Prod.ext ha hb
      · intro x _; rfl
    rw [s1 cos, s1 sin, s2, hsq] at k
    have : (B.card : ℝ) ≤ 4 := by exact_mod_cast hc
    nlinarith
  · have : 0 ≤ ∑ x ∈ B.offDiag, (bump N).eval (cos (θ x.1 - θ x.2)) :=
      Finset.sum_nonneg fun x _ => bump_nonneg N (neg_one_le_cos _) (cos_le_one _)
    have := mul_nonneg hβ this
    nlinarith [sq_nonneg (∑ i ∈ B, cos (θ i)), sq_nonneg (∑ i ∈ B, sin (θ i))]

/-- The kernel has absolute value at most `4` on `[-1, 1]`. For weights `w p` and angles `θ p` with
`∑ w p cos (θ p) = ∑ w p sin (θ p) = 0`, its double sum with the factors
`w p * w q * |sin ((θ p - θ q) / 2)|` is nonpositive. For `r ≥ 2` angles its sum over the ordered
pairs of distinct indices is at least `r (r - 1) (1/3 - β/1000) - r`, with an extra gain of
`β r / 8` when `r ≤ 4`. -/
theorem exists_kernel : ∃ (β : ℝ) (κ : ℝ → ℝ), 0 < β ∧ β ≤ 1 ∧
    (∀ x, -1 ≤ x → x ≤ 1 → |κ x| ≤ 4) ∧
    (∀ (K : ℕ) (w θ : Fin K → ℝ), ∑ p, w p * cos (θ p) = 0 → ∑ p, w p * sin (θ p) = 0 →
      ∑ p, ∑ q, w p * w q * |sin ((θ p - θ q) / 2)| * κ (cos (θ p - θ q)) ≤ 0) ∧
    ∀ (n : ℕ) (B : Finset (Fin n)) (θ : Fin n → ℝ), 2 ≤ B.card →
      (if B.card ≤ 4 then β / 8 * B.card else 0) - B.card
          + (1 / 3 - β / 1000) * (B.card * (B.card - 1))
        ≤ ∑ x ∈ B.offDiag, κ (cos (θ x.1 - θ x.2)) := by
  obtain ⟨N, hN⟩ := exists_bump
  obtain ⟨τ, hτ, hgain⟩ := exists_gain N
  set P : ℝ[X] := bump N + C (-1 / 1000) with hP
  obtain ⟨⟨D, hD0, hD⟩, -⟩ := hasSum_abs_sin_mul P
  have hP0 : sinCoeff (fun u => P.eval (cos (2 * u))) 0 ≤ 0 := by
    have e : sinCoeff (fun u => P.eval (cos (2 * u))) 0
        = sinCoeff (fun u => (bump N).eval (cos (2 * u))) 0
          + -1 / 1000 * sinCoeff (fun _ => 1) 0 := by
      rw [← sinCoeff_const_mul, ← sinCoeff_add
        (g := fun u => (bump N).eval (cos (2 * u))) (h := fun _ => -1 / 1000 * 1)
        ((bump N).continuous.comp (by fun_prop : Continuous fun u : ℝ => cos (2 * u)))
        (by fun_prop)]
      simp [hP]
    rw [e, sinCoeff_one_eq]
    norm_num at hN ⊢
    linarith
  have hπ := pi_pos
  set β := min τ (min 1 (1 / (6 * π * (D + 1)))) with hβ
  have hβ0 : 0 < β := lt_min hτ (lt_min one_pos (by positivity))
  have hβ1 : β ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hβ2 : β * D ≤ 1 / (6 * π) := by
    have h : β ≤ 1 / (6 * π * (D + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc β * D ≤ 1 / (6 * π * (D + 1)) * (D + 1) :=
          mul_le_mul h (by linarith) hD0 (by positivity)
      _ = 1 / (6 * π) := by field_simp
  let κ : ℝ → ℝ := fun x => x + 1 / 3 + β * ((bump N).eval x - 1 / 1000)
  have hκ : ∀ x, κ x = (X + C (1 / 3) + C β * P).eval x := fun x => by
    simp only [κ, hP, eval_add, eval_mul, eval_C, eval_X]; ring
  refine ⟨β, κ, hβ0, hβ1, ?_, ?_, ?_⟩
  · intro x h0 h1
    have b0 := bump_nonneg N h0 h1
    have b1 := bump_le N h0 h1
    rw [abs_le]
    constructor <;> simp only [κ] <;> nlinarith
  · intro K w θ h1 h2
    have hs := (hasSum_abs_sin_mul (X + C (1 / 3) + C β * P)).2
    have hcoef : ∀ m, sinCoeff (fun u => (X + C (1 / 3) + C β * P).eval (cos (2 * u))) m
        = sinCoeff (fun u => cos (2 * u) + 1 / 3) m
          + β * sinCoeff (fun u => P.eval (cos (2 * u))) m := by
      intro m
      rw [← sinCoeff_const_mul, ← sinCoeff_add (g := fun u => cos (2 * u) + 1 / 3)
        (h := fun u => β * P.eval (cos (2 * u))) (by fun_prop)
        (continuous_const.mul
          (P.continuous.comp (by fun_prop : Continuous fun u : ℝ => cos (2 * u))))]
      simp
    have h := double_sum_nonpos hs (fun m m1 m2 => ?_) h1 h2
    · refine le_trans (le_of_eq ?_) h
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hκ, show 2 * ((θ p - θ q) / 2) = θ p - θ q by ring]
      ring
    · rw [hcoef]
      rcases sinCoeff_third_le m m1 m2 with ⟨rfl, h0⟩ | h0
      · rw [h0, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos hβ0.le hP0
      · have hm : 0 < 1 + (m : ℝ) ^ 2 := by positivity
        have a1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hD m)) hβ0.le
        have a2 : β * (D / (1 + (m : ℝ) ^ 2)) ≤ 1 / (6 * π) / (1 + (m : ℝ) ^ 2) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hβ2 hm.le
        rw [neg_div] at h0
        linarith
  · intro n B θ hB
    have h := hgain β hβ0.le (min_le_left _ _) n B θ hB
    have e : ∑ x ∈ B.offDiag, κ (cos (θ x.1 - θ x.2))
        = ∑ x ∈ B.offDiag, (cos (θ x.1 - θ x.2) + β * (bump N).eval (cos (θ x.1 - θ x.2)))
          + (1 / 3 - β / 1000) * (B.card * (B.card - 1)) := by
      have hc : ((B.offDiag.card : ℕ) : ℝ) = B.card * (B.card - 1) := by
        rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
      rw [← hc, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [κ]; ring
    rw [e]
    linarith

end PseudolineNOver3LowerBou
