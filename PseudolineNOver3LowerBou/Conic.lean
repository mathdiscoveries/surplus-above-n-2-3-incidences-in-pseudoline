/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Lines
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A conic is not a pseudoline, and touching is not crossing -/

public section

namespace PseudolineNOver3LowerBou

open Set Topology

/-! ## Sets given by homogeneous conditions -/

/-- The points whose homogeneous coordinates satisfy `G`. -/
@[expose] def cone (G : (Fin 3 → ℝ) → Prop) : Set RP2 := {p | ∃ v, Represents v p ∧ G v}

theorem mem_cone {G : (Fin 3 → ℝ) → Prop} (hG : ∀ c : ℝ, c ≠ 0 → ∀ v, G (c • v) → G v)
    {v : Fin 3 → ℝ} {p : RP2} (h : Represents v p) : p ∈ cone G ↔ G v := by
  constructor
  · rintro ⟨w, hw, h0⟩
    obtain ⟨c, hc, rfl⟩ := hw.exists_smul h
    exact hG c hc v h0
  · exact fun h0 => ⟨v, h, h0⟩

theorem isOpen_cone {G : (Fin 3 → ℝ) → Prop} (hG : ∀ c : ℝ, c ≠ 0 → ∀ v, G (c • v) → G v)
    (ho : IsOpen {v | G v}) : IsOpen (cone G) := by
  rw [← isQuotientMap_mk.isOpen_preimage]
  have : (fun v : {v : Fin 3 → ℝ // v ≠ 0} => pt v.1 v.2) ⁻¹' cone G
      = Subtype.val ⁻¹' {v | G v} := by
    ext v
    exact mem_cone hG (represents_mk v.1 v.2)
  rw [this]
  exact ho.preimage continuous_subtype_val

/-- On the conic `x² + y² = z²`. -/
@[expose] def On (v : Fin 3 → ℝ) : Prop := v 0 ^ 2 + v 1 ^ 2 = v 2 ^ 2

/-- Inside the conic. -/
@[expose] def Inside (v : Fin 3 → ℝ) : Prop := v 0 ^ 2 + v 1 ^ 2 < v 2 ^ 2

/-- Outside the conic. -/
@[expose] def Outside (v : Fin 3 → ℝ) : Prop := v 2 ^ 2 < v 0 ^ 2 + v 1 ^ 2

theorem on_smul (c : ℝ) (hc : c ≠ 0) (v : Fin 3 → ℝ) (h : On (c • v)) : On v := by
  simp only [On, Pi.smul_apply, smul_eq_mul] at h ⊢
  have : c ^ 2 * (v 0 ^ 2 + v 1 ^ 2) = c ^ 2 * v 2 ^ 2 := by linear_combination h
  exact mul_left_cancel₀ (pow_ne_zero 2 hc) this

theorem inside_smul (c : ℝ) (_ : c ≠ 0) (v : Fin 3 → ℝ) (h : Inside (c • v)) : Inside v := by
  simp only [Inside, Pi.smul_apply, smul_eq_mul] at h ⊢
  have : c ^ 2 * (v 0 ^ 2 + v 1 ^ 2) < c ^ 2 * v 2 ^ 2 := by linarith
  exact lt_of_mul_lt_mul_left this (sq_nonneg c)

theorem outside_smul (c : ℝ) (_ : c ≠ 0) (v : Fin 3 → ℝ) (h : Outside (c • v)) : Outside v := by
  simp only [Outside, Pi.smul_apply, smul_eq_mul] at h ⊢
  have : c ^ 2 * v 2 ^ 2 < c ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by linarith
  exact lt_of_mul_lt_mul_left this (sq_nonneg c)

theorem isOpen_inside : IsOpen (cone Inside) :=
  isOpen_cone inside_smul (isOpen_lt (by fun_prop) (by fun_prop))

theorem isOpen_outside : IsOpen (cone Outside) :=
  isOpen_cone outside_smul (isOpen_lt (by fun_prop) (by fun_prop))

theorem mem_inside {v : Fin 3 → ℝ} {p : RP2} (h : Represents v p) : p ∈ cone Inside ↔ Inside v :=
  mem_cone inside_smul h

theorem mem_outside {v : Fin 3 → ℝ} {p : RP2} (h : Represents v p) :
    p ∈ cone Outside ↔ Outside v :=
  mem_cone outside_smul h

theorem mem_on {v : Fin 3 → ℝ} {p : RP2} (h : Represents v p) : p ∈ cone On ↔ On v :=
  mem_cone on_smul h

theorem compl_on : (cone On)ᶜ = cone Inside ∪ cone Outside := by
  ext p
  obtain ⟨v, hv⟩ := exists_represents p
  rw [mem_compl_iff, mem_on hv, mem_union, mem_inside hv, mem_outside hv]
  exact ne_iff_lt_or_gt

theorem disjoint_inside_outside : Disjoint (cone Inside) (cone Outside) := by
  rw [disjoint_left]
  intro p h1 h2
  obtain ⟨v, hv⟩ := exists_represents p
  exact lt_asymm ((mem_inside hv).1 h1) ((mem_outside hv).1 h2)

/-! ## The conic is a simple closed curve with disconnected complement -/

private theorem circle_ne (θ : ℝ) : ![Real.cos θ, Real.sin θ, 1] ≠ 0 :=
  fun h => one_ne_zero (congrFun h 2)

theorem isSimpleClosedCurve_conic : IsSimpleClosedCurve (cone On) := by
  have hpi := Real.pi_pos
  refine ⟨fun x => pt _ (circle_ne (2 * Real.pi * x)), ?_, ?_, ?_, ?_⟩
  · refine (continuous_point ?_ _).continuousOn
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · refine (represents_mk _ (circle_ne (2 * Real.pi * 0))).unique
      ((represents_mk _ (circle_ne (2 * Real.pi * 1))).of_smul (c := 1) one_ne_zero ?_)
    ext i
    fin_cases i <;> simp
  · rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ h
    have h1 := represents_mk _ (circle_ne (2 * Real.pi * x))
    have h2 : Represents _ (pt _ (circle_ne (2 * Real.pi * x))) :=
      ⟨circle_ne (2 * Real.pi * y), h.symm⟩
    obtain ⟨c, -, hc⟩ := h1.exists_smul h2
    have e3 : 1 = c := by simpa using congrFun hc 2
    subst e3
    have e1 : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * y) := by
      simpa using congrFun hc 0
    have e2 : Real.sin (2 * Real.pi * x) = Real.sin (2 * Real.pi * y) := by
      simpa using congrFun hc 1
    have h0 : Real.cos (2 * Real.pi * x - 2 * Real.pi * y) = 1 := by
      rw [Real.cos_sub, e1, e2, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    have h3 := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 h0
    have h4 := (mul_eq_zero.1 (show 2 * Real.pi * (x - y) = 0 by linarith)).resolve_left
      (by positivity)
    linarith
  · ext p
    constructor
    · rintro ⟨x, -, rfl⟩
      refine (mem_on (represents_mk _ _)).2 ?_
      simp [On]
    · intro hp
      obtain ⟨v, hv⟩ := exists_represents p
      have h0 : v 0 ^ 2 + v 1 ^ 2 = v 2 ^ 2 := (mem_on hv).1 hp
      have hz : v 2 ≠ 0 := by
        intro h2
        rw [h2] at h0
        have h00 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        have h11 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        refine hv.ne_zero (funext fun i => ?_)
        fin_cases i <;> assumption
      have hn : ‖(⟨(v 2)⁻¹ * v 0, (v 2)⁻¹ * v 1⟩ : ℂ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_mk]
        field_simp
        linarith
      have c1 := Complex.norm_mul_cos_arg (⟨(v 2)⁻¹ * v 0, (v 2)⁻¹ * v 1⟩ : ℂ)
      have c2 := Complex.norm_mul_sin_arg (⟨(v 2)⁻¹ * v 0, (v 2)⁻¹ * v 1⟩ : ℂ)
      rw [hn, one_mul] at c1 c2
      have hle := Complex.arg_le_pi (⟨(v 2)⁻¹ * v 0, (v 2)⁻¹ * v 1⟩ : ℂ)
      have hlt := Complex.neg_pi_lt_arg (⟨(v 2)⁻¹ * v 0, (v 2)⁻¹ * v 1⟩ : ℂ)
      generalize Complex.arg (⟨(v 2)⁻¹ * v 0, (v 2)⁻¹ * v 1⟩ : ℂ) = θ at c1 c2 hle hlt
      simp only at c1 c2
      have h2pi : 0 < 2 * Real.pi := by positivity
      rcases le_or_gt 0 θ with h | h
      · refine ⟨θ / (2 * Real.pi), ⟨by positivity, (div_le_one h2pi).2 (by linarith)⟩, ?_⟩
        refine (represents_mk _ _).unique (hv.of_smul (c := (v 2)⁻¹) (inv_ne_zero hz) ?_)
        have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
        rw [e, c1, c2]
        ext i
        fin_cases i <;> simp [hz]
      · refine ⟨(θ + 2 * Real.pi) / (2 * Real.pi), ⟨div_nonneg (by linarith) h2pi.le,
          (div_le_one h2pi).2 (by linarith)⟩, ?_⟩
        refine (represents_mk _ _).unique (hv.of_smul (c := (v 2)⁻¹) (inv_ne_zero hz) ?_)
        have e : 2 * Real.pi * ((θ + 2 * Real.pi) / (2 * Real.pi)) = θ + 2 * Real.pi := by
          field_simp
        rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, c1, c2]
        ext i
        fin_cases i <;> simp [hz]

theorem not_isPseudoline_conic : ¬ IsPseudoline (cone On) := by
  rintro ⟨-, -, h⟩
  rw [compl_on] at h
  have n1 : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 2)
  have n2 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have m1 : pt _ n1 ∈ cone Inside := (mem_inside (represents_mk _ n1)).2 (by simp [Inside])
  have m2 : pt _ n2 ∈ cone Outside := (mem_outside (represents_mk _ n2)).2 (by simp [Outside])
  obtain ⟨p, -, hp⟩ := h _ _ isOpen_inside isOpen_outside subset_rfl
    ⟨_, Or.inl m1, m1⟩ ⟨_, Or.inr m2, m2⟩
  exact disjoint_left.1 disjoint_inside_outside hp.1 hp.2

/-! ## The conic and a tangent line touch without crossing -/

/-- If two half boxes miss the conic and each contains a point outside it, then the
box contains no point inside the conic. -/
theorem not_crossesAt_tangent {p : RP2} (hp : Represents ![1, 0, 1] p) :
    ¬ CrossesAt (cone On) (line (normal 0 (-1))) p := by
  rintro ⟨e, hpe, he0, h⟩
  obtain ⟨ε, hε, hbox⟩ := Metric.isOpen_iff.1 e.open_target (0, 0)
    (he0 ▸ e.map_source hpe)
  have hball : ∀ x y : ℝ, |x| < ε → |y| < ε → (x, y) ∈ e.target := fun x y hx hy =>
    hbox (by simpa [Prod.dist_eq] using ⟨hx, hy⟩)
  -- each half box consists of points outside the conic
  have key : ∀ I : Set ℝ, Convex ℝ I → (∀ x ∈ I, |x| < ε ∧ x ≠ 0) → I.Nonempty →
      e.symm '' (I ×ˢ Metric.ball 0 ε) ⊆ cone Outside := by
    intro I hI hx hne
    have hsub : I ×ˢ Metric.ball (0 : ℝ) ε ⊆ e.target := by
      rintro ⟨x, y⟩ ⟨h1, h2⟩
      exact hball x y (hx x h1).1 (by simpa using h2)
    have hpre : IsPreconnected (e.symm '' (I ×ˢ Metric.ball (0 : ℝ) ε)) :=
      (hI.isPreconnected.prod (Real.ball_eq_Ioo (0 : ℝ) ε ▸ isPreconnected_Ioo)).image _
        (e.continuousOn_symm.mono hsub)
    have hcov : e.symm '' (I ×ˢ Metric.ball (0 : ℝ) ε) ⊆ cone Outside ∪ cone Inside := by
      rintro _ ⟨x, hxI, rfl⟩
      rw [union_comm, ← compl_on, mem_compl_iff, (h _ (e.map_target (hsub hxI))).1,
        e.right_inv (hsub hxI)]
      exact (hx _ hxI.1).2
    refine hpre.subset_left_of_subset_union isOpen_outside isOpen_inside
      disjoint_inside_outside.symm hcov ?_
    obtain ⟨x, hxI⟩ := hne
    have hm : (x, (0 : ℝ)) ∈ I ×ˢ Metric.ball (0 : ℝ) ε := ⟨hxI, Metric.mem_ball_self hε⟩
    refine ⟨_, mem_image_of_mem _ hm, ?_⟩
    have hs := e.map_target (hsub hm)
    have ht := (h _ hs).2.2 (by rw [e.right_inv (hsub hm)])
    have hc : e.symm (x, 0) ∉ cone On := by
      rw [(h _ hs).1, e.right_inv (hsub hm)]
      exact (hx x hxI).2
    obtain ⟨v, hv⟩ := exists_represents (e.symm (x, 0))
    rw [mem_line hv, dot_normal] at ht
    rw [mem_on hv] at hc
    rw [mem_outside hv]
    have e0 : v 0 = v 2 := by linarith
    have h1 : v 1 ≠ 0 := fun h1 => hc (by simp [On, e0, h1])
    have := pow_pos (abs_pos.2 h1) 2
    rw [sq_abs] at this
    simp only [Outside, e0]
    linarith
  -- but there are points inside the conic close to `p`
  have hne : ∀ t : ℝ, (![1 - t, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun t h => one_ne_zero (congrFun h 2)
  have hcont : Continuous fun t : ℝ => pt _ (hne t) := by
    refine continuous_point (continuous_pi fun i => ?_) hne
    fin_cases i <;> simp <;> fun_prop
  have hp0 : pt _ (hne 0) = p := (represents_mk _ (hne 0)).unique (by simpa using hp)
  have hN : IsOpen (e.source ∩ e ⁻¹' Metric.ball (0, 0) ε) :=
    e.isOpen_inter_preimage Metric.isOpen_ball
  have hN0 : (0 : ℝ) ∈ (fun t : ℝ => pt _ (hne t)) ⁻¹' (e.source ∩ e ⁻¹' Metric.ball (0, 0) ε) := by
    have : p ∈ e.source ∩ e ⁻¹' Metric.ball (0, 0) ε := ⟨hpe, by rw [mem_preimage, he0]; exact Metric.mem_ball_self hε⟩
    rw [← hp0] at this
    exact this
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 (hN.preimage hcont) 0 hN0
  have ht : min (r / 2) 1 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨hs, hb⟩ := hrN ht
  have ht0 : 0 < min (r / 2) 1 := by positivity
  have ht1 : min (r / 2) 1 ≤ 1 := min_le_right _ _
  generalize min (r / 2) 1 = t at hs hb ht0 ht1
  simp only at hs hb
  have hin : pt _ (hne t) ∈ cone Inside := by
    rw [mem_inside (represents_mk _ _)]
    simp only [Inside, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  have hx0 : (e (pt _ (hne t))).1 ≠ 0 := by
    rw [ne_eq, ← (h _ hs).1, ← mem_compl_iff, compl_on]
    exact Or.inl hin
  rw [mem_preimage, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
    sub_zero, sub_zero] at hb
  have hout : pt _ (hne t) ∈ cone Outside := by
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · refine key (Ioo (-ε) 0) (convex_Ioo _ _) (fun x hx => ⟨abs_lt.2 ⟨hx.1, by linarith [hx.2]⟩,
        hx.2.ne⟩) ⟨-(ε / 2), by constructor <;> linarith⟩ ?_
      exact ⟨e (pt _ (hne t)), ⟨⟨(abs_lt.1 hb.1).1, hx⟩, by simpa using hb.2⟩, e.left_inv hs⟩
    · refine key (Ioo 0 ε) (convex_Ioo _ _) (fun x hx => ⟨abs_lt.2 ⟨by linarith [hx.1], hx.2⟩,
        hx.1.ne'⟩) ⟨ε / 2, by constructor <;> linarith⟩ ?_
      exact ⟨e (pt _ (hne t)), ⟨⟨hx, (abs_lt.1 hb.1).2⟩, by simpa using hb.2⟩, e.left_inv hs⟩
  exact disjoint_left.1 disjoint_inside_outside hin hout

end PseudolineNOver3LowerBou
