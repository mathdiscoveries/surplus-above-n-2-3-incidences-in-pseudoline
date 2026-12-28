/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Counting
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The straight lines `x + s y + t z = 0` are pseudolines

The lines with normal vectors `(1, i, i²)` for `i = 0, …, n - 1` form an
arrangement of `n` pseudolines in general position. -/

public section

namespace PseudolineNOver3LowerBou

open Set Topology

/-! ## Homogeneous coordinates -/

theorem Represents.ne_zero {v : Fin 3 → ℝ} {p : RP2} (h : Represents v p) : v ≠ 0 := h.1

theorem exists_represents (p : RP2) : ∃ v, Represents v p :=
  Projectivization.ind (P := fun q => ∃ v, Represents v q) (fun v hv => ⟨v, hv, rfl⟩) p

theorem Represents.exists_smul {v w : Fin 3 → ℝ} {p : RP2} (hv : Represents v p)
    (hw : Represents w p) : ∃ c : ℝ, c ≠ 0 ∧ v = c • w := by
  obtain ⟨hv, rfl⟩ := hv
  obtain ⟨hw, h⟩ := hw
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ v w hv hw).1 h.symm
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact hv (by rw [← hc, zero_smul])

theorem Represents.unique {v : Fin 3 → ℝ} {p q : RP2} (hp : Represents v p)
    (hq : Represents v q) : p = q := by
  obtain ⟨_, rfl⟩ := hp
  obtain ⟨_, rfl⟩ := hq
  rfl

/-- The point with homogeneous coordinates `v`. -/
@[expose] noncomputable def pt (v : Fin 3 → ℝ) (hv : v ≠ 0) : RP2 := Projectivization.mk ℝ v hv

theorem represents_mk (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    Represents v (pt v hv) := ⟨hv, rfl⟩

theorem Represents.of_smul {v w : Fin 3 → ℝ} {p : RP2} {c : ℝ} (hc : c ≠ 0)
    (hw : w = c • v) (h : Represents v p) : Represents w p := by
  obtain ⟨hv, rfl⟩ := h
  have hw0 : w ≠ 0 := by rw [hw]; exact smul_ne_zero hc hv
  exact ⟨hw0, (Projectivization.mk_eq_mk_iff' ℝ w v hw0 hv).2 ⟨c, hw.symm⟩⟩

theorem isQuotientMap_mk :
    IsQuotientMap (fun v : {v : Fin 3 → ℝ // v ≠ 0} => pt v.1 v.2) := by
  refine ⟨⟨rfl⟩, fun p => ?_⟩
  obtain ⟨v, hv, h⟩ := exists_represents p
  exact ⟨⟨v, hv⟩, h⟩

theorem continuous_point {X : Type*} [TopologicalSpace X] {f : X → Fin 3 → ℝ}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    Continuous fun x => pt (f x) (h0 x) :=
  isQuotientMap_mk.continuous.comp (hf.subtype_mk h0)

/-! ## The dot product and lines -/

/-- The linear form with coefficients `a`. -/
@[expose] def dot (a v : Fin 3 → ℝ) : ℝ := a 0 * v 0 + a 1 * v 1 + a 2 * v 2

theorem dot_smul (a v : Fin 3 → ℝ) (c : ℝ) : dot a (c • v) = c * dot a v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

@[fun_prop] theorem continuous_dot (a : Fin 3 → ℝ) : Continuous (dot a) := by
  unfold dot; fun_prop

/-- The projective zero set of the form with coefficients `a`. It is a line for `a ≠ 0` and
the entire plane for `a = 0`. -/
@[expose] def line (a : Fin 3 → ℝ) : Set RP2 := {p | ∃ v, Represents v p ∧ dot a v = 0}

theorem mem_line {a v : Fin 3 → ℝ} {p : RP2} (h : Represents v p) :
    p ∈ line a ↔ dot a v = 0 := by
  constructor
  · rintro ⟨w, hw, h0⟩
    obtain ⟨c, -, rfl⟩ := h.exists_smul hw
    rw [dot_smul, h0, mul_zero]
  · exact fun h0 => ⟨v, h, h0⟩

/-- The normal vector `(1, s, t)`. -/
@[expose] def normal (s t : ℝ) : Fin 3 → ℝ := ![1, s, t]

theorem dot_normal (s t : ℝ) (v : Fin 3 → ℝ) : dot (normal s t) v = v 0 + s * v 1 + t * v 2 := by
  simp [dot, normal]

private theorem trig_ne (s t θ : ℝ) :
    ![-(s * Real.cos θ + t * Real.sin θ), Real.cos θ, Real.sin θ] ≠ 0 := by
  intro h
  have h1 : Real.cos θ = 0 := by simpa using congrFun h 1
  have h2 : Real.sin θ = 0 := by simpa using congrFun h 2
  have := Real.sin_sq_add_cos_sq θ
  rw [h1, h2] at this
  norm_num at this

theorem isSimpleClosedCurve_line (s t : ℝ) : IsSimpleClosedCurve (line (normal s t)) := by
  refine ⟨fun x => pt _ (trig_ne s t (Real.pi * x)), ?_, ?_, ?_, ?_⟩
  · refine (continuous_point ?_ _).continuousOn
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · refine (represents_mk _ (trig_ne s t (Real.pi * 0))).unique
      ((represents_mk _ (trig_ne s t (Real.pi * 1))).of_smul (c := -1) (by norm_num) ?_)
    ext i
    fin_cases i <;> simp
  · rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ h
    have h1 := represents_mk _ (trig_ne s t (Real.pi * x))
    have h2 : Represents _ (pt _ (trig_ne s t (Real.pi * x))) :=
      ⟨trig_ne s t (Real.pi * y), h.symm⟩
    obtain ⟨c, -, hc⟩ := h1.exists_smul h2
    have e1 : Real.cos (Real.pi * x) = c * Real.cos (Real.pi * y) := by
      simpa using congrFun hc 1
    have e2 : Real.sin (Real.pi * x) = c * Real.sin (Real.pi * y) := by
      simpa using congrFun hc 2
    have h0 : Real.sin (Real.pi * x - Real.pi * y) = 0 := by
      rw [Real.sin_sub, e1, e2]; ring
    have hpi := Real.pi_pos
    have h3 := (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 h0
    have h4 := (mul_eq_zero.1 (show Real.pi * (x - y) = 0 by linarith)).resolve_left hpi.ne'
    linarith
  · ext p
    constructor
    · rintro ⟨x, -, rfl⟩
      refine ⟨_, represents_mk _ _, ?_⟩
      rw [dot_normal]
      simp
    · intro hp
      obtain ⟨v, hv⟩ := exists_represents p
      have h0 := (mem_line hv).1 hp
      rw [dot_normal] at h0
      have hz : (⟨v 1, v 2⟩ : ℂ) ≠ 0 := by
        intro h
        have h1 : v 1 = 0 := congrArg Complex.re h
        have h2 : v 2 = 0 := congrArg Complex.im h
        refine hv.ne_zero ?_
        ext i
        fin_cases i
        · simpa [h1, h2] using h0
        · exact h1
        · exact h2
      have c1 : ‖(⟨v 1, v 2⟩ : ℂ)‖ * Real.cos (Complex.arg ⟨v 1, v 2⟩) = v 1 :=
        Complex.norm_mul_cos_arg _
      have c2 : ‖(⟨v 1, v 2⟩ : ℂ)‖ * Real.sin (Complex.arg ⟨v 1, v 2⟩) = v 2 :=
        Complex.norm_mul_sin_arg _
      have hr := norm_ne_zero_iff.2 hz
      have hle : Complex.arg ⟨v 1, v 2⟩ ≤ Real.pi := Complex.arg_le_pi _
      have hlt : -Real.pi < Complex.arg ⟨v 1, v 2⟩ := Complex.neg_pi_lt_arg _
      generalize ‖(⟨v 1, v 2⟩ : ℂ)‖ = r at c1 c2 hr
      generalize Complex.arg ⟨v 1, v 2⟩ = θ at c1 c2 hle hlt
      have hpi := Real.pi_pos
      have e0 : v 0 = -(s * v 1 + t * v 2) := by linarith
      have k1 : Real.cos θ = r⁻¹ * v 1 := by rw [← c1]; field_simp
      have k2 : Real.sin θ = r⁻¹ * v 2 := by rw [← c2]; field_simp
      rcases le_or_gt 0 θ with h | h
      · refine ⟨θ / Real.pi, ⟨by positivity, (div_le_one hpi).2 hle⟩, ?_⟩
        refine (represents_mk _ _).unique (hv.of_smul (c := r⁻¹) (inv_ne_zero hr) ?_)
        have e : Real.pi * (θ / Real.pi) = θ := by field_simp
        rw [e, k1, k2]
        ext i
        fin_cases i
        · simp [e0]; ring
        · simp
        · simp
      · refine ⟨(θ + Real.pi) / Real.pi, ⟨div_nonneg (by linarith) hpi.le,
          (div_le_one hpi).2 (by linarith)⟩, ?_⟩
        refine (represents_mk _ _).unique (hv.of_smul (c := -r⁻¹)
          (neg_ne_zero.2 (inv_ne_zero hr)) ?_)
        have e : Real.pi * ((θ + Real.pi) / Real.pi) = θ + Real.pi := by field_simp
        rw [e, Real.cos_add_pi, Real.sin_add_pi, k1, k2]
        ext i
        fin_cases i
        · simp [e0]; ring
        · simp
        · simp

theorem isConnected_compl_line {a : Fin 3 → ℝ} (ha : 0 < dot a a) : IsConnected (line a)ᶜ := by
  have hconv : Convex ℝ {v | 0 < dot a v} := by
    intro v hv w hw x y hx hy hxy
    have e : dot a (x • v + y • w) = x * dot a v + y * dot a w := by
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [mem_ofPred_eq] at hv hw ⊢
    rw [e]
    rcases hx.eq_or_lt with rfl | hx
    · have : y = 1 := by linarith
      subst this; linarith
    · have := mul_pos hx hv
      have := mul_nonneg hy hw.le
      linarith
  have : ConnectedSpace {v | 0 < dot a v} :=
    isConnected_iff_connectedSpace.1 (hconv.isConnected ⟨a, ha⟩)
  have h0 : ∀ v : {v | 0 < dot a v}, v.1 ≠ 0 := by
    rintro ⟨v, hv⟩ h
    simp only at h
    subst h
    simp [dot] at hv
  have hr := isConnected_range (continuous_point (f := fun v : {v | 0 < dot a v} => v.1)
    continuous_subtype_val h0)
  convert hr using 1
  ext p
  obtain ⟨v, hv⟩ := exists_represents p
  rw [mem_compl_iff, mem_line hv]
  constructor
  · intro h
    rcases lt_or_gt_of_ne h with h | h
    · have h' : 0 < dot a ((-1 : ℝ) • v) := by rw [dot_smul]; linarith
      exact ⟨⟨_, h'⟩, (represents_mk _ _).unique (hv.of_smul (by norm_num) rfl)⟩
    · exact ⟨⟨v, h⟩, (represents_mk _ _).unique hv⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨c, hc, rfl⟩ := hv.exists_smul (represents_mk _ (h0 w))
    rw [dot_smul]
    exact mul_ne_zero hc (ne_of_gt w.2)

theorem isPseudoline_line (s t : ℝ) : IsPseudoline (line (normal s t)) := by
  refine ⟨isSimpleClosedCurve_line s t, isConnected_compl_line ?_⟩
  rw [dot_normal]
  have h0 : normal s t 0 = 1 := rfl
  have h1 : normal s t 1 = s := rfl
  have h2 : normal s t 2 = t := rfl
  rw [h0, h1, h2]
  nlinarith [mul_self_nonneg s, mul_self_nonneg t]

/-! ## Two lines cross -/

/-- The cross product. -/
@[expose] def cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem dot_self_pos {a : Fin 3 → ℝ} (ha : a ≠ 0) : 0 < dot a a := by
  have h : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  obtain ⟨i, hi⟩ := h
  have h1 := mul_self_pos.2 hi
  have := mul_self_nonneg (a 0)
  have := mul_self_nonneg (a 1)
  have := mul_self_nonneg (a 2)
  unfold dot
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 <;> linarith

/-- A vector with prescribed values of the three linear forms `a`, `b`, `cross a b`, up to
the factor `dot c c`, where `c = cross a b`. -/
@[expose] def solve (a b : Fin 3 → ℝ) (x y z : ℝ) : Fin 3 → ℝ :=
  x • cross b (cross a b) + y • cross (cross a b) a + z • cross a b

theorem dot_solve_left (a b : Fin 3 → ℝ) (x y z : ℝ) :
    dot a (solve a b x y z) = x * dot (cross a b) (cross a b) := by
  simp [solve, dot, cross]; ring

theorem dot_solve_right (a b : Fin 3 → ℝ) (x y z : ℝ) :
    dot b (solve a b x y z) = y * dot (cross a b) (cross a b) := by
  simp [solve, dot, cross]; ring

theorem dot_solve_cross (a b : Fin 3 → ℝ) (x y z : ℝ) :
    dot (cross a b) (solve a b x y z) = z * dot (cross a b) (cross a b) := by
  simp [solve, dot, cross]; ring

theorem solve_dot (a b v : Fin 3 → ℝ) :
    solve a b (dot a v) (dot b v) (dot (cross a b) v) = dot (cross a b) (cross a b) • v := by
  ext i
  fin_cases i <;> simp [solve, dot, cross] <;> ring

theorem solve_div (a b : Fin 3 → ℝ) (x y : ℝ) {z : ℝ} (hz : z ≠ 0) :
    solve a b (x / z) (y / z) 1 = z⁻¹ • solve a b x y z := by
  ext i
  simp only [solve, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem solve_ne_zero {a b : Fin 3 → ℝ} (hc : cross a b ≠ 0) (x y : ℝ) :
    solve a b x y 1 ≠ 0 := by
  intro h
  have h1 := dot_solve_cross a b x y 1
  have h2 := dot_self_pos hc
  have h3 : dot (cross a b) 0 = 0 := by simp [dot]
  rw [h, h3] at h1
  linarith

/-- A chosen vector of homogeneous coordinates. -/
@[expose] noncomputable def rep (p : RP2) : Fin 3 → ℝ := (exists_represents p).choose

theorem represents_rep (p : RP2) : Represents (rep p) p := (exists_represents p).choose_spec

/-- The affine chart in which two lines are the coordinate axes. -/
@[expose] noncomputable def chart (a b : Fin 3 → ℝ) (p : RP2) : ℝ × ℝ :=
  (dot a (rep p) / dot (cross a b) (rep p), dot b (rep p) / dot (cross a b) (rep p))

theorem chart_eq (a b : Fin 3 → ℝ) {v : Fin 3 → ℝ} {p : RP2} (h : Represents v p) :
    chart a b p = (dot a v / dot (cross a b) v, dot b v / dot (cross a b) v) := by
  obtain ⟨c, hc, e⟩ := (represents_rep p).exists_smul h
  simp only [chart, e, dot_smul, mul_div_mul_left _ _ hc]

theorem isOpen_compl_line (a : Fin 3 → ℝ) : IsOpen (line a)ᶜ := by
  rw [← isQuotientMap_mk.isOpen_preimage]
  have : (fun v : {v : Fin 3 → ℝ // v ≠ 0} => pt v.1 v.2) ⁻¹' (line a)ᶜ
      = {v | dot a v.1 ≠ 0} := by
    ext v
    simp only [mem_preimage, mem_compl_iff, mem_line (represents_mk v.1 v.2), mem_ofPred_eq,
      ne_eq]
  rw [this]
  exact isOpen_ne_fun ((continuous_dot a).comp continuous_subtype_val) continuous_const

/-- The affine chart as an open partial homeomorphism onto the plane. -/
@[expose] noncomputable def chartHomeo (a b : Fin 3 → ℝ) (hc : cross a b ≠ 0) :
    OpenPartialHomeomorph RP2 (ℝ × ℝ) where
  toFun := chart a b
  invFun x := pt _ (solve_ne_zero hc x.1 x.2)
  source := (line (cross a b))ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' x _ := by
    rw [mem_compl_iff, mem_line (represents_mk _ _), dot_solve_cross, one_mul]
    exact (dot_self_pos hc).ne'
  left_inv' p hp := by
    have hv := represents_rep p
    have h0 : dot (cross a b) (rep p) ≠ 0 := fun h => hp ((mem_line hv).2 h)
    refine (represents_mk _ _).unique
      (hv.of_smul (mul_ne_zero (inv_ne_zero h0) (dot_self_pos hc).ne') ?_)
    simp only [chart]
    rw [solve_div a b _ _ h0, solve_dot, smul_smul]
  right_inv' x _ := by
    have h := (dot_self_pos hc).ne'
    rw [chart_eq a b (represents_mk _ _), dot_solve_left, dot_solve_right, dot_solve_cross,
      one_mul, mul_div_cancel_right₀ _ h, mul_div_cancel_right₀ _ h]
  open_source := isOpen_compl_line _
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine (isQuotientMap_mk.continuousOn_isOpen_iff (isOpen_compl_line _)).2 ?_
    have e : ∀ v : {v : Fin 3 → ℝ // v ≠ 0},
        (chart a b ∘ fun v : {v : Fin 3 → ℝ // v ≠ 0} => pt v.1 v.2) v =
        (dot a v.1 / dot (cross a b) v.1, dot b v.1 / dot (cross a b) v.1) :=
      fun v => chart_eq a b (represents_mk v.1 v.2)
    refine ContinuousOn.congr ?_ fun v _ => e v
    have h0 : ∀ v ∈ (fun v : {v : Fin 3 → ℝ // v ≠ 0} =>
        pt v.1 v.2) ⁻¹' (line (cross a b))ᶜ,
        dot (cross a b) v.1 ≠ 0 := fun v hv h => hv ((mem_line (represents_mk v.1 v.2)).2 h)
    have hd : ∀ (u : Fin 3 → ℝ) (S : Set {v : Fin 3 → ℝ // v ≠ 0}),
        ContinuousOn (fun v : {v : Fin 3 → ℝ // v ≠ 0} => dot u v.1) S :=
      fun u _ => ((continuous_dot u).comp continuous_subtype_val).continuousOn
    exact ((hd a _).div (hd _ _) h0).prodMk ((hd b _).div (hd _ _) h0)
  continuousOn_invFun := by
    refine (continuous_point ?_ _).continuousOn
    unfold solve
    fun_prop

theorem chartHomeo_apply (a b : Fin 3 → ℝ) (hc : cross a b ≠ 0) (p : RP2) :
    chartHomeo a b hc p = chart a b p := rfl

theorem chartHomeo_source (a b : Fin 3 → ℝ) (hc : cross a b ≠ 0) :
    (chartHomeo a b hc).source = (line (cross a b))ᶜ := rfl

theorem dot_cross_left (a b : Fin 3 → ℝ) : dot a (cross a b) = 0 := by
  simp [dot, cross]; ring

theorem dot_cross_right (a b : Fin 3 → ℝ) : dot b (cross a b) = 0 := by
  simp [dot, cross]; ring

theorem lines_cross {a b : Fin 3 → ℝ} (hc : cross a b ≠ 0) :
    CrossesAt (line a) (line b) (pt _ hc) := by
  have h := represents_mk _ hc
  refine ⟨chartHomeo a b hc, ?_, ?_, fun q hq => ?_⟩
  · rw [chartHomeo_source, mem_compl_iff, mem_line h]
    exact (dot_self_pos hc).ne'
  · rw [chartHomeo_apply, chart_eq a b h, dot_cross_left, dot_cross_right, zero_div]
  · obtain ⟨v, hv⟩ := exists_represents q
    rw [chartHomeo_source, mem_compl_iff, mem_line hv] at hq
    rw [chartHomeo_apply, chart_eq a b hv, mem_line hv, mem_line hv]
    simp [hq]

theorem lines_inter {a b : Fin 3 → ℝ} (hc : cross a b ≠ 0) :
    line a ∩ line b = {pt _ hc} := by
  ext p
  obtain ⟨v, hv⟩ := exists_represents p
  rw [mem_inter_iff, mem_line hv, mem_line hv, mem_singleton_iff]
  constructor
  · rintro ⟨ha, hb⟩
    have e := solve_dot a b v
    rw [ha, hb] at e
    have hD := (dot_self_pos hc).ne'
    have e' : dot (cross a b) v • cross a b = dot (cross a b) (cross a b) • v := by
      rw [← e]; simp [solve]
    have h0 : dot (cross a b) v ≠ 0 := by
      intro h
      rw [h, zero_smul] at e'
      exact (smul_ne_zero hD hv.ne_zero) e'.symm
    refine (hv.of_smul (c := (dot (cross a b) v)⁻¹ * dot (cross a b) (cross a b))
      (mul_ne_zero (inv_ne_zero h0) hD) ?_).unique (represents_mk _ hc)
    rw [← smul_smul, ← e', smul_smul, inv_mul_cancel₀ h0, one_smul]
  · rintro rfl
    obtain ⟨c, -, rfl⟩ := hv.exists_smul (represents_mk _ hc)
    rw [dot_smul, dot_smul, dot_cross_left, dot_cross_right, mul_zero]
    exact ⟨rfl, rfl⟩

/-! ## Lines in general position -/

theorem cross_normal {s t s' t' : ℝ} (h : s ≠ s') : cross (normal s t) (normal s' t') ≠ 0 := by
  intro h0
  have h1 : 1 * s' - s * 1 = 0 := congrFun h0 2
  exact h (by linarith)

theorem line_normal_ne {s t s' t' : ℝ} (h : s ≠ s') : line (normal s t) ≠ line (normal s' t') := by
  intro e
  have h1 := lines_inter (cross_normal (t := t) (t' := t') h)
  rw [e, inter_self] at h1
  -- the line would be a single point, but it has two points
  have n1 : (![-s', 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have n2 : (![-t', 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 2)
  have m1 : pt _ n1 ∈ line (normal s' t') :=
    (mem_line (represents_mk _ n1)).2 (by rw [dot_normal]; simp)
  have m2 : pt _ n2 ∈ line (normal s' t') :=
    (mem_line (represents_mk _ n2)).2 (by rw [dot_normal]; simp)
  rw [h1, mem_singleton_iff] at m1 m2
  have m := represents_mk _ n1
  rw [m1, ← m2] at m
  obtain ⟨c, -, hc⟩ := m.exists_smul (represents_mk _ n2)
  have := congrFun hc 1
  simp at this

theorem fin_cast_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) : (i : ℝ) ≠ j :=
  fun e => h (Fin.ext (Nat.cast_injective e))

/-- The lines `x + sᵢ y + tᵢ z = 0` for distinct slopes `sᵢ`. -/
@[expose] noncomputable def linesOf {n : ℕ} (s t : Fin n → ℝ) (hs : Function.Injective s) :
    PseudolineArrangement n where
  curve i := line (normal (s i) (t i))
  isPseudoline i := isPseudoline_line _ _
  distinct := fun i j h => by
    by_contra hij
    exact line_normal_ne (hs.ne hij) h
  crossing i j hij :=
    ⟨_, lines_inter (cross_normal (hs.ne hij)), lines_cross (cross_normal (hs.ne hij))⟩

theorem fin_cast_injective (n : ℕ) : Function.Injective fun i : Fin n => (i : ℝ) :=
  fun i j h => by
    by_contra hij
    exact fin_cast_ne hij h

/-- The lines `x + i y + i² z = 0` for `i = 0, …, n - 1`. -/
@[expose] noncomputable def genericLines (n : ℕ) : PseudolineArrangement n :=
  linesOf (fun i => (i : ℝ)) (fun i => (i : ℝ) ^ 2) (fin_cast_injective n)

/-- The lines `x + i y = 0` for `i = 0, …, n - 1`. -/
@[expose] noncomputable def pencilLines (n : ℕ) : PseudolineArrangement n :=
  linesOf (fun i => (i : ℝ)) (fun _ => 0) (fin_cast_injective n)

/-- No three of the generic lines pass through one point. -/
theorem genericLines_no_three {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {p : RP2} (hi : p ∈ (genericLines n).curve i) (hj : p ∈ (genericLines n).curve j)
    (hk : p ∈ (genericLines n).curve k) : False := by
  obtain ⟨v, hv⟩ := exists_represents p
  simp only [genericLines, linesOf] at hi hj hk
  rw [mem_line hv, dot_normal] at hi hj hk
  have nij := sub_ne_zero.2 (fin_cast_ne hij)
  have nik := sub_ne_zero.2 (fin_cast_ne hik)
  have njk := sub_ne_zero.2 (fin_cast_ne hjk)
  have e1 : v 1 + ((i : ℝ) + j) * v 2 = 0 :=
    (mul_eq_zero.1 (show ((i : ℝ) - j) * (v 1 + ((i : ℝ) + j) * v 2) = 0 by
      linear_combination hi - hj)).resolve_left nij
  have e2 : v 1 + ((i : ℝ) + k) * v 2 = 0 :=
    (mul_eq_zero.1 (show ((i : ℝ) - k) * (v 1 + ((i : ℝ) + k) * v 2) = 0 by
      linear_combination hi - hk)).resolve_left nik
  have h2 : v 2 = 0 :=
    (mul_eq_zero.1 (show ((j : ℝ) - k) * v 2 = 0 by
      linear_combination e1 - e2)).resolve_left njk
  have h1 : v 1 = 0 := by simpa [h2] using e1
  have h0 : v 0 = 0 := by simpa [h1, h2] using hi
  refine hv.ne_zero (funext fun i => ?_)
  fin_cases i <;> assumption

theorem genericLines_mult_le (n : ℕ) (p : RP2) : (genericLines n).mult p ≤ 2 := by
  classical
  rw [mult_eq_card]
  by_contra h
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.1 (not_le.1 h)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
  exact genericLines_no_three hij hik hjk hi hj hk

theorem two_le_mult {n : ℕ} (A : PseudolineArrangement n) {p : RP2} (hp : p ∈ A.vertices) :
    2 ≤ A.mult p := by
  classical
  obtain ⟨i, j, hij, hi, hj⟩ := hp
  rw [mult_eq_card]
  exact Finset.one_lt_card.2 ⟨i, by simpa using hi, j, by simpa using hj, hij⟩

theorem genericLines_mult {n : ℕ} {p : RP2} (hp : p ∈ (genericLines n).vertices) :
    (genericLines n).mult p = 2 :=
  le_antisymm (genericLines_mult_le n p) (two_le_mult _ hp)

theorem genericLines_not_pencil {n : ℕ} (hn : 3 ≤ n) : ¬ (genericLines n).IsPencil := by
  rintro ⟨p, hp⟩
  exact genericLines_no_three (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (k := ⟨2, by omega⟩)
    (by simp) (by simp) (by simp) (hp _) (hp _) (hp _)

theorem genericLines_maxMult_le (n : ℕ) : (genericLines n).maxMult ≤ 2 := by
  refine csSup_le' ?_
  rintro _ ⟨p, -, rfl⟩
  exact genericLines_mult_le n p

theorem genericLines_incidences (n : ℕ) : (genericLines n).incidences = n * (n - 1) := by
  rw [← sum_mult_mul_pred (genericLines n)]
  unfold PseudolineArrangement.incidences
  refine finsum_mem_congr rfl fun p hp => ?_
  rw [genericLines_mult hp]

theorem genericLines_vertsOn {n : ℕ} (l : Fin n) : (genericLines n).vertsOn l = n - 1 := by
  classical
  -- the other lines correspond to the vertices on `l`
  have hv := vertices_finite (genericLines n)
  choose f hf _ using (genericLines n).crossing
  have hm : ∀ j (h : l ≠ j), f l j h ∈ (genericLines n).curve l ∧
      f l j h ∈ (genericLines n).curve j := fun j h => by
    rw [← mem_inter_iff, hf l j h]; exact mem_singleton _
  have hc : (Finset.univ.erase l).card = ((genericLines n).vertices ∩
      (genericLines n).curve l).ncard := by
    rw [← ncard_coe_finset]
    refine ncard_congr (fun j hj => f l j (Finset.ne_of_mem_erase hj).symm) ?_ ?_ ?_
    · intro j hj
      have h := (Finset.ne_of_mem_erase hj).symm
      exact ⟨⟨l, j, h, hm j h⟩, (hm j h).1⟩
    · intro j k hj hk e
      by_contra hjk
      have h1 := (Finset.ne_of_mem_erase hj).symm
      have h2 := (Finset.ne_of_mem_erase hk).symm
      have h3 := (hm k h2).2
      rw [← e] at h3
      exact genericLines_no_three h1 h2 hjk (hm j h1).1 (hm j h1).2 h3
    · rintro p ⟨⟨i, j, hij, hi, hj⟩, hl⟩
      obtain ⟨k, hk, hp⟩ : ∃ k, l ≠ k ∧ p ∈ (genericLines n).curve k := by
        by_cases h : l = i
        · exact ⟨j, h ▸ hij, hj⟩
        · exact ⟨i, h, hi⟩
      refine ⟨k, by simpa using hk.symm, ?_⟩
      have : p ∈ (genericLines n).curve l ∩ (genericLines n).curve k := ⟨hl, hp⟩
      rw [hf l k hk] at this
      exact (mem_singleton_iff.1 this).symm
  rw [PseudolineArrangement.vertsOn, ← hc, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-! ## A pencil -/

private theorem origin_ne : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 2)

theorem origin_mem_pencilLines {n : ℕ} (i : Fin n) {p : RP2} (hp : Represents ![0, 0, 1] p) :
    p ∈ (pencilLines n).curve i := by
  refine (mem_line hp).2 ((dot_normal _ _ _).trans ?_)
  simp

theorem pencilLines_isPencil (n : ℕ) : (pencilLines n).IsPencil :=
  ⟨pt _ origin_ne, fun i => origin_mem_pencilLines i (represents_mk _ origin_ne)⟩

theorem pencilLines_mult {n : ℕ} {p : RP2} (hp : Represents ![0, 0, 1] p) :
    (pencilLines n).mult p = n := by
  classical
  rw [mult_eq_card, Finset.filter_true_of_mem fun i _ => origin_mem_pencilLines i hp,
    Finset.card_univ, Fintype.card_fin]

theorem pencilLines_vertices {n : ℕ} (hn : 2 ≤ n) {p : RP2} (hp : Represents ![0, 0, 1] p) :
    (pencilLines n).vertices = {p} := by
  ext q
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    obtain ⟨r, hr, -⟩ := (pencilLines n).crossing i j hij
    have h1 : q ∈ (pencilLines n).curve i ∩ (pencilLines n).curve j := ⟨hi, hj⟩
    have h2 : p ∈ (pencilLines n).curve i ∩ (pencilLines n).curve j :=
      ⟨origin_mem_pencilLines i hp, origin_mem_pencilLines j hp⟩
    rw [hr, mem_singleton_iff] at h1 h2
    rw [h1, h2]
  · rintro rfl
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, origin_mem_pencilLines _ hp,
      origin_mem_pencilLines _ hp⟩

theorem pencilLines_incidences {n : ℕ} (hn : 2 ≤ n) : (pencilLines n).incidences = n := by
  have hp := represents_mk _ origin_ne
  rw [PseudolineArrangement.incidences, pencilLines_vertices hn hp, finsum_mem_singleton,
    pencilLines_mult hp]

theorem pencilLines_maxMult {n : ℕ} (hn : 2 ≤ n) : (pencilLines n).maxMult = n := by
  have hp := represents_mk _ origin_ne
  rw [PseudolineArrangement.maxMult, pencilLines_vertices hn hp, image_singleton, csSup_singleton,
    pencilLines_mult hp]

theorem arrangement_ext {n : ℕ} {A B : PseudolineArrangement n} (h : ∀ i, A.curve i = B.curve i) :
    A = B := by
  cases A; cases B
  congr
  exact funext h

end PseudolineNOver3LowerBou
