/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Crosscut
public import PseudolineNOver3LowerBou.Tame
public import Schoenflies.BoundaryContinuity2
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-! # Straightening one curve at a star of lines (`PlaneOneStep`), and step 4

Near the origin a curve `K` that crosses each of finitely many straight lines there is a pair
of branches, one in an open sector `S` cut out by the lines and one in `-S`. Inside the convex
domains `S ∩ ball 0 r` and `-S ∩ ball 0 r` the first-exit arcs of the two branches are crosscuts;
replacing them by a segment and a bent segment (`exists_homeomorph_crosscut_prod`) straightens
`K` at the origin and moves no point of the lines or outside the ball.

With `lineAtInfinity_of_oneStep` this proves `LineAtInfinityTheorem`. -/

open Set Topology Bornology Filter Metric unitInterval
open Schoenflies

namespace PseudolineNOver3LowerBou

/-! ## Convex domains are Jordan domains -/

theorem frontier_openSquare : frontier (Plane.openSquare 0 1) = modelCurve := by
  rw [← inside_modelCurve]
  exact (jordan_curve_theorem isJordanCurve_modelCurve).frontier_inside

/-- The frontier of a nonempty open bounded convex set of the plane is a Jordan curve, and the
set is its interior domain. -/
theorem convex_jordan {E : Set Plane} (hEo : IsOpen E) (hEc : Convex ℝ E) (hEb : IsBounded E)
    (hEn : E.Nonempty) : IsJordanCurve (frontier E) ∧ inside (frontier E) = E := by
  have hS := jordan_curve_theorem isJordanCurve_modelCurve
  have hsq : IsOpen (Plane.openSquare 0 1) := Plane.isOpen_openSquare 0 1
  have hne : (Plane.openSquare 0 1).Nonempty := inside_modelCurve ▸ hS.isConnected_inside.nonempty
  have hb : IsBounded (Plane.openSquare 0 1) := inside_modelCurve ▸ hS.isBounded_inside
  obtain ⟨e, he₁, -, he₃⟩ := exists_homeomorph_image_eq (Plane.convex_openSquare 0 1)
    (by rw [hsq.interior_eq]; exact hne) (NormedSpace.isVonNBounded_of_isBounded ℝ hb)
    hEc (by rw [hEo.interior_eq]; exact hEn) (NormedSpace.isVonNBounded_of_isBounded ℝ hEb)
  rw [hsq.interior_eq, hEo.interior_eq] at he₁
  rw [frontier_openSquare] at he₃
  rw [← he₃]
  exact ⟨isJordanCurve_image isJordanCurve_modelCurve e,
    by rw [← image_inside isJordanCurve_modelCurve e, inside_modelCurve, he₁]⟩

/-! ## From `ℝ × ℝ` to the plane of the port -/

/-- The coordinate identification of `ℝ × ℝ` with the Euclidean plane. -/
noncomputable def toPlane : (ℝ × ℝ) ≃L[ℝ] Plane :=
  ((LinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).toContinuousLinearEquiv

theorem toPlane_image_segment (a b : ℝ × ℝ) :
    toPlane '' segment ℝ a b = segment ℝ (toPlane a) (toPlane b) := by
  ext w
  constructor
  · rintro ⟨z, ⟨s, t, hs, ht, hst, rfl⟩, rfl⟩
    exact ⟨s, t, hs, ht, hst, by simp only [map_add, map_smul]⟩
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨s • a + t • b, ⟨s, t, hs, ht, hst, rfl⟩, by simp only [map_add, map_smul]⟩

theorem isArcBetween_toPlane {c : ℝ → ℝ × ℝ} {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hc : ContinuousOn c (Icc 0 t₁)) (hi : InjOn c (Icc 0 t₁)) :
    IsArcBetween (toPlane '' (c '' Icc 0 t₁)) (toPlane (c 0)) (toPlane (c t₁)) := by
  have hmaps : MapsTo (fun s : ℝ => t₁ * s) I (Icc 0 t₁) := fun s hs =>
    ⟨mul_nonneg ht₁.le hs.1, by nlinarith [hs.2]⟩
  have himg : (fun s : ℝ => t₁ * s) '' I = Icc 0 t₁ := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩; exact hmaps hs
    · intro ht
      exact ⟨t / t₁, ⟨div_nonneg ht.1 ht₁.le, (div_le_one ht₁).2 ht.2⟩, by field_simp⟩
  refine ⟨fun s => toPlane (c (t₁ * s)), toPlane.continuous.comp_continuousOn
    (hc.comp (by fun_prop) hmaps), ?_, ?_, by simp, by simp⟩
  · intro s hs s' hs' h
    exact mul_left_cancel₀ ht₁.ne' (hi (hmaps hs) (hmaps hs') (toPlane.injective h))
  · rw [← himg]
    simp only [image_image]

/-- **Replacing a crosscut of a convex domain of `ℝ × ℝ`.** -/
theorem exists_homeomorph_crosscut_prod {D A B : Set (ℝ × ℝ)} {p q : ℝ × ℝ} (hDo : IsOpen D)
    (hDc : Convex ℝ D) (hDb : IsBounded D) (hDn : D.Nonempty) (hp : p ∈ frontier D)
    (hq : q ∈ frontier D) (hpq : p ≠ q)
    (hA : IsArcBetween (toPlane '' A) (toPlane p) (toPlane q))
    (hB : IsArcBetween (toPlane '' B) (toPlane p) (toPlane q)) (hAin : A \ {p, q} ⊆ D)
    (hBin : B \ {p, q} ⊆ D) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ z, z ∉ D → h z = z) ∧ h '' A = B := by
  set T : (ℝ × ℝ) ≃ₜ Plane := toPlane.toHomeomorph with hT
  have hTe : ⇑T = ⇑toPlane := rfl
  have hEo : IsOpen (toPlane '' D) := hTe ▸ T.isOpenMap D hDo
  have hEc : Convex ℝ (toPlane '' D) := hDc.linear_image toPlane.toLinearEquiv.toLinearMap
  have hEb : IsBounded (toPlane '' D) :=
    (toPlane : (ℝ × ℝ) →L[ℝ] Plane).lipschitzWith.isBounded_image hDb
  have hfr : frontier (toPlane '' D) = toPlane '' frontier D := by
    rw [← hTe, T.image_frontier]
  obtain ⟨hC, hin⟩ := convex_jordan hEo hEc hEb (hDn.image _)
  have hsub : ∀ {X : Set (ℝ × ℝ)}, X \ {p, q} ⊆ D →
      toPlane '' X \ {toPlane p, toPlane q} ⊆ inside (frontier (toPlane '' D)) := by
    intro X hX
    rw [hin]
    rintro _ ⟨⟨a, ha, rfl⟩, hna⟩
    have h1 : a ≠ p := fun h => hna (by simp [h])
    have h2 : a ≠ q := fun h => hna (by simp [h])
    exact mem_image_of_mem _ (hX ⟨ha, by simp [h1, h2]⟩)
  obtain ⟨h, hfix, himg⟩ := exists_homeomorph_crosscut hC
    (by rw [hfr]; exact mem_image_of_mem _ hp) (by rw [hfr]; exact mem_image_of_mem _ hq)
    (toPlane.injective.ne hpq) hA hB (hsub hAin) (hsub hBin)
  refine ⟨T.trans (h.trans T.symm), fun z hz => ?_, ?_⟩
  · show T.symm (h (T z)) = z
    rw [hfix (T z) (by rw [hin, hTe]; exact fun h' => hz (toPlane.injective.mem_set_image.1 h')),
      T.symm_apply_apply]
  · rw [show ⇑(T.trans (h.trans T.symm)) = T.symm ∘ h ∘ T from rfl, image_comp, image_comp,
      hTe, himg, ← hTe]
    exact T.symm_image_image B

/-! ## Lines through the origin -/

/-- `crL d z` is the planar cross product. For `d ≠ 0` its zero set is the line `ℝ d`.
For `d = 0` it vanishes everywhere. -/
noncomputable def crL (d : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  d.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - d.2 • ContinuousLinearMap.fst ℝ ℝ ℝ

theorem crL_apply (d z : ℝ × ℝ) : crL d z = d.1 * z.2 - d.2 * z.1 := by
  simp [crL]

theorem mem_dirLine_iff {d z : ℝ × ℝ} (hd : d ≠ 0) : z ∈ dirLine d ↔ crL d z = 0 := by
  rw [crL_apply]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro h
    by_cases h1 : d.1 = 0
    · have h2 : d.2 ≠ 0 := fun h2 => hd (Prod.ext h1 h2)
      have hz1 : z.1 = 0 := by
        have : d.2 * z.1 = 0 := by rw [h1] at h; linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' h2
        · exact h'
      refine ⟨z.2 / d.2, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst, smul_eq_mul]
        rw [h1, mul_zero]
        exact hz1
      · simp only [Prod.smul_snd, smul_eq_mul]
        field_simp
    · refine ⟨z.1 / d.1, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst, smul_eq_mul]
        field_simp
      · simp only [Prod.smul_snd, smul_eq_mul]
        field_simp
        linarith

theorem pos_of_isPreconnected {α : Type*} [TopologicalSpace α] {S : Set α} {f : α → ℝ}
    (hS : IsPreconnected S) (hf : ContinuousOn f S) (hne : ∀ x ∈ S, f x ≠ 0) {x₀ x : α}
    (hx₀ : x₀ ∈ S) (h₀ : 0 < f x₀) (hx : x ∈ S) : 0 < f x := by
  by_contra h
  obtain ⟨y, hy, hy0⟩ := (hS.image f hf).Icc_subset (mem_image_of_mem f hx)
    (mem_image_of_mem f hx₀) ⟨not_lt.1 h, h₀.le⟩
  exact hne y hy hy0

theorem neg_of_isPreconnected {α : Type*} [TopologicalSpace α] {S : Set α} {f : α → ℝ}
    (hS : IsPreconnected S) (hf : ContinuousOn f S) (hne : ∀ x ∈ S, f x ≠ 0) {x₀ x : α}
    (hx₀ : x₀ ∈ S) (h₀ : f x₀ < 0) (hx : x ∈ S) : f x < 0 := by
  have := pos_of_isPreconnected (f := fun x => -f x) hS hf.neg (fun x hx => neg_ne_zero.2
    (hne x hx)) hx₀ (neg_pos.2 h₀) hx
  exact neg_pos.1 this

theorem mem_segment_zero {p z : ℝ × ℝ} :
    z ∈ segment ℝ 0 p ↔ ∃ a ∈ Icc (0 : ℝ) 1, a • p = z := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨b, ⟨hb, by linarith⟩, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨1 - a, a, by linarith [ha.2], ha.1, by ring, by simp⟩

theorem le_of_mem_segment {φ : (ℝ × ℝ) →L[ℝ] ℝ} {m p z : ℝ × ℝ} (hmp : φ m ≤ φ p)
    (hz : z ∈ segment ℝ m p) : φ m ≤ φ z := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  obtain rfl : a = 1 - b := by linarith
  simp only [map_add, map_smul, smul_eq_mul]
  nlinarith [mul_nonneg hb (sub_nonneg.2 hmp)]

/-- Two segments `[0, m]` and `[m, p]` meet only at `m` when a linear functional increases
along both. -/
theorem segment_meet {φ : (ℝ × ℝ) →L[ℝ] ℝ} {m p : ℝ × ℝ} (hm : 0 < φ m) (hp : φ m < φ p) :
    ∀ z ∈ segment ℝ 0 m, z ∈ segment ℝ m p → z = m := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩ ⟨a', b', ha', hb', hab', hz⟩
  have h1 := congrArg φ hz
  simp only [map_add, map_smul, smul_eq_mul, map_zero, mul_zero, zero_add] at h1
  have hprod : a * φ m = 0 := by
    nlinarith [mul_nonneg ha hm.le, mul_nonneg hb' (sub_nonneg.2 hp.le)]
  have ha0 : a = 0 := by
    rcases mul_eq_zero.1 hprod with h | h
    · exact h
    · linarith
  have hb1 : b = 1 := by linarith
  simp [ha0, hb1]

/-- A crossing chart at the origin puts points of `K` on both sides of the line, as close to the
origin as wanted. -/
theorem exists_neg_of_chart {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {K L : Set (ℝ × ℝ)}
    {d : ℝ × ℝ} {ρ c : ℝ} (hρ : 0 < ρ) (hd : d ≠ 0)
    (hL : L ∩ ball 0 ρ = dirLine d ∩ ball 0 ρ) (he : IsPlaneCrossChart e K L 0) (hc : c ≠ 0)
    {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 0) : ∃ z ∈ K ∩ V, c * crL d z < 0 := by
  obtain ⟨he0, he00, hchart⟩ := he
  have ht0 : ((0 : ℝ), (0 : ℝ)) ∈ e.target := he00 ▸ e.map_source he0
  have hs0 : e.symm (0, 0) = 0 := by rw [← he00]; exact e.left_inv he0
  have hN : e.target ∩ e.symm ⁻¹' (V ∩ ball 0 ρ) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    refine inter_mem (e.open_target.mem_nhds ht0) ?_
    apply e.continuousAt_symm ht0
    rw [hs0]
    exact inter_mem hV (ball_mem_nhds 0 hρ)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  set g : ℝ × ℝ → ℝ := fun z => c * crL d z with hg
  have hgcont : Continuous g := continuous_const.mul (crL d).continuous
  have hzero : ∀ z, g z = 0 ↔ z ∈ dirLine d := by
    intro z
    rw [mem_dirLine_iff hd]
    simp only [hg, mul_eq_zero, hc, false_or]
  have hne : ∀ w ∈ ball ((0 : ℝ), (0 : ℝ)) ε, w.2 ≠ 0 → g (e.symm w) ≠ 0 := by
    intro w hw hw2 h
    have hwN := hεN hw
    have hs : e.symm w ∈ e.source := e.map_target hwN.1
    have hl : e.symm w ∈ dirLine d ∩ ball 0 ρ := ⟨(hzero _).1 h, hwN.2.2⟩
    rw [← hL] at hl
    have := ((hchart _ hs).2).1 hl.1
    rw [e.right_inv hwN.1] at this
    exact hw2 this
  have hcont : ContinuousOn (fun w => g (e.symm w)) (ball ((0 : ℝ), (0 : ℝ)) ε) :=
    hgcont.comp_continuousOn (e.continuousOn_symm.mono fun w hw => (hεN hw).1)
  have hmem : ∀ y : ℝ, |y| < ε → ((0 : ℝ), y) ∈ ball ((0 : ℝ), (0 : ℝ)) ε := by
    intro y hy
    simp [Prod.dist_eq, hy]
  have hKmem : ∀ y : ℝ, |y| < ε → e.symm (0, y) ∈ K ∩ V := by
    intro y hy
    have hwN := hεN (hmem y hy)
    refine ⟨?_, hwN.2.1⟩
    have hs : e.symm (0, y) ∈ e.source := e.map_target hwN.1
    exact ((hchart _ hs).1).2 (by simp [e.right_inv hwN.1])
  by_contra H
  have H' : ∀ z ∈ K ∩ V, 0 ≤ g z := fun z hz => not_lt.1 fun h => H ⟨z, hz, h⟩
  have hε2 : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
  have hε2' : |-(ε / 2)| < ε := by rwa [abs_neg]
  have hupper : ∀ w ∈ ball ((0 : ℝ), (0 : ℝ)) ε, 0 < w.2 → 0 < g (e.symm w) := by
    intro w hw hw2
    refine pos_of_isPreconnected (S := ball ((0 : ℝ), (0 : ℝ)) ε ∩ {w | 0 < w.2})
      (((convex_ball _ _).inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)).isPreconnected)
      (hcont.mono inter_subset_left) (fun x hx => hne x hx.1 hx.2.ne')
      (x₀ := ((0 : ℝ), ε / 2)) ⟨hmem _ hε2, half_pos hε⟩ ?_ ⟨hw, hw2⟩
    exact lt_of_le_of_ne (H' _ (hKmem _ hε2))
      (Ne.symm (hne _ (hmem _ hε2) (half_pos hε).ne'))
  have hlower : ∀ w ∈ ball ((0 : ℝ), (0 : ℝ)) ε, w.2 < 0 → 0 < g (e.symm w) := by
    intro w hw hw2
    refine pos_of_isPreconnected (S := ball ((0 : ℝ), (0 : ℝ)) ε ∩ {w | w.2 < 0})
      (((convex_ball _ _).inter (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)).isPreconnected)
      (hcont.mono inter_subset_left) (fun x hx => hne x hx.1 hx.2.ne)
      (x₀ := ((0 : ℝ), -(ε / 2))) ⟨hmem _ hε2', show -(ε / 2) < 0 by linarith⟩ ?_ ⟨hw, hw2⟩
    exact lt_of_le_of_ne (H' _ (hKmem _ hε2'))
      (Ne.symm (hne _ (hmem _ hε2') (by linarith)))
  have hnonneg : ∀ w ∈ ball ((0 : ℝ), (0 : ℝ)) ε, 0 ≤ g (e.symm w) := by
    intro w hw
    rcases lt_trichotomy w.2 0 with h | h | h
    · exact (hlower w hw h).le
    · have hwN := hεN hw
      have hs := e.map_target hwN.1
      have hL' : e.symm w ∈ L := ((hchart _ hs).2).2 (by rw [e.right_inv hwN.1]; exact h)
      have hl : e.symm w ∈ L ∩ ball 0 ρ := ⟨hL', hwN.2.2⟩
      rw [hL] at hl
      exact ((hzero _).2 hl.1).ge
    · exact (hupper w hw h).le
  have hM : e.source ∩ e ⁻¹' ball ((0 : ℝ), (0 : ℝ)) ε ∈ 𝓝 (0 : ℝ × ℝ) :=
    inter_mem (e.open_source.mem_nhds he0)
      (e.continuousAt he0 (by rw [he00]; exact ball_mem_nhds _ hε))
  obtain ⟨η, hη, hηM⟩ := Metric.mem_nhds_iff.1 hM
  set w₀ : ℝ × ℝ := (c * d.2, -(c * d.1)) with hw₀
  have hd2 : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    by_contra h
    apply hd
    have h1 : d.1 ^ 2 = 0 := by linarith [sq_nonneg d.1, sq_nonneg d.2]
    have h2 : d.2 ^ 2 = 0 := by linarith [sq_nonneg d.1, sq_nonneg d.2]
    exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h1) (pow_eq_zero_iff two_ne_zero |>.1 h2)
  have hgw₀ : g w₀ < 0 := by
    have : g w₀ = -(c ^ 2 * (d.1 ^ 2 + d.2 ^ 2)) := by
      simp only [hg, hw₀, crL_apply]
      ring
    rw [this]
    have : 0 < c ^ 2 := by positivity
    nlinarith
  set s : ℝ := η / (2 * (‖w₀‖ + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hz₀ : s • w₀ ∈ ball (0 : ℝ × ℝ) η := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le, hs, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg w₀]
  have hzM := hηM hz₀
  have h1 : 0 ≤ g (s • w₀) := by
    have := hnonneg _ hzM.2
    rwa [e.left_inv hzM.1] at this
  have h2 : g (s • w₀) = s * g w₀ := by
    simp only [hg, map_smul, smul_eq_mul]
    ring
  rw [h2] at h1
  nlinarith

/-- The first time a path leaves an open set. -/
theorem exists_first_exit {c : ℝ → ℝ × ℝ} {D : Set (ℝ × ℝ)} {s₀ τ : ℝ} (hD : IsOpen D)
    (hs₀ : 0 < s₀) (hc : ContinuousOn c (Icc 0 τ)) (hin : ∀ t ∈ Ioc 0 s₀, c t ∈ D)
    (hs₀τ : s₀ ≤ τ) (hout : c τ ∉ D) :
    ∃ t₁ ∈ Ioc 0 τ, c t₁ ∉ D ∧ c t₁ ∈ closure D ∧ ∀ t ∈ Ioo 0 t₁, c t ∈ D := by
  set Z := Icc s₀ τ ∩ c ⁻¹' Dᶜ with hZ
  have hZc : IsClosed Z :=
    (hc.mono (Icc_subset_Icc hs₀.le le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc
      hD.isClosed_compl
  have hZn : Z.Nonempty := ⟨τ, ⟨hs₀τ, le_rfl⟩, hout⟩
  have hZb : BddBelow Z := ⟨s₀, fun t ht => ht.1.1⟩
  have hmem := hZc.csInf_mem hZn hZb
  set t₁ := sInf Z
  have ht₁ : 0 < t₁ := lt_of_lt_of_le hs₀ hmem.1.1
  have hin' : ∀ t ∈ Ioo 0 t₁, c t ∈ D := by
    intro t ht
    by_cases h : t ≤ s₀
    · exact hin t ⟨ht.1, h⟩
    · by_contra h'
      have : t₁ ≤ t := csInf_le hZb ⟨⟨(not_le.1 h).le, ht.2.le.trans hmem.1.2⟩, h'⟩
      linarith [ht.2]
  refine ⟨t₁, ⟨ht₁, hmem.1.2⟩, hmem.2, ?_, hin'⟩
  have hcw : ContinuousWithinAt c (Iio t₁) t₁ :=
    (hc t₁ ⟨ht₁.le, hmem.1.2⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT ht₁) fun t ht => ⟨ht.1.le, ht.2.le.trans hmem.1.2⟩)
  exact mem_closure_of_tendsto hcw.tendsto
    (mem_of_superset (Ioo_mem_nhdsLT ht₁) fun t ht => hin' t ht)

/-! ## The one-step straightening -/

set_option maxHeartbeats 4000000 in
/-- **`PlaneOneStep` holds.** -/
theorem planeOneStep : PlaneOneStep := by
  intro ι _ _ d L K ρ hρ hd hL hK hKL hch
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨e, he0, he00, hchart⟩ := hch i₀
  -- the curve `K` near the origin, through the chart at `i₀`
  have ht0 : ((0 : ℝ), (0 : ℝ)) ∈ e.target := he00 ▸ e.map_source he0
  have hs0 : e.symm (0, 0) = 0 := by rw [← he00]; exact e.left_inv he0
  have hN : e.target ∩ e.symm ⁻¹' ball 0 ρ ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    inter_mem (e.open_target.mem_nhds ht0)
      (e.continuousAt_symm ht0 (by rw [hs0]; exact ball_mem_nhds 0 hρ))
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 hN
  set γ : ℝ → ℝ × ℝ := fun t => e.symm (0, t) with hγ
  have hmemδ : ∀ t : ℝ, |t| < δ → ((0 : ℝ), t) ∈ ball ((0 : ℝ), (0 : ℝ)) δ := fun t ht => by
    simp [Prod.dist_eq, ht]
  have htgt : ∀ t : ℝ, |t| < δ → ((0 : ℝ), t) ∈ e.target := fun t ht => (hδN (hmemδ t ht)).1
  have hγsrc : ∀ t : ℝ, |t| < δ → γ t ∈ e.source := fun t ht => e.map_target (htgt t ht)
  have heγ : ∀ t : ℝ, |t| < δ → e (γ t) = (0, t) := fun t ht => e.right_inv (htgt t ht)
  have hγK : ∀ t : ℝ, |t| < δ → γ t ∈ K := fun t ht =>
    ((hchart _ (hγsrc t ht)).1).2 (by rw [heγ t ht])
  have hγρ : ∀ t : ℝ, |t| < δ → γ t ∈ ball 0 ρ := fun t ht => (hδN (hmemδ t ht)).2
  have hγ0 : γ 0 = 0 := hs0
  have hγinj : ∀ s t : ℝ, |s| < δ → |t| < δ → γ s = γ t → s = t := by
    intro s t hs ht h
    have := heγ s hs
    rw [h, heγ t ht] at this
    exact (Prod.mk.inj this).2.symm
  have h0δ : |(0 : ℝ)| < δ := by simpa using hδ
  have hγne : ∀ t : ℝ, |t| < δ → t ≠ 0 → γ t ≠ 0 := fun t ht ht0 h =>
    ht0 (hγinj t 0 ht h0δ (h.trans hγ0.symm))
  have hγcont : ContinuousOn γ (Ioo (-δ) δ) :=
    e.continuousOn_symm.comp (Continuous.continuousOn (by fun_prop))
      fun t ht => htgt t (abs_lt.2 ⟨ht.1, ht.2⟩)
  have hγline : ∀ j t, |t| < δ → t ≠ 0 → crL (d j) (γ t) ≠ 0 := by
    intro j t ht ht0 h
    have hl : γ t ∈ dirLine (d j) ∩ ball 0 ρ := ⟨(mem_dirLine_iff (hd j)).2 h, hγρ t ht⟩
    rw [← hL j] at hl
    have : γ t ∈ K ∩ L j := ⟨hγK t ht, hl.1⟩
    rw [hKL j] at this
    exact hγne t ht ht0 this
  -- the side of each line that the branch `t > 0` lies on
  set g : ι → (ℝ × ℝ) →L[ℝ] ℝ := fun j => crL (d j) (γ (δ / 2)) • crL (d j) with hg
  have hgapp : ∀ j z, g j z = crL (d j) (γ (δ / 2)) * crL (d j) z := fun j z => by simp [hg]
  have hhalf : |δ / 2| < δ := by rw [abs_of_pos (half_pos hδ)]; linarith
  have hc : ∀ j, crL (d j) (γ (δ / 2)) ≠ 0 := fun j => hγline j _ hhalf (half_pos hδ).ne'
  have hgpos : ∀ j t, 0 < t → t < δ → 0 < g j (γ t) := by
    intro j t ht htδ
    refine pos_of_isPreconnected (S := Ioo 0 δ) (f := fun t => g j (γ t)) isPreconnected_Ioo
      ((g j).continuous.comp_continuousOn (hγcont.mono (Ioo_subset_Ioo (by linarith) le_rfl)))
      (fun s hs => ?_) (x₀ := δ / 2) ⟨half_pos hδ, by linarith⟩ ?_ ⟨ht, htδ⟩
    · rw [hgapp]
      exact mul_ne_zero (hc j) (hγline j s (abs_lt.2 ⟨by linarith [hs.1], hs.2⟩) hs.1.ne')
    · show 0 < g j (γ (δ / 2))
      rw [hgapp]
      exact mul_self_pos.2 (hc j)
  have hW₀ : e.source ∩ e ⁻¹' ball ((0 : ℝ), (0 : ℝ)) δ ∈ 𝓝 (0 : ℝ × ℝ) :=
    inter_mem (e.open_source.mem_nhds he0)
      (e.continuousAt he0 (by rw [he00]; exact ball_mem_nhds _ hδ))
  have hγof : ∀ z ∈ K, z ∈ e.source → γ (e z).2 = z := by
    intro z hz hzs
    have h1 : (e z).1 = 0 := ((hchart z hzs).1).1 hz
    have : ((0 : ℝ), (e z).2) = e z := Prod.ext h1.symm rfl
    show e.symm (0, (e z).2) = z
    rw [this, e.left_inv hzs]
  have hW₀K : ∀ z ∈ K, z ∈ e.source ∩ e ⁻¹' ball ((0 : ℝ), (0 : ℝ)) δ →
      ∃ t, |t| < δ ∧ γ t = z := by
    intro z hz hzW
    refine ⟨(e z).2, ?_, hγof z hz hzW.1⟩
    have := hzW.2
    simp only [mem_preimage, mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] at this
    exact this.2
  have hgneg : ∀ j t, -δ < t → t < 0 → g j (γ t) < 0 := by
    intro j t ht htδ
    obtain ⟨ej, hej⟩ := hch j
    obtain ⟨z, ⟨hzK, hzW⟩, hz⟩ := exists_neg_of_chart hρ (hd j) (hL j) hej (hc j) hW₀
    rw [← hgapp] at hz
    obtain ⟨s, hs, rfl⟩ := hW₀K z hzK hzW
    have hs0 : s < 0 := by
      rcases lt_trichotomy s 0 with h | h | h
      · exact h
      · subst h
        rw [hγ0, map_zero] at hz
        exact absurd hz (lt_irrefl 0)
      · exact absurd hz (not_lt.2 (hgpos j s h (abs_lt.1 hs).2).le)
    refine neg_of_isPreconnected (S := Ioo (-δ) 0) (f := fun t => g j (γ t)) isPreconnected_Ioo
      ((g j).continuous.comp_continuousOn (hγcont.mono (Ioo_subset_Ioo le_rfl (by linarith))))
      (fun s hs => ?_) (x₀ := s) ⟨(abs_lt.1 hs).1, hs0⟩ hz ⟨ht, htδ⟩
    rw [hgapp]
    exact mul_ne_zero (hc j) (hγline j s (abs_lt.2 ⟨hs.1, by linarith [hs.2]⟩) hs.2.ne)
  -- the radius of the two domains
  have hhalf' : |-(δ / 2)| < δ := by rwa [abs_neg]
  have hn₁ : 0 < ‖γ (δ / 2)‖ := norm_pos_iff.2 (hγne _ hhalf (half_pos hδ).ne')
  have hn₂ : 0 < ‖γ (-(δ / 2))‖ := norm_pos_iff.2 (hγne _ hhalf' (by linarith))
  set m₀ := min ρ (min ‖γ (δ / 2)‖ ‖γ (-(δ / 2))‖) with hm₀
  have hm₀0 : 0 < m₀ := lt_min hρ (lt_min hn₁ hn₂)
  have hm₀ρ : m₀ ≤ ρ := min_le_left _ _
  have hm₀₁ : m₀ ≤ ‖γ (δ / 2)‖ := (min_le_right _ _).trans (min_le_left _ _)
  have hm₀₂ : m₀ ≤ ‖γ (-(δ / 2))‖ := (min_le_right _ _).trans (min_le_right _ _)
  set r := m₀ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrρ : r < ρ := by linarith
  set Dp : Set (ℝ × ℝ) := (⋂ j, {z | 0 < g j z}) ∩ ball 0 r with hDp
  set Dm : Set (ℝ × ℝ) := (⋂ j, {z | g j z < 0}) ∩ ball 0 r with hDm
  have hmemDp : ∀ z, z ∈ Dp ↔ (∀ j, 0 < g j z) ∧ ‖z‖ < r := fun z => by
    simp only [hDp, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_ball_zero_iff]
  have hmemDm : ∀ z, z ∈ Dm ↔ (∀ j, g j z < 0) ∧ ‖z‖ < r := fun z => by
    simp only [hDm, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_ball_zero_iff]
  have hDpo : IsOpen Dp :=
    (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (g j).continuous).inter
      isOpen_ball
  have hDmo : IsOpen Dm :=
    (isOpen_iInter_of_finite fun j => isOpen_lt (g j).continuous continuous_const).inter
      isOpen_ball
  have hDpc : Convex ℝ Dp :=
    (convex_iInter fun j => convex_halfSpace_gt (g j).toLinearMap.isLinear 0).inter
      (convex_ball 0 r)
  have hDmc : Convex ℝ Dm :=
    (convex_iInter fun j => convex_halfSpace_lt (g j).toLinearMap.isLinear 0).inter
      (convex_ball 0 r)
  have hDpb : IsBounded Dp := isBounded_ball.subset inter_subset_right
  have hDmb : IsBounded Dm := isBounded_ball.subset inter_subset_right
  have h0Dp : (0 : ℝ × ℝ) ∉ Dp := fun h => by
    have := ((hmemDp 0).1 h).1 i₀
    rw [map_zero] at this
    exact lt_irrefl 0 this
  have h0Dm : (0 : ℝ × ℝ) ∉ Dm := fun h => by
    have := ((hmemDm 0).1 h).1 i₀
    rw [map_zero] at this
    exact lt_irrefl 0 this
  -- the first-exit arcs
  obtain ⟨s₁, hs₁, hs₁r⟩ : ∃ s₁ > 0, ∀ t : ℝ, |t| < s₁ → ‖γ t‖ < r := by
    have hγc0 : Tendsto γ (𝓝 0) (𝓝 0) :=
      hγ0 ▸ (hγcont.continuousAt (Ioo_mem_nhds (by linarith) hδ)).tendsto
    obtain ⟨s₁, hs₁, h⟩ := Metric.mem_nhds_iff.1 (hγc0 (ball_mem_nhds 0 hr0))
    refine ⟨s₁, hs₁, fun t ht => ?_⟩
    have := h (show t ∈ ball (0 : ℝ) s₁ by simpa [Real.dist_eq] using ht)
    simpa using this
  set s₀ := min (s₁ / 2) (δ / 4) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hs₀₁ : s₀ < s₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs₀δ : s₀ ≤ δ / 4 := min_le_right _ _
  have hmaps : ∀ t ∈ Icc (0 : ℝ) (δ / 2), t ∈ Ioo (-δ) δ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨t₁, ⟨ht₁0, ht₁τ⟩, hp₁out, hp₁cl, hin₁⟩ := exists_first_exit (c := γ) (D := Dp)
    (s₀ := s₀) (τ := δ / 2) hDpo hs₀0 (hγcont.mono hmaps)
    (fun t ht => (hmemDp _).2 ⟨fun j => hgpos j t ht.1 (by linarith [ht.2]),
      hs₁r t (by rw [abs_of_pos ht.1]; linarith [ht.2])⟩) (by linarith)
    (fun h => absurd ((hmemDp _).1 h).2 (not_lt.2 (by linarith)))
  have hcneg : ContinuousOn (fun t => γ (-t)) (Icc 0 (δ / 2)) :=
    hγcont.comp continuous_neg.continuousOn fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨t₂, ⟨ht₂0, ht₂τ⟩, hp₂out, hp₂cl, hin₂⟩ := exists_first_exit
    (c := fun t => γ (-t)) (D := Dm) (s₀ := s₀) (τ := δ / 2) hDmo hs₀0 hcneg
    (fun t ht => (hmemDm _).2 ⟨fun j => hgneg j (-t) (by linarith [ht.2]) (by linarith [ht.1]),
      hs₁r (-t) (by rw [abs_neg, abs_of_pos ht.1]; linarith [ht.2])⟩) (by linarith)
    (fun h => absurd ((hmemDm _).1 h).2 (not_lt.2 (by linarith)))
  have ht₁δ : |t₁| < δ := by rw [abs_of_pos ht₁0]; linarith
  have ht₂δ : |-t₂| < δ := by rw [abs_neg, abs_of_pos ht₂0]; linarith
  have hp₁0 : γ t₁ ≠ 0 := hγne t₁ ht₁δ ht₁0.ne'
  have hp₂0 : γ (-t₂) ≠ 0 := hγne (-t₂) ht₂δ (by linarith)
  have hgp₁ : ∀ j, 0 < g j (γ t₁) := fun j => hgpos j t₁ ht₁0 (by linarith)
  have hgp₂ : ∀ j, g j (γ (-t₂)) < 0 := fun j => hgneg j (-t₂) (by linarith) (by linarith)
  have hnorm_cl : ∀ {z : ℝ × ℝ} {X : Set (ℝ × ℝ)}, X ⊆ ball 0 r → z ∈ closure X → ‖z‖ ≤ r :=
    fun hX hz => mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall (closure_mono hX hz))
  have hnp₁ : ‖γ t₁‖ ≤ r := hnorm_cl inter_subset_right hp₁cl
  have hnp₂ : ‖γ (-t₂)‖ ≤ r := hnorm_cl inter_subset_right hp₂cl
  have hnp₁0 : 0 < ‖γ t₁‖ := norm_pos_iff.2 hp₁0
  -- the arcs and their straight replacements
  set A₁ := γ '' Icc 0 t₁ with hA₁
  set A₂ := (fun t => γ (-t)) '' Icc 0 t₂ with hA₂
  have hA₁K : A₁ ⊆ K := by
    rintro _ ⟨t, ht, rfl⟩
    exact hγK t (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
  have hA₂K : A₂ ⊆ K := by
    rintro _ ⟨t, ht, rfl⟩
    exact hγK (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; linarith [ht.2])
  have hA₁arc : IsArcBetween (toPlane '' A₁) (toPlane 0) (toPlane (γ t₁)) := by
    have := isArcBetween_toPlane ht₁0 (hγcont.mono fun t ht => hmaps t ⟨ht.1, ht.2.trans ht₁τ⟩)
      (fun s hs t ht h => hγinj s t (by rw [abs_of_nonneg hs.1]; linarith [hs.2])
        (by rw [abs_of_nonneg ht.1]; linarith [ht.2]) h)
    rwa [hγ0] at this
  have hA₂arc : IsArcBetween (toPlane '' A₂) (toPlane 0) (toPlane (γ (-t₂))) := by
    have := isArcBetween_toPlane ht₂0 (hcneg.mono fun t ht => ⟨ht.1, ht.2.trans ht₂τ⟩)
      (fun s hs t ht h => neg_inj.1 (hγinj (-s) (-t)
        (by rw [abs_neg, abs_of_nonneg hs.1]; linarith [hs.2])
        (by rw [abs_neg, abs_of_nonneg ht.1]; linarith [ht.2]) h))
    simp only [neg_zero, hγ0] at this
    exact this
  have hA₁in : A₁ \ {0, γ t₁} ⊆ Dp := by
    rintro _ ⟨⟨t, ht, rfl⟩, hz⟩
    have h1 : t ≠ 0 := fun h => hz (by simp [h, hγ0])
    have h2 : t ≠ t₁ := fun h => hz (by simp [h])
    exact hin₁ t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
  have hA₂in : A₂ \ {0, γ (-t₂)} ⊆ Dm := by
    rintro _ ⟨⟨t, ht, rfl⟩, hz⟩
    have h1 : t ≠ 0 := fun h => hz (by simp [h, hγ0])
    have h2 : t ≠ t₂ := fun h => hz (by simp [h])
    exact hin₂ t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
  -- the bend point `m` of the second replacement
  set φ : (ℝ × ℝ) →L[ℝ] ℝ := -g i₀ with hφ
  set a := g i₀ (γ t₁) with ha
  set b := -g i₀ (γ (-t₂)) with hb
  have ha0 : 0 < a := hgp₁ i₀
  have hb0 : 0 < b := by simp only [hb]; linarith [hgp₂ i₀]
  set s₂ := min (1 / 2) (b / (2 * a)) with hs₂
  have hs₂0 : 0 < s₂ := lt_min (by norm_num) (by positivity)
  have hs₂1 : s₂ ≤ 1 / 2 := min_le_left _ _
  have hs₂a : s₂ * a < b := by
    have : s₂ * a ≤ b / (2 * a) * a := mul_le_mul_of_nonneg_right (min_le_right _ _) ha0.le
    have h' : b / (2 * a) * a = b / 2 := by field_simp
    linarith
  set m : ℝ × ℝ := -(s₂ • γ t₁) with hm
  have hφm : φ m = s₂ * a := by simp [hφ, hm, ha, map_neg, map_smul]
  have hφp₂ : φ (γ (-t₂)) = b := by simp [hφ, hb]
  have hgm : ∀ j, g j m < 0 := fun j => by
    simp only [hm, map_neg, map_smul, smul_eq_mul]
    nlinarith [hgp₁ j]
  have hnm : ‖m‖ = s₂ * ‖γ t₁‖ := by
    rw [hm, norm_neg, norm_smul, Real.norm_of_nonneg hs₂0.le]
  have hm0 : m ≠ 0 := fun h => by
    have := hφm; rw [h, map_zero] at this; nlinarith
  have hmp₂ : m ≠ γ (-t₂) := fun h => by
    have := hφm; rw [h, hφp₂] at this; linarith
  set B₁ := segment ℝ 0 (γ t₁) with hB₁
  set B₂ := segment ℝ 0 m ∪ segment ℝ m (γ (-t₂)) with hB₂
  have hB₁arc : IsArcBetween (toPlane '' B₁) (toPlane 0) (toPlane (γ t₁)) := by
    rw [hB₁, toPlane_image_segment]
    exact isArcBetween_segment (toPlane.injective.ne (Ne.symm hp₁0))
  have hmeet : ∀ z ∈ segment ℝ 0 m, z ∈ segment ℝ m (γ (-t₂)) → z = m :=
    segment_meet (φ := φ) (by rw [hφm]; positivity) (by rw [hφm, hφp₂]; exact hs₂a)
  have hB₂arc : IsArcBetween (toPlane '' B₂) (toPlane 0) (toPlane (γ (-t₂))) := by
    rw [hB₂, image_union, toPlane_image_segment, toPlane_image_segment]
    refine IsArcBetween.concatenate (isArcBetween_segment (toPlane.injective.ne (Ne.symm hm0)))
      (isArcBetween_segment (toPlane.injective.ne hmp₂)) ?_
    intro z hz hz'
    rw [← toPlane_image_segment] at hz hz'
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨w', hw', hww⟩ := hz'
    rw [toPlane.injective hww] at hw'
    rw [hmeet w hw hw']
  have hsmulDp : ∀ c ∈ Ioo (0 : ℝ) 1, c • γ t₁ ∈ Dp := fun c hc =>
    (hmemDp _).2 ⟨fun j => by rw [map_smul, smul_eq_mul]; exact mul_pos hc.1 (hgp₁ j), by
      rw [norm_smul, Real.norm_of_nonneg hc.1.le]
      calc c * ‖γ t₁‖ < 1 * ‖γ t₁‖ := mul_lt_mul_of_pos_right hc.2 hnp₁0
        _ ≤ r := by linarith⟩
  have hX : s₂ * ‖γ t₁‖ ≤ 1 / 2 * r := mul_le_mul hs₂1 hnp₁ (norm_nonneg _) (by norm_num)
  have hsmulDm : ∀ c ∈ Ioc (0 : ℝ) 1, c • m ∈ Dm := fun c hc =>
    (hmemDm _).2 ⟨fun j => by
      rw [map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg hc.1 (hgm j), by
      rw [norm_smul, Real.norm_of_nonneg hc.1.le, hnm]
      calc c * (s₂ * ‖γ t₁‖) ≤ s₂ * ‖γ t₁‖ := mul_le_of_le_one_left (by positivity) hc.2
        _ < r := by linarith⟩
  have hB₁in : B₁ \ {0, γ t₁} ⊆ Dp := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨c, hc, rfl⟩ := mem_segment_zero.1 hz
    have h1 : c ≠ 0 := fun h => hz' (by simp [h])
    have h2 : c ≠ 1 := fun h => hz' (by simp [h])
    exact hsmulDp c ⟨lt_of_le_of_ne hc.1 (Ne.symm h1), lt_of_le_of_ne hc.2 h2⟩
  have hB₂in : B₂ \ {0, γ (-t₂)} ⊆ Dm := by
    rintro z ⟨hz | hz, hz'⟩
    · obtain ⟨c, hc, rfl⟩ := mem_segment_zero.1 hz
      have h1 : c ≠ 0 := fun h => hz' (by simp [h])
      exact hsmulDm c ⟨lt_of_le_of_ne hc.1 (Ne.symm h1), hc.2⟩
    · obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
      have hu0 : u ≠ 0 := fun h => hz' (by
        have hv1 : v = 1 := by linarith
        simp [h, hv1])
      have hu0' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      refine (hmemDm _).2 ⟨fun j => ?_, ?_⟩
      · simp only [map_add, map_smul, smul_eq_mul]
        nlinarith [hgm j, hgp₂ j, mul_neg_of_pos_of_neg hu0' (hgm j)]
      · calc ‖u • m + v • γ (-t₂)‖ ≤ ‖u • m‖ + ‖v • γ (-t₂)‖ := norm_add_le _ _
          _ = u * ‖m‖ + v * ‖γ (-t₂)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
          _ < r := by
            rw [hnm]
            obtain rfl : v = 1 - u := by linarith
            nlinarith [mul_le_mul_of_nonneg_left hX hu, mul_le_mul_of_nonneg_left hnp₂ hv,
              mul_pos hu0' hr0]
  -- the frontier points
  have hfrDp : ∀ z, z ∈ closure Dp → z ∉ Dp → z ∈ frontier Dp := fun z h1 h2 => by
    rw [hDpo.frontier_eq]; exact ⟨h1, h2⟩
  have hfrDm : ∀ z, z ∈ closure Dm → z ∉ Dm → z ∈ frontier Dm := fun z h1 h2 => by
    rw [hDmo.frontier_eq]; exact ⟨h1, h2⟩
  have hlim : ∀ v : ℝ × ℝ, Tendsto (fun c : ℝ => c • v) (𝓝[>] 0) (𝓝 0) := fun v => by
    have : Tendsto (fun c : ℝ => c • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h0frp : (0 : ℝ × ℝ) ∈ frontier Dp := hfrDp 0
    (mem_closure_of_tendsto (hlim _) (mem_of_superset (Ioo_mem_nhdsGT one_pos) hsmulDp)) h0Dp
  have h0frm : (0 : ℝ × ℝ) ∈ frontier Dm := hfrDm 0
    (mem_closure_of_tendsto (hlim m) (mem_of_superset (Ioo_mem_nhdsGT one_pos)
      fun c hc => hsmulDm c ⟨hc.1, hc.2.le⟩)) h0Dm
  -- the two crosscut replacements
  obtain ⟨h₁, hh₁fix, hh₁A⟩ := exists_homeomorph_crosscut_prod hDpo hDpc hDpb
    ⟨_, hsmulDp (1 / 2) ⟨by norm_num, by norm_num⟩⟩ h0frp (hfrDp _ hp₁cl hp₁out)
    (Ne.symm hp₁0) hA₁arc hB₁arc hA₁in hB₁in
  obtain ⟨h₂, hh₂fix, hh₂A⟩ := exists_homeomorph_crosscut_prod hDmo hDmc hDmb
    ⟨_, hsmulDm 1 ⟨one_pos, le_rfl⟩⟩ h0frm (hfrDm _ hp₂cl hp₂out)
    (Ne.symm hp₂0) hA₂arc hB₂arc hA₂in hB₂in
  set ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := h₁.trans h₂ with hψ
  have hψapp : ∀ z, ψ z = h₂ (h₁ z) := fun z => rfl
  have hψfix : ∀ z, z ∉ Dp → z ∉ Dm → ψ z = z := fun z h1 h2 => by
    rw [hψapp, hh₁fix z h1, hh₂fix z h2]
  have hψ0 : ψ 0 = 0 := hψfix 0 h0Dp h0Dm
  have hψA₁ : ψ '' A₁ = B₁ := by
    rw [show ⇑ψ = h₂ ∘ h₁ from rfl, image_comp, hh₁A]
    refine EqOn.image_eq_self fun z hz => hh₂fix z fun h => ?_
    obtain ⟨c, hc, rfl⟩ := mem_segment_zero.1 hz
    have := ((hmemDm _).1 h).1 i₀
    rw [map_smul, smul_eq_mul] at this
    nlinarith [hgp₁ i₀, hc.1]
  have hψA₂ : ψ '' A₂ = B₂ := by
    rw [show ⇑ψ = h₂ ∘ h₁ from rfl, image_comp]
    rw [EqOn.image_eq_self (f := h₁) (s := A₂) fun z hz => hh₁fix z fun h => ?_, hh₂A]
    obtain ⟨t, ht, rfl⟩ := hz
    have := ((hmemDp _).1 h).1 i₀
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · simp only [← h0, neg_zero, hγ0, map_zero] at this
      exact lt_irrefl 0 this
    · exact absurd this (not_lt.2 (hgneg i₀ (-t) (by linarith [ht.2]) (by linarith)).le)
  -- `K` near the origin is the two arcs
  set W := e.source ∩ e ⁻¹' (Ioo (-δ) δ ×ˢ Ioo (-t₂) t₁) with hW
  have hWo : IsOpen W := e.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo)
  have h0W : (0 : ℝ × ℝ) ∈ W := ⟨he0, by
    rw [mem_preimage, he00]
    exact ⟨⟨by linarith, hδ⟩, ⟨by linarith, ht₁0⟩⟩⟩
  have hKW : ∀ z ∈ K, z ∈ W → z ∈ A₁ ∪ A₂ := by
    intro z hz hzW
    have hzt := (hzW.2 : e z ∈ Ioo (-δ) δ ×ˢ Ioo (-t₂) t₁).2
    rcases le_or_gt 0 (e z).2 with h | h
    · exact Or.inl ⟨(e z).2, ⟨h, hzt.2.le⟩, hγof z hz hzW.1⟩
    · refine Or.inr ⟨-(e z).2, ⟨by linarith, by linarith [hzt.1]⟩, ?_⟩
      simp only [neg_neg]
      exact hγof z hz hzW.1
  have hψW : ψ '' W ∈ 𝓝 (0 : ℝ × ℝ) :=
    (ψ.isOpenMap W hWo).mem_nhds (hψ0 ▸ mem_image_of_mem ψ h0W)
  have hV₂ : {z | φ z < φ m} ∈ 𝓝 (0 : ℝ × ℝ) :=
    (isOpen_lt φ.continuous continuous_const).mem_nhds (by
      show φ 0 < φ m
      rw [map_zero, hφm]; positivity)
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hψW hV₂)
  refine ⟨ψ, fun z hz => hψfix z (fun h => ?_) (fun h => ?_), fun i z hz => ?_, ?_⟩
  · have := ((hmemDp z).1 h).2
    rw [← dist_zero_right] at this
    linarith
  · have := ((hmemDm z).1 h).2
    rw [← dist_zero_right] at this
    linarith
  · have hline : ∀ w, ‖w‖ < r → w ∈ L i → g i w = 0 := fun w hw hwL => by
      have hl : w ∈ L i ∩ ball 0 ρ := ⟨hwL, mem_ball_zero_iff.2 (hw.trans hrρ)⟩
      rw [hL i] at hl
      rw [hgapp, (mem_dirLine_iff (hd i)).1 hl.1, mul_zero]
    refine hψfix z (fun h => ?_) (fun h => ?_)
    · have h' := (hmemDp z).1 h
      have := h'.1 i
      rw [hline z h'.2 hz] at this
      exact lt_irrefl 0 this
    · have h' := (hmemDm z).1 h
      have := h'.1 i
      rw [hline z h'.2 hz] at this
      exact lt_irrefl 0 this
  -- the straightened curve near the origin
  refine ⟨min η (min ‖γ t₁‖ ‖m‖), lt_min hη (lt_min hnp₁0 (norm_pos_iff.2 hm0)), γ t₁, hp₁0, ?_⟩
  set ρ' := min η (min ‖γ t₁‖ ‖m‖) with hρ'
  have hρ'η : ρ' ≤ η := min_le_left _ _
  have hρ'₁ : ρ' ≤ ‖γ t₁‖ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ'₂ : ρ' ≤ ‖m‖ := (min_le_right _ _).trans (min_le_right _ _)
  ext w
  constructor
  · rintro ⟨⟨z, hzK, rfl⟩, hw⟩
    have hwη := hηsub (ball_subset_ball hρ'η hw)
    obtain ⟨z', hz'W, hz'⟩ := hwη.1
    rw [ψ.injective hz'] at hz'W
    refine ⟨?_, hw⟩
    have hψz : ψ z ∈ B₁ ∪ B₂ := by
      rcases hKW z hzK hz'W with h | h
      · exact Or.inl (hψA₁ ▸ mem_image_of_mem ψ h)
      · exact Or.inr (hψA₂ ▸ mem_image_of_mem ψ h)
    rcases hψz with h | h | h
    · obtain ⟨c, -, hc⟩ := mem_segment_zero.1 h
      exact ⟨c, hc.symm⟩
    · obtain ⟨c, -, hc⟩ := mem_segment_zero.1 h
      refine ⟨-(c * s₂), ?_⟩
      rw [← hc, hm, smul_neg, smul_smul, neg_smul]
    · exact absurd (le_of_mem_segment (by rw [hφm, hφp₂]; exact hs₂a.le) h)
        (not_le.2 hwη.2)
  · rintro ⟨⟨t, rfl⟩, hw⟩
    refine ⟨?_, hw⟩
    have hwn : |t| * ‖γ t₁‖ < ρ' := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs] at hw
      exact hw
    rcases le_or_gt 0 t with ht | ht
    · have ht1 : t ≤ 1 := by
        rw [abs_of_nonneg ht] at hwn
        nlinarith
      have : t • γ t₁ ∈ ψ '' A₁ := hψA₁ ▸ mem_segment_zero.2 ⟨t, ⟨ht, ht1⟩, rfl⟩
      exact image_mono hA₁K this
    · have hts : -t ≤ s₂ := by
        rw [abs_of_neg ht] at hwn
        nlinarith [hnm]
      have hmem : t • γ t₁ ∈ segment ℝ 0 m := mem_segment_zero.2
        ⟨-t / s₂, ⟨div_nonneg (by linarith) hs₂0.le, (div_le_one hs₂0).2 hts⟩, by
          rw [hm, smul_neg, smul_smul, ← neg_smul]
          congr 1
          field_simp⟩
      have : t • γ t₁ ∈ ψ '' A₂ := hψA₂ ▸ Or.inl hmem
      exact image_mono hA₂K this

/-- **Step 4.** Every arrangement of at least one pseudoline has a line at infinity: a pseudoline
through no vertex that meets each pseudoline of the arrangement in exactly one point and crosses
it there. -/
theorem lineAtInfinityTheorem : LineAtInfinityTheorem :=
  lineAtInfinity_of_oneStep planeOneStep

end PseudolineNOver3LowerBou
