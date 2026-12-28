/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Infinity
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Straightening the pseudolines near the vertices on the line `z = 0`

`LocalStraightening`, one of the two inputs of step 4, is reduced here to a statement about
the plane alone, `PlaneStarStraightening`: finitely many closed curves through the origin that
cross the x-axis and each other there, and meet only there, become straight lines near the
origin after a homeomorphism of the plane that keeps the x-axis and moves no point outside a
given ball (`localStraightening_of_plane`).

The reduction reads a neighbourhood of a vertex `v` on `z = 0` in the affine chart `vChart v`, in
which `z = 0` is the x-axis, `v` is the origin and straight lines are straight; carries a plane
homeomorphism with compact support back to the projective plane (`conj`); and treats the
finitely many vertices on `z = 0` one after another, each homeomorphism fixing a neighbourhood
of the other vertices. -/

public section

namespace PseudolineNOver3LowerBou

open Set Topology Metric Filter

attribute [local instance] rp2_t2Space

/-! ## The statement in the plane -/

/-- The x-axis of the plane. -/
@[expose] def xAxis : Set (ℝ × ℝ) := {z | z.2 = 0}

/-- `e` is a crossing chart of `K` and `L` at `p` in the plane: it takes `p` to the origin, `K`
to the line `x = 0` and `L` to the line `y = 0`. -/
@[expose] def IsPlaneCrossChart (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (K L : Set (ℝ × ℝ))
    (p : ℝ × ℝ) : Prop :=
  p ∈ e.source ∧ e p = (0, 0) ∧ ∀ q ∈ e.source, (q ∈ K ↔ (e q).1 = 0) ∧ (q ∈ L ↔ (e q).2 = 0)

/-- **Local straightening of a star of curves in the plane.** Finitely many closed sets through
the origin, each crossing the x-axis there and every two crossing each other there, and meeting
each other and the x-axis only at the origin, become straight lines near the origin after a
homeomorphism of the plane that keeps the x-axis, fixes the origin and moves no point at
distance at least `ε` from it. This is the remaining planar input of step 4 (Jordan–Schoenflies
on the sectors cut out of a small disc by the first-exit arcs of the curves). -/
@[expose] def PlaneStarStraightening : Prop :=
  ∀ (ι : Type) [Finite ι] (K : ι → Set (ℝ × ℝ)),
    (∀ j, IsClosed (K j)) → (∀ j, K j ∩ xAxis = {0}) → (∀ i j, i ≠ j → K i ∩ K j = {0}) →
    (∀ j, ∃ e, IsPlaneCrossChart e (K j) xAxis 0) →
    (∀ i j, i ≠ j → ∃ e, IsPlaneCrossChart e (K i) (K j) 0) →
    ∀ ε > 0, ∃ ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ z, ε ≤ dist z 0 → ψ z = z) ∧ ψ '' xAxis = xAxis ∧
      ψ 0 = 0 ∧ ∃ ρ > 0, ∀ j, ∃ d : ℝ × ℝ, d ≠ 0 ∧
        ψ '' K j ∩ ball 0 ρ = {z | ∃ t : ℝ, z = t • d} ∩ ball 0 ρ

/-! ## The affine chart at a point of `z = 0` -/

/-- The normal of the line through `v` and `[0 : 0 : 1]`. -/
@[expose] noncomputable def vNormal (v : RP2) : Fin 3 → ℝ := ![-(rep v 1), rep v 0, 0]

/-- The vector `e₃`, normal of the line `z = 0`. -/
@[expose] def e₃ : Fin 3 → ℝ := ![0, 0, 1]

theorem lineZ_eq : lineZ = line e₃ := rfl

theorem cross_vNormal {v : RP2} (hv : v ∈ lineZ) : cross (vNormal v) e₃ ≠ 0 := by
  intro h
  have hr := represents_rep v
  have h2 : rep v 2 = 0 := by
    rw [lineZ, mem_line hr] at hv; simpa [dot] using hv
  have h0 : rep v 0 = 0 := by have := congrFun h 0; simpa [cross, vNormal, e₃] using this
  have h1 : rep v 1 = 0 := by have := congrFun h 1; simpa [cross, vNormal, e₃] using this
  exact hr.ne_zero (funext fun k => by fin_cases k <;> assumption)

/-- The affine chart around a point `v` of `z = 0`: `z = 0` is the x-axis and `v` the origin. -/
@[expose] noncomputable def vChart (v : RP2) (hv : v ∈ lineZ) :
    OpenPartialHomeomorph RP2 (ℝ × ℝ) :=
  chartHomeo (vNormal v) e₃ (cross_vNormal hv)

namespace vChart

variable {v : RP2} (hv : v ∈ lineZ)

theorem target : (vChart v hv).target = univ := rfl

theorem mem_source : v ∈ (vChart v hv).source := by
  have hr := represents_rep v
  have h2 : rep v 2 = 0 := by
    rw [lineZ, mem_line hr] at hv; simpa [dot] using hv
  rw [vChart, chartHomeo_source, mem_compl_iff, mem_line hr]
  intro h
  have : rep v 0 * rep v 0 + rep v 1 * rep v 1 = 0 := by
    simpa [dot, cross, vNormal, e₃, h2] using h
  have h0 : rep v 0 = 0 := by nlinarith [mul_self_nonneg (rep v 0), mul_self_nonneg (rep v 1)]
  have h1 : rep v 1 = 0 := by nlinarith [mul_self_nonneg (rep v 0), mul_self_nonneg (rep v 1)]
  exact hr.ne_zero (funext fun k => by fin_cases k <;> assumption)

theorem apply_self : vChart v hv v = 0 := by
  have hr := represents_rep v
  have h2 : rep v 2 = 0 := by
    rw [lineZ, mem_line hr] at hv; simpa [dot] using hv
  rw [vChart, chartHomeo_apply, chart_eq _ _ hr]
  simp [dot, vNormal, e₃, h2, mul_comm]

theorem symm_zero : (vChart v hv).symm 0 = v := by
  rw [← apply_self hv]; exact (vChart v hv).left_inv (mem_source hv)

theorem continuous_symm : Continuous (vChart v hv).symm :=
  continuousOn_univ.1 (by rw [← target hv]; exact (vChart v hv).continuousOn_symm)

theorem denom_ne {q : RP2} (hq : q ∈ (vChart v hv).source) :
    dot (cross (vNormal v) e₃) (rep q) ≠ 0 := fun h =>
  hq ((mem_line (represents_rep q)).2 h)

/-- On the chart, `z = 0` is the x-axis. -/
theorem mem_lineZ_iff {q : RP2} (hq : q ∈ (vChart v hv).source) :
    q ∈ lineZ ↔ (vChart v hv q).2 = 0 := by
  rw [vChart, chartHomeo_apply, chart_eq _ _ (represents_rep q), lineZ_eq,
    mem_line (represents_rep q)]
  simp only
  rw [div_eq_zero_iff, or_iff_left (denom_ne hv hq)]

theorem symm_mem_lineZ_iff (z : ℝ × ℝ) : (vChart v hv).symm z ∈ lineZ ↔ z.2 = 0 := by
  have hz : z ∈ (vChart v hv).target := by rw [target hv]; trivial
  rw [mem_lineZ_iff hv ((vChart v hv).map_target hz), (vChart v hv).right_inv hz]

theorem preimage_lineZ : (vChart v hv).symm ⁻¹' lineZ = xAxis := by
  ext z; exact symm_mem_lineZ_iff hv z

/-- The normal of the straight line through `v` in the direction `d` of the chart. -/
@[expose] noncomputable def dirNormal (v : RP2) (d : ℝ × ℝ) : Fin 3 → ℝ :=
  d.2 • vNormal v - d.1 • e₃

include hv in
theorem dirNormal_ne {d : ℝ × ℝ} (hd : d ≠ 0) : dirNormal v d ≠ 0 := by
  intro h
  have hr := represents_rep v
  have h2 : rep v 2 = 0 := by
    rw [lineZ, mem_line hr] at hv; simpa [dot] using hv
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp [dirNormal, vNormal, e₃] at e0 e1 e2
  rcases e0 with e0 | e0
  · exact hd (Prod.ext e2 e0)
  · rcases e1 with e1 | e1
    · exact hd (Prod.ext e2 e1)
    · exact hr.ne_zero (funext fun k => by fin_cases k <;> simp_all)

/-- On the chart, the straight lines through the origin are straight lines through `v`. -/
theorem mem_dir_iff {q : RP2} (hq : q ∈ (vChart v hv).source) {d : ℝ × ℝ} (hd : d ≠ 0) :
    (∃ t : ℝ, vChart v hv q = t • d) ↔ q ∈ line (dirNormal v d) := by
  set x := vChart v hv q with hx
  have hden := denom_ne hv hq
  have hxe : x = (dot (vNormal v) (rep q) / dot (cross (vNormal v) e₃) (rep q),
      dot e₃ (rep q) / dot (cross (vNormal v) e₃) (rep q)) := by
    rw [hx, vChart, chartHomeo_apply, chart_eq _ _ (represents_rep q)]
  have key : d.2 * x.1 - d.1 * x.2 =
      dot (dirNormal v d) (rep q) / dot (cross (vNormal v) e₃) (rep q) := by
    rw [hxe]; simp only [dirNormal, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [mem_line (represents_rep q), ← div_eq_zero_iff.trans (or_iff_left hden), ← key]
  constructor
  · rintro ⟨t, ht⟩
    rw [ht]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · intro h
    by_cases h1 : d.1 = 0
    · have h2 : d.2 ≠ 0 := fun h2 => hd (Prod.ext h1 h2)
      refine ⟨x.2 / d.2, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst, smul_eq_mul, h1, mul_zero]
        rw [h1, zero_mul, sub_zero] at h
        exact (mul_eq_zero.1 h).resolve_left h2
      · simp only [Prod.smul_snd, smul_eq_mul]; field_simp
    · refine ⟨x.1 / d.1, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst, smul_eq_mul]; field_simp
      · simp only [Prod.smul_snd, smul_eq_mul]; field_simp; linarith

end vChart

/-! ## Carrying a plane homeomorphism with compact support to the projective plane -/

/-- `f` read in the chart `α`, and the identity off the chart. -/
@[expose] noncomputable def glue (α : OpenPartialHomeomorph RP2 (ℝ × ℝ)) (f : ℝ × ℝ → ℝ × ℝ)
    (q : RP2) : RP2 :=
  open Classical in if q ∈ α.source then α.symm (f (α q)) else q

theorem glue_of_mem {α : OpenPartialHomeomorph RP2 (ℝ × ℝ)} {f : ℝ × ℝ → ℝ × ℝ} {q : RP2}
    (hq : q ∈ α.source) : glue α f q = α.symm (f (α q)) := by
  simp [glue, hq]

theorem glue_of_notMem {α : OpenPartialHomeomorph RP2 (ℝ × ℝ)} {f : ℝ × ℝ → ℝ × ℝ} {q : RP2}
    (hq : q ∉ α.source) : glue α f q = q := by
  simp [glue, hq]

/-- Off the image of a closed ball outside which `f` is the identity, `glue α f` is the
identity. -/
theorem glue_eq_self {α : OpenPartialHomeomorph RP2 (ℝ × ℝ)} {f : ℝ × ℝ → ℝ × ℝ} {ε : ℝ}
    (hf : ∀ z, ε ≤ dist z 0 → f z = z) {q : RP2} (hq : q ∉ α.symm '' closedBall 0 ε) :
    glue α f q = q := by
  by_cases hs : q ∈ α.source
  · rw [glue_of_mem hs]
    have : ε ≤ dist (α q) 0 := by
      by_contra h
      exact hq ⟨α q, mem_closedBall.2 (le_of_lt (not_le.1 h)), α.left_inv hs⟩
    rw [hf _ this, α.left_inv hs]
  · exact glue_of_notMem hs

theorem isClosed_symm_closedBall {α : OpenPartialHomeomorph RP2 (ℝ × ℝ)} (hα : α.target = univ)
    (ε : ℝ) : IsClosed (α.symm '' closedBall 0 ε) :=
  ((isCompact_closedBall 0 ε).image_of_continuousOn
    (α.continuousOn_symm.mono (by rw [hα]; exact subset_univ _))).isClosed

theorem continuous_glue {α : OpenPartialHomeomorph RP2 (ℝ × ℝ)} (hα : α.target = univ)
    {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f) {ε : ℝ} (hfε : ∀ z, ε ≤ dist z 0 → f z = z) :
    Continuous (glue α f) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hs : q ∈ α.source
  · have hon : ContinuousOn (fun q => α.symm (f (α q))) α.source :=
      α.continuousOn_symm.comp (hf.comp_continuousOn α.continuousOn)
        (fun q _ => by rw [hα]; trivial)
    refine ((hon q hs).continuousAt (α.open_source.mem_nhds hs)).congr ?_
    filter_upwards [α.open_source.mem_nhds hs] with q' hq'
    rw [glue_of_mem hq']
  · have hC := isClosed_symm_closedBall hα ε
    have hqC : q ∉ α.symm '' closedBall 0 ε := by
      rintro ⟨z, -, rfl⟩
      exact hs (α.map_target (by rw [hα]; trivial))
    refine continuousAt_id.congr ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hqC] with q' hq'
    exact (glue_eq_self hfε hq').symm

theorem glue_glue {α : OpenPartialHomeomorph RP2 (ℝ × ℝ)} (hα : α.target = univ)
    {f g : ℝ × ℝ → ℝ × ℝ} (hgf : ∀ z, g (f z) = z) (q : RP2) : glue α g (glue α f q) = q := by
  by_cases hs : q ∈ α.source
  · have hm : α.symm (f (α q)) ∈ α.source := α.map_target (by rw [hα]; trivial)
    rw [glue_of_mem hs, glue_of_mem hm, α.right_inv (by rw [hα]; trivial), hgf, α.left_inv hs]
  · rw [glue_of_notMem hs, glue_of_notMem hs]

/-- A plane homeomorphism that moves no point outside a ball, read in a chart onto the whole
plane, as a homeomorphism of the projective plane. -/
@[expose] noncomputable def conj (α : OpenPartialHomeomorph RP2 (ℝ × ℝ)) (hα : α.target = univ)
    (ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) {ε : ℝ} (hψ : ∀ z, ε ≤ dist z 0 → ψ z = z) : RP2 ≃ₜ RP2 where
  toFun := glue α ψ
  invFun := glue α ψ.symm
  left_inv q := glue_glue hα (fun z => ψ.symm_apply_apply z) q
  right_inv q := glue_glue hα (fun z => ψ.apply_symm_apply z) q
  continuous_toFun := continuous_glue hα ψ.continuous hψ
  continuous_invFun := continuous_glue hα ψ.symm.continuous fun z hz => by
    rw [Homeomorph.symm_apply_eq]; exact (hψ z hz).symm

theorem conj_apply {α : OpenPartialHomeomorph RP2 (ℝ × ℝ)} {hα : α.target = univ}
    {ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {ε : ℝ} {hψ : ∀ z, ε ≤ dist z 0 → ψ z = z} (q : RP2) :
    conj α hα ψ hψ q = glue α ψ q := rfl

theorem conj_symm_apply {α : OpenPartialHomeomorph RP2 (ℝ × ℝ)} {hα : α.target = univ}
    {ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {ε : ℝ} {hψ : ∀ z, ε ≤ dist z 0 → ψ z = z} (q : RP2) :
    (conj α hα ψ hψ).symm q = glue α ψ.symm q := rfl

/-! ## Moving one vertex -/

/-- Straightness at `w` survives a homeomorphism that is the identity near `w`. -/
theorem PseudolineArrangement.StraightAt.map_of_eqOn {n : ℕ} {A : PseudolineArrangement n}
    {w : RP2} (h : A.StraightAt w) {Φ : RP2 ≃ₜ RP2} {N : Set RP2} (hN : IsOpen N) (hwN : w ∈ N)
    (hid : ∀ q ∈ N, Φ q = q) : (A.map Φ).StraightAt w := by
  obtain ⟨U, hU, hwU, hst⟩ := h
  have hsymm : ∀ q ∈ N, Φ.symm q = q := fun q hq => by
    rw [Homeomorph.symm_apply_eq]; exact (hid q hq).symm
  refine ⟨U ∩ N, hU.inter hN, ⟨hwU, hwN⟩, fun i hi => ?_⟩
  have hwi : w ∈ A.curve i := by
    rw [PseudolineArrangement.map_curve, Φ.image_eq_preimage_symm, mem_preimage,
      hsymm w hwN] at hi
    exact hi
  obtain ⟨a, ha, hUa⟩ := hst i hwi
  refine ⟨a, ha, ?_⟩
  ext q
  simp only [PseudolineArrangement.map_curve, Φ.image_eq_preimage_symm, mem_inter_iff,
    mem_preimage]
  constructor
  · rintro ⟨hq, hqU, hqN⟩
    rw [hsymm q hqN] at hq
    exact ⟨((Set.ext_iff.1 hUa q).1 ⟨hq, hqU⟩).1, hqU, hqN⟩
  · rintro ⟨hq, hqU, hqN⟩
    rw [hsymm q hqN]
    exact ⟨((Set.ext_iff.1 hUa q).2 ⟨hq, hqU⟩).1, hqU, hqN⟩

/-- A crossing chart of the projective plane, read in a chart onto the plane. -/
theorem IsCrossChart.toPlane {e : OpenPartialHomeomorph RP2 (ℝ × ℝ)} {K L : Set RP2} {p : RP2}
    (h : IsCrossChart e K L p) {α : OpenPartialHomeomorph RP2 (ℝ × ℝ)} (hα : α.target = univ)
    (hp : p ∈ α.source) :
    IsPlaneCrossChart (α.symm.trans e) (α.symm ⁻¹' K) (α.symm ⁻¹' L) (α p) := by
  obtain ⟨hpe, h0, hq⟩ := h
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hα]
    exact ⟨trivial, by rw [mem_preimage, α.left_inv hp]; exact hpe⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, α.left_inv hp, h0]
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    exact hq _ hz.2

/-- **One vertex.** With the plane statement, near a point `v` of `z = 0` the pseudolines of `B`
can be made straight by a homeomorphism that keeps `z = 0`, fixes `v` and is the identity near
each point of a given finite set not containing `v`. -/
theorem exists_straighten_at (hP : PlaneStarStraightening) {n : ℕ}
    (B : PseudolineArrangement (n + 1)) (h0 : B.curve 0 = lineZ) {v : RP2} (hv : v ∈ lineZ)
    {S : Set RP2} (hS : S.Finite) (hvS : v ∉ S) :
    ∃ Φ : RP2 ≃ₜ RP2, Φ '' lineZ = lineZ ∧ Φ v = v ∧
      (∀ w ∈ S, ∃ N, IsOpen N ∧ w ∈ N ∧ ∀ q ∈ N, Φ q = q) ∧ (B.map Φ).StraightAt v := by
  classical
  set α := vChart v hv with hαdef
  have hα : α.target = univ := vChart.target hv
  have hvs := vChart.mem_source hv
  have hα0 : α v = 0 := vChart.apply_self hv
  have hαs0 : α.symm 0 = v := vChart.symm_zero hv
  -- the unique meeting point of two pseudolines through `v` is `v`
  have hmeet : ∀ i j, i ≠ j → v ∈ B.curve i → v ∈ B.curve j →
      B.curve i ∩ B.curve j = {v} ∧ CrossesAt (B.curve i) (B.curve j) v := by
    intro i j hij hvi hvj
    obtain ⟨p, hp, hc⟩ := B.crossing i j hij
    have : v ∈ B.curve i ∩ B.curve j := ⟨hvi, hvj⟩
    rw [hp, mem_singleton_iff] at this
    subst this
    exact ⟨hp, hc⟩
  have hv0 : v ∈ B.curve 0 := h0 ▸ hv
  -- the pseudolines through `v`, other than `z = 0`, read in the chart
  let ι := {i : Fin (n + 1) // i ≠ 0 ∧ v ∈ B.curve i}
  let K : ι → Set (ℝ × ℝ) := fun j => α.symm ⁻¹' B.curve j.1
  have hpre : ∀ (M : Set RP2), α.symm ⁻¹' M = {0} ↔ M ∩ α.source = {v} := by
    intro M
    constructor
    · intro hM
      ext q
      constructor
      · rintro ⟨hqM, hqs⟩
        have : α q ∈ α.symm ⁻¹' M := by rw [mem_preimage, α.left_inv hqs]; exact hqM
        rw [hM, mem_singleton_iff] at this
        rw [mem_singleton_iff, ← α.left_inv hqs, this, hαs0]
      · rintro rfl
        refine ⟨?_, hvs⟩
        have : (0 : ℝ × ℝ) ∈ α.symm ⁻¹' M := by rw [hM]; rfl
        rwa [mem_preimage, hαs0] at this
    · intro hM
      ext z
      have hzs : α.symm z ∈ α.source := α.map_target (by rw [hα]; trivial)
      constructor
      · intro hz
        have : α.symm z ∈ M ∩ α.source := ⟨hz, hzs⟩
        rw [hM, mem_singleton_iff] at this
        rw [mem_singleton_iff, ← α.right_inv (show z ∈ α.target by rw [hα]; trivial), this, hα0]
      · rintro rfl
        rw [mem_preimage, hαs0]
        exact (show v ∈ M ∩ α.source by rw [hM]; rfl).1
  have hK0 : ∀ j, K j ∩ xAxis = {0} := by
    intro j
    rw [← vChart.preimage_lineZ hv, ← preimage_inter, hpre, ← h0,
      (hmeet j.1 0 j.2.1 j.2.2 hv0).1]
    exact inter_eq_left.2 (singleton_subset_iff.2 hvs)
  have hKK : ∀ i j, i ≠ j → K i ∩ K j = {0} := by
    intro i j hij
    have hij' : i.1 ≠ j.1 := fun e => hij (Subtype.ext e)
    rw [← preimage_inter, hpre, (hmeet i.1 j.1 hij' i.2.2 j.2.2).1]
    exact inter_eq_left.2 (singleton_subset_iff.2 hvs)
  have hKc : ∀ j, IsClosed (K j) := fun j =>
    (B.isPseudoline j.1).1.isClosed.preimage (vChart.continuous_symm hv)
  have hKX : ∀ j, ∃ e, IsPlaneCrossChart e (K j) xAxis 0 := by
    intro j
    obtain ⟨e, he⟩ := (hmeet j.1 0 j.2.1 j.2.2 hv0).2
    have := IsCrossChart.toPlane he hα hvs
    rw [h0, vChart.preimage_lineZ hv, hα0] at this
    exact ⟨_, this⟩
  have hKK' : ∀ i j, i ≠ j → ∃ e, IsPlaneCrossChart e (K i) (K j) 0 := by
    intro i j hij
    have hij' : i.1 ≠ j.1 := fun e => hij (Subtype.ext e)
    obtain ⟨e, he⟩ := (hmeet i.1 j.1 hij' i.2.2 j.2.2).2
    have := IsCrossChart.toPlane he hα hvs
    rw [hα0] at this
    exact ⟨_, this⟩
  -- a radius whose ball misses the points of `S`
  have hT : (α '' (S ∩ α.source)).Finite := (hS.subset inter_subset_left).image _
  have h0T : ∀ z ∈ α '' (S ∩ α.source), 0 < dist z 0 := by
    rintro _ ⟨w, ⟨hwS, hws⟩, rfl⟩
    refine dist_pos.2 fun h => hvS ?_
    have : w = v := by rw [← α.left_inv hws, h, hαs0]
    exact this ▸ hwS
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ α '' (S ∩ α.source), ε < dist z 0 :=
    (hT.eventually_all).2 fun z hz =>
      (gt_mem_nhds (h0T z hz)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hεT, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := hε
  obtain ⟨ψ, hψ, hψX, hψ0, ρ, hρ, hdir⟩ :=
    @hP ι (Subtype.finite) K hKc hK0 hKK hKX hKK' ε hε
  have hψiff : ∀ z, ψ z ∈ xAxis ↔ z ∈ xAxis := by
    intro z
    constructor
    · intro h
      rw [← hψX] at h
      obtain ⟨z', hz', e⟩ := h
      rwa [← ψ.injective e]
    · intro h; rw [← hψX]; exact ⟨z, h, rfl⟩
  set Φ := conj α hα ψ hψ with hΦ
  have hΦs : ∀ q ∈ α.source, Φ q = α.symm (ψ (α q)) := fun q hq => by
    rw [hΦ, conj_apply, glue_of_mem hq]
  have hΦsymm : ∀ q ∈ α.source, Φ.symm q = α.symm (ψ.symm (α q)) := fun q hq => by
    rw [hΦ, conj_symm_apply, glue_of_mem hq]
  have hΦn : ∀ q ∉ α.source, Φ q = q := fun q hq => by
    rw [hΦ, conj_apply, glue_of_notMem hq]
  have hZ : ∀ q, Φ q ∈ lineZ ↔ q ∈ lineZ := by
    intro q
    by_cases hq : q ∈ α.source
    · rw [hΦs q hq, vChart.symm_mem_lineZ_iff hv, vChart.mem_lineZ_iff hv hq]
      exact hψiff (α q)
    · rw [hΦn q hq]
  refine ⟨Φ, ?_, ?_, fun w hw => ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩; exact (hZ p).2 hp
    · intro hq
      exact ⟨Φ.symm q, (hZ _).1 (by rwa [Φ.apply_symm_apply]), Φ.apply_symm_apply q⟩
  · rw [hΦs v hvs, hα0, hψ0, hαs0]
  · refine ⟨(α.symm '' closedBall 0 ε)ᶜ, (isClosed_symm_closedBall hα ε).isOpen_compl, ?_,
      fun q hq => glue_eq_self hψ hq⟩
    rintro ⟨z, hz, rfl⟩
    have hws : α.symm z ∈ α.source := α.map_target (by rw [hα]; trivial)
    have := hεT (α (α.symm z)) ⟨_, ⟨hw, hws⟩, rfl⟩
    rw [α.right_inv (by rw [hα]; trivial)] at this
    exact absurd (mem_closedBall.1 hz) (not_le.2 this)
  · refine ⟨α.source ∩ α ⁻¹' ball 0 ρ, α.isOpen_inter_preimage isOpen_ball,
      ⟨hvs, by rw [mem_preimage, hα0]; exact mem_ball_self hρ⟩, fun i hi => ?_⟩
    have hvi : v ∈ B.curve i := by
      rw [PseudolineArrangement.map_curve] at hi
      obtain ⟨p, hp, e⟩ := hi
      have hpv : p = v := Φ.injective (by rw [e, hΦs v hvs, hα0, hψ0, hαs0])
      rwa [← hpv]
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨e₃, fun h => by simpa [e₃] using congrFun h 2, ?_⟩
      rw [PseudolineArrangement.map_curve, h0]
      congr 1
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩; exact (hZ p).2 hp
      · intro hq
        exact ⟨Φ.symm q, (hZ _).1 (by rwa [Φ.apply_symm_apply]), Φ.apply_symm_apply q⟩
    · obtain ⟨d, hd, hdK⟩ := hdir ⟨i, hi0, hvi⟩
      refine ⟨vChart.dirNormal v d, vChart.dirNormal_ne hv hd, ?_⟩
      ext q
      simp only [PseudolineArrangement.map_curve, Φ.image_eq_preimage_symm, mem_inter_iff,
        mem_preimage]
      constructor
      · rintro ⟨hq, hqs, hqb⟩
        rw [hΦsymm q hqs] at hq
        have hz : α q ∈ ψ '' K ⟨i, hi0, hvi⟩ ∩ ball 0 ρ := by
          refine ⟨?_, hqb⟩
          rw [ψ.image_eq_preimage_symm]
          exact hq
        rw [hdK] at hz
        exact ⟨(vChart.mem_dir_iff hv hqs hd).1 hz.1, hqs, hqb⟩
      · rintro ⟨hq, hqs, hqb⟩
        have hz : α q ∈ {z | ∃ t : ℝ, z = t • d} ∩ ball 0 ρ :=
          ⟨(vChart.mem_dir_iff hv hqs hd).2 hq, hqb⟩
        rw [← hdK] at hz
        refine ⟨?_, hqs, hqb⟩
        rw [hΦsymm q hqs]
        have := hz.1
        rw [ψ.image_eq_preimage_symm] at this
        exact this

/-! ## All the vertices on `z = 0` -/

/-- **`LocalStraightening` from the plane statement.** -/
theorem localStraightening_of_plane (hP : PlaneStarStraightening) : LocalStraightening := by
  classical
  intro n A h0
  have hV := vertices_finite A
  suffices key : ∀ T : Finset RP2, ↑T ⊆ A.vertices → ∃ Φ : RP2 ≃ₜ RP2, Φ '' lineZ = lineZ ∧
      (∀ w ∈ A.vertices, Φ w = w) ∧ ∀ v ∈ T, v ∈ lineZ → (A.map Φ).StraightAt v by
    obtain ⟨Φ, h1, h2, h3⟩ := key hV.toFinset (by simp)
    refine ⟨Φ, h1, fun v hvZ hvV => h3 v ?_ hvZ⟩
    rw [PseudolineArrangement.map_vertices] at hvV
    obtain ⟨w, hw, rfl⟩ := hvV
    rw [h2 w hw]
    simpa using hw
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨Homeomorph.refl _, by simp, fun _ _ => rfl, by simp⟩
  | insert v T hvT ih =>
    intro hsub
    obtain ⟨Φ, h1, h2, h3⟩ :=
      ih (subset_trans (Finset.coe_subset.2 (Finset.subset_insert v T)) hsub)
    by_cases hvZ : v ∈ lineZ
    · have hB0 : (A.map Φ).curve 0 = lineZ := by
        rw [PseudolineArrangement.map_curve, h0, h1]
      obtain ⟨Ψ, k1, k2, k3, k4⟩ := exists_straighten_at hP (A.map Φ) hB0 hvZ
        (S := A.vertices \ {v}) (hV.subset sdiff_subset) (by simp)
      have hmap : A.map (Φ.trans Ψ) = (A.map Φ).map Ψ :=
        arrangement_ext fun i => by
          simp only [PseudolineArrangement.map_curve, image_image]; rfl
      refine ⟨Φ.trans Ψ, ?_, fun w hw => ?_, fun u hu huZ => ?_⟩
      · rw [show ⇑(Φ.trans Ψ) = Ψ ∘ Φ from rfl, image_comp, h1, k1]
      · rw [Homeomorph.trans_apply, h2 w hw]
        by_cases hwv : w = v
        · rw [hwv, k2]
        · obtain ⟨N, -, hwN, hid⟩ := k3 w ⟨hw, hwv⟩
          exact hid w hwN
      · rw [hmap]
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact k4
        · have huv : u ≠ v := fun e => hvT (e ▸ hu)
          obtain ⟨N, hN, huN, hid⟩ :=
            k3 u ⟨hsub (Finset.mem_insert_of_mem hu), huv⟩
          exact (h3 u hu huZ).map_of_eqOn hN huN hid
    · refine ⟨Φ, h1, h2, fun u hu huZ => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact absurd huZ hvZ
      · exact h3 u hu huZ

/-- **Step 4 from the two remaining inputs, in the plane and on the sphere**: the planar star
straightening and the straightening of one pseudoline. -/
theorem lineAtInfinity_of_tame_of_plane (h₁ : PseudolineTame) (h₂ : PlaneStarStraightening) :
    LineAtInfinityTheorem :=
  lineAtInfinity_of_tame_of_straightening h₁ (localStraightening_of_plane h₂)

/-! ## The planar statement, one curve at a time -/

/-- The span of `d`, a line through the origin when `d ≠ 0` and the singleton `{0}` otherwise. -/
@[expose] def dirLine (d : ℝ × ℝ) : Set (ℝ × ℝ) := {z | ∃ t : ℝ, z = t • d}

/-- **One curve at a time.** Finitely many curves `L i` (at least one) that are straight lines
through the origin inside the ball of radius `ρ`, and one more closed set `K` meeting each of
them only at the origin and crossing each of them there: some homeomorphism of the plane that
moves nothing at distance at least `ρ` from the origin and fixes every point of every `L i`
makes `K` straight near the origin. This is the remaining planar input of step 4 (one
application of Jordan–Schoenflies in each of the two opposite sectors that hold the two
branches of `K`). -/
@[expose] def PlaneOneStep : Prop :=
  ∀ (ι : Type) [Finite ι] [Nonempty ι] (d : ι → ℝ × ℝ) (L : ι → Set (ℝ × ℝ))
    (K : Set (ℝ × ℝ)) (ρ : ℝ), 0 < ρ → (∀ i, d i ≠ 0) →
    (∀ i, L i ∩ ball 0 ρ = dirLine (d i) ∩ ball 0 ρ) → IsClosed K → (∀ i, K ∩ L i = {0}) →
    (∀ i, ∃ e, IsPlaneCrossChart e K (L i) 0) →
    ∃ ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ z, ρ ≤ dist z 0 → ψ z = z) ∧ (∀ i, ∀ z ∈ L i, ψ z = z) ∧
      ∃ ρ' > 0, ∃ d' : ℝ × ℝ, d' ≠ 0 ∧ ψ '' K ∩ ball 0 ρ' = dirLine d' ∩ ball 0 ρ'

theorem IsPlaneCrossChart.image {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    {K L : Set (ℝ × ℝ)} {p : ℝ × ℝ} (h : IsPlaneCrossChart e K L p) (ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
    IsPlaneCrossChart (ψ.symm.transOpenPartialHomeomorph e) (ψ '' K) (ψ '' L) (ψ p) := by
  obtain ⟨hp, h0, hq⟩ := h
  refine ⟨?_, ?_, fun q hq' => ?_⟩
  · simpa using hp
  · simpa using h0
  · simp only [Homeomorph.transOpenPartialHomeomorph_source, mem_preimage] at hq'
    simp only [Homeomorph.transOpenPartialHomeomorph_apply, Function.comp_apply,
      ψ.image_eq_preimage_symm, mem_preimage]
    exact hq _ hq'

theorem inter_ball_mono {A : Set (ℝ × ℝ)} {d : ℝ × ℝ} {ρ ρ' : ℝ}
    (h : A ∩ ball 0 ρ = dirLine d ∩ ball 0 ρ) (hρ : ρ' ≤ ρ) :
    A ∩ ball 0 ρ' = dirLine d ∩ ball 0 ρ' := by
  have hb : ball (0 : ℝ × ℝ) ρ' ⊆ ball 0 ρ := ball_subset_ball hρ
  rw [← inter_eq_right.2 hb, ← inter_assoc, h, inter_assoc]

/-- A homeomorphism fixing every point of `A` maps `A` onto itself. -/
theorem image_eq_of_fix {ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {A : Set (ℝ × ℝ)} (h : ∀ z ∈ A, ψ z = z) :
    ψ '' A = A := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; rw [h z hz]; exact hz
  · intro hw; exact ⟨w, hw, h w hw⟩

/-- **`PlaneStarStraightening` from `PlaneOneStep`**, straightening the curves one at a time. -/
theorem planeStarStraightening_of_oneStep (hO : PlaneOneStep) : PlaneStarStraightening := by
  intro ι _ K hKc hK0 hKK hKX hKK' ε hε
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hX0 : xAxis = dirLine (1, 0) := by
    ext z
    constructor
    · intro hz; exact ⟨z.1, Prod.ext (by simp) (by simp only [Prod.smul_snd, smul_eq_mul, mul_zero]; exact hz)⟩
    · rintro ⟨t, rfl⟩; simp [xAxis]
  suffices key : ∀ S : Finset ι, ∃ ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ z, ε ≤ dist z 0 → ψ z = z) ∧
      ψ '' xAxis = xAxis ∧ ψ 0 = 0 ∧ ∃ ρ > 0, ρ ≤ ε ∧ ∀ j ∈ S, ∃ d : ℝ × ℝ, d ≠ 0 ∧
        ψ '' K j ∩ ball 0 ρ = dirLine d ∩ ball 0 ρ by
    obtain ⟨ψ, h1, h2, h3, ρ, hρ, -, h4⟩ := key Finset.univ
    exact ⟨ψ, h1, h2, h3, ρ, hρ, fun j => h4 j (Finset.mem_univ j)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl _, fun _ _ => rfl, by simp, rfl, ε, hε, le_rfl, by simp⟩
  | insert j S hjS ih =>
    obtain ⟨ψ₀, h1, h2, h3, ρ₀, hρ₀, hρε, h4⟩ := ih
    choose d hd hdK using h4
    -- the lines: the x-axis and the curves already straightened
    let ιL := Option {i // i ∈ S}
    let dL : ιL → ℝ × ℝ := fun o => o.elim (1, 0) fun i => d i.1 i.2
    let L : ιL → Set (ℝ × ℝ) := fun o => o.elim xAxis fun i => ψ₀ '' K i.1
    have hψX : ∀ A : Set (ℝ × ℝ), ψ₀ '' A ∩ xAxis = ψ₀ '' (A ∩ xAxis) := fun A => by
      rw [Set.image_inter ψ₀.injective, h2]
    have hψ0 : ψ₀ '' {0} = {0} := by rw [image_singleton, h3]
    obtain ⟨ψ₁, k1, k2, ρ₁, hρ₁, d₁, hd₁, k3⟩ :=
      hO ιL dL L (ψ₀ '' K j) ρ₀ hρ₀
        (fun o => by cases o with
          | none => simp [dL]
          | some i => exact hd i.1 i.2)
        (fun o => by cases o with
          | none => simp only [L, dL, Option.elim]; rw [hX0]
          | some i => exact hdK i.1 i.2)
        (ψ₀.isClosed_image.2 (hKc j))
        (fun o => by cases o with
          | none => simp only [L, Option.elim]; rw [hψX, hK0, hψ0]
          | some i =>
            simp only [L, Option.elim]
            rw [← Set.image_inter ψ₀.injective,
              hKK j i.1 (fun e => hjS (e ▸ i.2)), hψ0])
        (fun o => by cases o with
          | none =>
            obtain ⟨e, he⟩ := hKX j
            have := he.image ψ₀
            rw [h2, h3] at this
            exact ⟨_, this⟩
          | some i =>
            obtain ⟨e, he⟩ := hKK' j i.1 (fun e => hjS (e ▸ i.2))
            have := he.image ψ₀
            rw [h3] at this
            exact ⟨_, this⟩)
    have hfixX : ψ₁ '' xAxis = xAxis := image_eq_of_fix (k2 none)
    have hfix : ∀ i ∈ S, ψ₁ '' (ψ₀ '' K i) = ψ₀ '' K i := fun i hi =>
      image_eq_of_fix (k2 (some ⟨i, hi⟩))
    refine ⟨ψ₀.trans ψ₁, fun z hz => ?_, ?_, ?_, min ρ₀ ρ₁, lt_min hρ₀ hρ₁,
      (min_le_left _ _).trans hρε, fun i hi => ?_⟩
    · rw [Homeomorph.trans_apply, h1 z hz, k1 z (hρε.trans hz)]
    · rw [show ⇑(ψ₀.trans ψ₁) = ψ₁ ∘ ψ₀ from rfl, image_comp, h2, hfixX]
    · rw [Homeomorph.trans_apply, h3]
      exact k2 none 0 (show (0 : ℝ × ℝ) ∈ xAxis by simp [xAxis])
    · rw [show ⇑(ψ₀.trans ψ₁) = ψ₁ ∘ ψ₀ from rfl, image_comp]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨d₁, hd₁, inter_ball_mono k3 (min_le_right _ _)⟩
      · rw [hfix i hi]
        exact ⟨d i hi, hd i hi, inter_ball_mono (hdK i hi) (min_le_left _ _)⟩

/-- **Step 4 from `PseudolineTame` and the one-curve planar step.** -/
theorem lineAtInfinity_of_tame_of_oneStep (h₁ : PseudolineTame) (h₂ : PlaneOneStep) :
    LineAtInfinityTheorem :=
  lineAtInfinity_of_tame_of_plane h₁ (planeStarStraightening_of_oneStep h₂)

end PseudolineNOver3LowerBou
