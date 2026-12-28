/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Defs
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Covering.Quotient

@[expose] public section

/-! # The sphere is a 2-sheeted cover of the projective plane

`proj : S2 → RP2` sends a unit vector of `ℝ³` to the line it spans. For the
package's quotient topology on `RP2` it is a quotient map, it identifies exactly
the antipodal pairs, and it is a covering map: the quotient of `S2` by `±1`. -/

open Set Topology Pointwise

namespace PseudolineNOver3LowerBou

/-- Euclidean `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `S²` of `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

instance : ConnectedSpace S2 :=
  isConnected_iff_connectedSpace.mp <| isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast
      (by norm_num : 1 < 3)) 0 zero_le_one

instance : Nonempty S2 :=
  (NormedSpace.sphere_nonempty.mpr zero_le_one : (Metric.sphere (0 : E3) 1).Nonempty).to_subtype

namespace S2

theorem coe_ne_zero (v : S2) : (v : E3) ≠ 0 := ne_zero_of_mem_unit_sphere v

theorem ofLp_ne_zero (v : S2) : WithLp.ofLp (v : E3) ≠ 0 := by
  intro h
  apply coe_ne_zero v
  rw [← WithLp.toLp_ofLp 2 (v : E3), h]
  rfl

theorem coe_neg (v : S2) : ((-v : S2) : E3) = -(v : E3) := coe_neg_sphere v

/-- No point of the sphere is its own antipode. -/
theorem ne_neg (v : S2) : v ≠ -v := by
  intro h
  have h1 : (v : E3) = -(v : E3) := by rw [← coe_neg, ← h]
  have h2 : (2 : ℝ) • (v : E3) = 0 := by
    rw [two_smul]; nth_rewrite 2 [h1]; exact add_neg_cancel _
  rcases smul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact coe_ne_zero v h3

theorem neg_ne (v : S2) : -v ≠ v := fun h => ne_neg v h.symm

end S2

/-- The line spanned by a unit vector: the 2-to-1 map from the sphere onto the
projective plane. -/
noncomputable def proj (v : S2) : RP2 :=
  Projectivization.mk ℝ (WithLp.ofLp (v : E3)) (S2.ofLp_ne_zero v)

/-- The quotient map from the nonzero vectors of `ℝ³` onto `RP2`, which defines
the topology of `RP2`. -/
noncomputable def mkRP2 (v : {v : Fin 3 → ℝ // v ≠ 0}) : RP2 :=
  Projectivization.mk ℝ v.1 v.2

theorem continuous_mkRP2 : Continuous mkRP2 := continuous_coinduced_rng

theorem isOpen_rp2_iff {s : Set RP2} : IsOpen s ↔ IsOpen (mkRP2 ⁻¹' s) := Iff.rfl

/-- Two unit vectors span the same line exactly when they are equal or opposite. -/
theorem proj_eq_proj_iff {v w : S2} : proj v = proj w ↔ w = v ∨ w = -v := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
    have hE : a • (w : E3) = v := by
      apply WithLp.ofLp_injective 2
      rw [WithLp.ofLp_smul]; exact ha
    have hn : |a| = 1 := by
      have := congrArg norm hE
      rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
        mul_one] at this
      exact this
    rcases (abs_eq zero_le_one).1 hn with rfl | rfl
    · left; ext1; rw [← hE, one_smul]
    · right; ext1; rw [S2.coe_neg, ← hE, neg_one_smul, neg_neg]
  · rintro (rfl | rfl)
    · rfl
    · apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
      refine ⟨-1, ?_⟩
      rw [S2.coe_neg, WithLp.ofLp_neg, neg_one_smul, neg_neg]

theorem proj_neg (v : S2) : proj (-v) = proj v :=
  proj_eq_proj_iff.2 (Or.inr (neg_neg v).symm)

/-- The unit vector on the ray of a nonzero vector. -/
noncomputable def normalize (v : {v : Fin 3 → ℝ // v ≠ 0}) : S2 :=
  ⟨‖WithLp.toLp 2 v.1‖⁻¹ • WithLp.toLp 2 v.1, by
    have h : WithLp.toLp 2 v.1 ≠ 0 := fun h => v.2 (by
      rw [← WithLp.ofLp_toLp 2 v.1, h]; rfl)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem continuous_normalize : Continuous normalize := by
  have hc : Continuous fun v : {v : Fin 3 → ℝ // v ≠ 0} => WithLp.toLp 2 v.1 :=
    (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
  refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ hc.norm fun v => ?_) hc) _
  exact norm_ne_zero_iff.mpr fun h => v.2 (by rw [← WithLp.ofLp_toLp 2 v.1, h]; rfl)

theorem proj_normalize (v : {v : Fin 3 → ℝ // v ≠ 0}) : proj (normalize v) = mkRP2 v := by
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
  refine ⟨‖WithLp.toLp 2 v.1‖⁻¹, ?_⟩
  simp [normalize]

theorem proj_surjective : Function.Surjective proj := by
  intro p
  induction p using Projectivization.ind with
  | h v hv => exact ⟨normalize ⟨v, hv⟩, proj_normalize ⟨v, hv⟩⟩

theorem continuous_proj : Continuous proj := by
  have h : Continuous fun v : S2 =>
      (⟨WithLp.ofLp (v : E3), S2.ofLp_ne_zero v⟩ : {v : Fin 3 → ℝ // v ≠ 0}) :=
    Continuous.subtype_mk ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val) _
  exact continuous_mkRP2.comp h

/-- The points over the image of `U` are `U` and its antipodes. -/
theorem proj_preimage_image (U : Set S2) : proj ⁻¹' (proj '' U) = U ∪ -U := by
  ext v
  simp only [mem_preimage, mem_image, mem_union, Set.mem_neg]
  constructor
  · rintro ⟨w, hw, h⟩
    rcases proj_eq_proj_iff.1 h with rfl | rfl
    · exact Or.inl hw
    · right; rwa [neg_neg]
  · rintro (h | h)
    · exact ⟨v, h, rfl⟩
    · exact ⟨-v, h, proj_neg v⟩

theorem proj_preimage_image_of_neg_eq {U : Set S2} (hU : -U = U) :
    proj ⁻¹' (proj '' U) = U := by
  rw [proj_preimage_image, hU, union_self]

theorem proj_preimage_singleton (v : S2) : proj ⁻¹' {proj v} = {v, -v} := by
  ext w
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
  rw [eq_comm, proj_eq_proj_iff]

theorem isOpenMap_proj : IsOpenMap proj := by
  intro U hU
  rw [isOpen_rp2_iff]
  have : mkRP2 ⁻¹' (proj '' U) = normalize ⁻¹' (proj ⁻¹' (proj '' U)) := by
    ext v
    simp only [mem_preimage, proj_normalize]
  rw [this, proj_preimage_image]
  exact (hU.union (hU.preimage continuous_neg)).preimage continuous_normalize

theorem isQuotientMap_proj : IsQuotientMap proj :=
  isOpenMap_proj.isQuotientMap continuous_proj proj_surjective

/-! ## `±1` acting on the sphere -/

/-- `u = ±1` acting on the sphere by `v ↦ ±v`. -/
noncomputable def unitsSMul (u : ℤˣ) (v : S2) : S2 := if u = 1 then v else -v

theorem neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by decide

noncomputable instance : MulAction ℤˣ S2 where
  smul := unitsSMul
  one_smul v := by show unitsSMul 1 v = v; simp [unitsSMul]
  mul_smul u w v := by
    show unitsSMul (u * w) v = unitsSMul u (unitsSMul w v)
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or w with rfl | rfl <;>
      simp [unitsSMul]

theorem units_smul_def (u : ℤˣ) (v : S2) : u • v = if u = 1 then v else -v := rfl

theorem neg_one_smul_S2 (v : S2) : (-1 : ℤˣ) • v = -v := by
  simp [units_smul_def]

instance : ContinuousConstSMul ℤˣ S2 where
  continuous_const_smul u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [one_smul]; exact continuous_id
    · simp only [neg_one_smul_S2]; exact continuous_neg

/-- `proj` is the quotient of the sphere by `±1`, and this action moves every
open hemisphere off itself. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap proj ℤˣ where
  __ := isQuotientMap_proj
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    rw [proj_eq_proj_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro (h | h)
      · exact ⟨1, by rw [one_smul, h]⟩
      · refine ⟨-1, ?_⟩
        rw [neg_one_smul_S2, h, neg_neg]
    · rintro ⟨u, rfl⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · left; rw [one_smul]
      · right; rw [neg_one_smul_S2, neg_neg]
  disjoint e := by
    refine ⟨{w : S2 | 0 < inner ℝ (w : E3) (e : E3)}, ?_, ?_⟩
    · refine (isOpen_lt continuous_const
        ((continuous_subtype_val.inner continuous_const))).mem_nhds ?_
      show 0 < inner ℝ (e : E3) (e : E3)
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
    · rintro u ⟨_, ⟨w, hw, rfl⟩, hw'⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · rfl
      · exfalso
        have h1 : 0 < inner ℝ (w : E3) (e : E3) := hw
        have h2 : 0 < inner ℝ (((-1 : ℤˣ) • w : S2) : E3) (e : E3) := hw'
        rw [neg_one_smul_S2, S2.coe_neg, inner_neg_left] at h2
        linarith

theorem isCoveringMap_proj : IsCoveringMap proj :=
  isQuotientCoveringMap_proj.isCoveringMap

theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj :=
  isCoveringMap_proj.isLocalHomeomorph

end PseudolineNOver3LowerBou
