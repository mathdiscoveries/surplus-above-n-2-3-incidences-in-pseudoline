/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Sphere
public import Schoenflies.JordanClosed

@[expose] public section

/-! # From the sphere to the plane

Stereographic projection from a point `N` of the sphere is a homeomorphism from
`S2 ∖ {N}` onto Schoenflies' `Plane`. A loop on the sphere in the shape of
`IsSimpleClosedCurve` that misses `N` becomes a loop in Schoenflies' sense
(`Schoenflies.IsLoop`), and the Jordan curve theorem of the Schoenflies library
then gives the facts about curves on the sphere that the lifting argument needs:
a side of the curve away from any given point, and an empty interior. -/

open Set Topology Pointwise
open Schoenflies (Plane IsLoop IsJordanCurve)

namespace PseudolineNOver3LowerBou

/-- A loop on the sphere, in the shape of `IsSimpleClosedCurve`: continuous on
`[0, 1]`, closed, and injective on `[0, 1)`. -/
structure IsSphereLoop (f : ℝ → S2) : Prop where
  continuousOn : ContinuousOn f (Icc 0 1)
  closes : f 0 = f 1
  injOn : InjOn f (Ico 0 1)

/-- Stereographic projection from `N` onto the plane. -/
noncomputable def stereo (N : S2) : OpenPartialHomeomorph S2 Plane := stereographic' 2 N

theorem stereo_source (N : S2) : (stereo N).source = {N}ᶜ := stereographic'_source N

theorem stereo_target (N : S2) : (stereo N).target = univ := stereographic'_target N

theorem mem_stereo_source {N v : S2} : v ∈ (stereo N).source ↔ v ≠ N := by
  rw [stereo_source]; rfl

theorem stereo_symm_stereo {N v : S2} (hv : v ≠ N) : (stereo N).symm (stereo N v) = v :=
  (stereo N).left_inv (mem_stereo_source.2 hv)

theorem stereo_stereo_symm (N : S2) (y : Plane) : stereo N ((stereo N).symm y) = y :=
  (stereo N).right_inv (by rw [stereo_target]; trivial)

theorem stereo_symm_ne (N : S2) (y : Plane) : (stereo N).symm y ≠ N :=
  mem_stereo_source.1 ((stereo N).map_target (by rw [stereo_target]; trivial))

theorem continuous_stereo_symm (N : S2) : Continuous (stereo N).symm := by
  rw [← continuousOn_univ, ← stereo_target]; exact (stereo N).continuousOn_symm

/-- The image of a set missing the pole is the preimage under the inverse map. -/
theorem stereo_image_eq_preimage {N : S2} {K : Set S2} (hK : N ∉ K) :
    stereo N '' K = (stereo N).symm ⁻¹' K := by
  rw [(stereo N).image_eq_target_inter_inv_preimage, stereo_target, univ_inter]
  intro v hv; exact mem_stereo_source.2 fun h => hK (h ▸ hv)

/-- Stereographic projection takes a loop on the sphere missing the pole to a loop
of the plane in the sense of the Schoenflies library. -/
theorem IsSphereLoop.isLoop_stereo {f : ℝ → S2} (hf : IsSphereLoop f) {N : S2}
    (hN : N ∉ f '' Icc 0 1) : IsLoop (stereo N ∘ f) := by
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ (stereo N).source := fun t ht =>
    mem_stereo_source.2 fun h => hN ⟨t, ht, h⟩
  refine ⟨(stereo N).continuousOn.comp hf.continuousOn hmaps, ?_, ?_⟩
  · simp only [Function.comp_apply, hf.closes]
  · intro s hs t ht h
    exact hf.injOn hs ht ((stereo N).injOn (hmaps s (Ico_subset_Icc_self hs))
      (hmaps t (Ico_subset_Icc_self ht)) h)

theorem IsSphereLoop.isJordanCurve_stereo {f : ℝ → S2} (hf : IsSphereLoop f) {N : S2}
    (hN : N ∉ f '' Icc 0 1) : IsJordanCurve (stereo N '' (f '' Icc 0 1)) :=
  ⟨stereo N ∘ f, hf.isLoop_stereo hN, by rw [image_comp]⟩

theorem IsSphereLoop.isCompact {f : ℝ → S2} (hf : IsSphereLoop f) :
    IsCompact (f '' Icc 0 1) :=
  isCompact_Icc.image_of_continuousOn hf.continuousOn

/-- **A side of a loop on the sphere away from a given point** (from the Jordan
curve theorem). For a loop `f` on the sphere and a point `N` off it, there is a
nonempty open set `U` off the curve whose closure adds only points of the curve
and does not reach `N`. It is the inside of the curve seen from `N`. -/
theorem IsSphereLoop.exists_side {f : ℝ → S2} (hf : IsSphereLoop f) {N : S2}
    (hN : N ∉ f '' Icc 0 1) :
    ∃ U : Set S2, IsOpen U ∧ U.Nonempty ∧ Disjoint U (f '' Icc 0 1) ∧
      closure U ⊆ U ∪ f '' Icc 0 1 ∧ N ∉ closure U := by
  set φ := stereo N
  set C := f '' Icc 0 1
  have hJ : Schoenflies.IsSeparating (φ '' C) :=
    Schoenflies.jordan_curve_theorem (hf.isJordanCurve_stereo hN)
  set V := Schoenflies.inside (φ '' C)
  have hsrc : C ⊆ φ.source := fun v hv => mem_stereo_source.2 fun h => hN (h ▸ hv)
  have hK : IsCompact (φ.symm '' closure V) :=
    hJ.isBounded_inside.isCompact_closure.image (continuous_stereo_symm N)
  have hKsub : φ.symm '' closure V ⊆ φ.symm '' V ∪ C := by
    rw [closure_eq_self_union_frontier, hJ.frontier_inside, image_union]
    refine union_subset_union_right _ ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [φ.left_inv (hsrc hv)]; exact hv
  refine ⟨φ.symm '' V, ?_, ?_, ?_, ?_, ?_⟩
  · rw [φ.symm_image_eq_source_inter_preimage (by rw [stereo_target]; exact subset_univ _)]
    exact φ.isOpen_inter_preimage hJ.isOpen_inside
  · exact hJ.isConnected_inside.nonempty.image _
  · rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hyC
    apply Schoenflies.inside_subset_compl hy
    have := mem_image_of_mem φ hyC
    rwa [stereo_stereo_symm] at this
  · exact (closure_minimal (image_mono subset_closure) hK.isClosed).trans hKsub
  · intro hNc
    obtain ⟨y, -, hy⟩ := closure_minimal (image_mono subset_closure) hK.isClosed hNc
    exact stereo_symm_ne N y hy

/-- A loop on the sphere that misses some point has empty interior. -/
theorem IsSphereLoop.interior_eq_empty {f : ℝ → S2} (hf : IsSphereLoop f) {N : S2}
    (hN : N ∉ f '' Icc 0 1) : interior (f '' Icc 0 1) = ∅ := by
  set φ := stereo N
  set C := f '' Icc 0 1
  have hJ : Schoenflies.IsSeparating (φ '' C) :=
    Schoenflies.jordan_curve_theorem (hf.isJordanCurve_stereo hN)
  have hint : interior (φ '' C) = ∅ := by
    rw [← hJ.frontier_inside, ← frontier_compl]
    exact interior_frontier hJ.isOpen_inside.isClosed_compl
  have hsrc : C ⊆ φ.source := fun v hv => mem_stereo_source.2 fun h => hN (h ▸ hv)
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  have hopen : IsOpen (φ '' interior C) :=
    φ.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hsrc)
  have : φ x ∈ interior (φ '' C) :=
    interior_maximal (image_mono interior_subset) hopen (mem_image_of_mem φ hx)
  rw [hint] at this
  exact this

end PseudolineNOver3LowerBou
