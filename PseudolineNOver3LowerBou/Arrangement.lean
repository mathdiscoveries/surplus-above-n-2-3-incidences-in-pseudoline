/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Lift

@[expose] public section

/-! # A pseudoline arrangement on the sphere and in the plane

Two lifted pseudolines of an arrangement meet in exactly two antipodal points and
cross at both, with the crossing charts of `CrossesAt` carried over through the
covering `proj`. Projecting stereographically from a point of the sphere off every
lifted pseudoline gives a `PlanarModel`: one Schoenflies loop (`IsLoop`) for each
pseudoline, symmetric under the image of the antipodal map, every two of which
meet in exactly two points and cross at both. -/

open Set Topology Pointwise
open Schoenflies (Plane IsLoop IsJordanCurve)

namespace PseudolineNOver3LowerBou

/-- The curves `K` and `L` of a topological space `X` cross at `p`: `CrossesAt`
with `RP2` replaced by `X`. -/
def CrossesAtIn {X : Type*} [TopologicalSpace X] (K L : Set X) (p : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X (ℝ × ℝ), p ∈ e.source ∧ e p = (0, 0) ∧
    ∀ q ∈ e.source, (q ∈ K ↔ (e q).1 = 0) ∧ (q ∈ L ↔ (e q).2 = 0)

theorem crossesAt_iff_crossesAtIn {K L : Set RP2} {p : RP2} :
    CrossesAt K L p ↔ CrossesAtIn K L p := Iff.rfl

/-- Crossings pull back along a partial homeomorphism. -/
theorem CrossesAtIn.preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K L : Set Y} (g : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ g.source)
    (h : CrossesAtIn K L (g x)) : CrossesAtIn (g ⁻¹' K) (g ⁻¹' L) x := by
  obtain ⟨e, hp, h0, he⟩ := h
  refine ⟨g.trans e, ?_, ?_, fun q hq => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hp⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]; exact h0
  · rw [OpenPartialHomeomorph.trans_source] at hq
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    exact he (g q) hq.2

/-- A crossing in `RP2` lifts to a crossing on the sphere at each point over it. -/
theorem CrossesAt.lift {K L : Set RP2} {v : S2} (h : CrossesAt K L (proj v)) :
    CrossesAtIn (proj ⁻¹' K) (proj ⁻¹' L) v := by
  obtain ⟨g, hv, hg⟩ := isLocalHomeomorph_proj v
  rw [hg] at h ⊢
  exact CrossesAtIn.preimage g hv h

/-- **Two lifted pseudolines cross at exactly two antipodal points.** -/
theorem PseudolineArrangement.lift_crossing {n : ℕ} (A : PseudolineArrangement n)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ v : S2, v ≠ -v ∧ proj ⁻¹' A.curve i ∩ proj ⁻¹' A.curve j = {v, -v} ∧
      CrossesAtIn (proj ⁻¹' A.curve i) (proj ⁻¹' A.curve j) v ∧
      CrossesAtIn (proj ⁻¹' A.curve i) (proj ⁻¹' A.curve j) (-v) := by
  obtain ⟨p, hp, hc⟩ := A.crossing i j hij
  obtain ⟨v, rfl⟩ := proj_surjective p
  refine ⟨v, S2.ne_neg v, ?_, hc.lift, ?_⟩
  · rw [← preimage_inter, hp, proj_preimage_singleton]
  · have h' : CrossesAt (A.curve i) (A.curve j) (proj (-v)) := by rw [proj_neg]; exact hc
    exact h'.lift

/-! ## The plane -/

/-- The lift of `L` to the sphere, projected stereographically from `N`. -/
noncomputable def planeCurve (N : S2) (L : Set RP2) : Set Plane := stereo N '' (proj ⁻¹' L)

/-- The antipodal map of the sphere seen through stereographic projection from
`N`. (At the image of `-N` it is not meaningful; no lifted curve passes there.) -/
noncomputable def planeAntipode (N : S2) (y : Plane) : Plane := stereo N (-(stereo N).symm y)

theorem planeAntipode_stereo {N v : S2} (hv : v ≠ N) :
    planeAntipode N (stereo N v) = stereo N (-v) := by
  rw [planeAntipode, stereo_symm_stereo hv]

/-- Crossings on the sphere away from the pole become crossings in the plane. -/
theorem CrossesAtIn.stereo_image {K L : Set S2} {N v : S2} (hK : N ∉ K) (hL : N ∉ L) (hv : v ≠ N)
    (h : CrossesAtIn K L v) : CrossesAtIn (stereo N '' K) (stereo N '' L) (stereo N v) := by
  rw [stereo_image_eq_preimage hK, stereo_image_eq_preimage hL]
  refine CrossesAtIn.preimage (stereo N).symm ?_ ?_
  · rw [OpenPartialHomeomorph.symm_source, stereo_target]; trivial
  · rw [stereo_symm_stereo hv]; exact h

/-- **An arrangement of pseudolines drawn in the plane.** Seen from a pole `N` off
every lifted pseudoline, each pseudoline becomes a loop of the plane in the sense
of the Schoenflies library, whose second half is the image of its first half
under the antipodal map, and every two of the curves meet in exactly two points,
antipodal to each other, and cross at both. -/
structure PlanarModel {n : ℕ} (A : PseudolineArrangement n) where
  /-- The pole of the stereographic projection. -/
  pole : S2
  /-- The pole lies on no lifted pseudoline (and then neither does its antipode). -/
  proj_pole_notMem : ∀ i, proj pole ∉ A.curve i
  /-- Each pseudoline as a loop of the plane. -/
  loop : Fin n → ℝ → Plane
  /-- These are loops in the sense of the Schoenflies library. -/
  isLoop : ∀ i, IsLoop (loop i)
  /-- Each loop runs through the whole lifted pseudoline. -/
  image_loop : ∀ i, loop i '' Icc 0 1 = planeCurve pole (A.curve i)
  /-- The second half of each loop is the antipodal image of its first half. -/
  half_turn : ∀ i, ∀ t ∈ Icc (0 : ℝ) (1 / 2), loop i (t + 1 / 2) = planeAntipode pole (loop i t)
  /-- Every two of the curves meet in exactly two antipodal points and cross at both. -/
  crossing : ∀ i j, i ≠ j → ∃ a : Plane, a ≠ planeAntipode pole a ∧
    planeCurve pole (A.curve i) ∩ planeCurve pole (A.curve j) = {a, planeAntipode pole a} ∧
    CrossesAtIn (planeCurve pole (A.curve i)) (planeCurve pole (A.curve j)) a ∧
    CrossesAtIn (planeCurve pole (A.curve i)) (planeCurve pole (A.curve j))
      (planeAntipode pole a)

theorem PlanarModel.isJordanCurve {n : ℕ} {A : PseudolineArrangement n} (M : PlanarModel A)
    (i : Fin n) : IsJordanCurve (planeCurve M.pole (A.curve i)) :=
  ⟨M.loop i, M.isLoop i, M.image_loop i⟩

/-- Some point of the sphere lies on no lifted pseudoline: each lift is a loop with
empty interior (Jordan curve theorem), and the sphere is a Baire space. -/
theorem PseudolineArrangement.exists_pole {n : ℕ} (A : PseudolineArrangement n) :
    ∃ N : S2, ∀ i, proj N ∉ A.curve i := by
  by_contra h
  simp only [not_exists, not_forall, not_not] at h
  have hU : ⋃ i, proj ⁻¹' A.curve i = univ :=
    eq_univ_of_forall fun N => mem_iUnion.2 (h N)
  have hclosed : ∀ i, IsClosed (proj ⁻¹' A.curve i) := fun i => by
    obtain ⟨f, -, hf, himg, -⟩ := (A.isPseudoline i).exists_sphere_lift
    rw [← himg]; exact hf.isCompact.isClosed
  obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed hclosed hU
  obtain ⟨f, -, hf, himg, -⟩ := (A.isPseudoline i).exists_sphere_lift
  obtain ⟨q, hq⟩ := (A.isPseudoline i).2.nonempty
  obtain ⟨N, rfl⟩ := proj_surjective q
  have hN : N ∉ f '' Icc 0 1 := by rw [himg]; exact hq
  rw [← himg, hf.interior_eq_empty hN] at hi
  exact Set.not_nonempty_empty hi

/-- **Every arrangement of pseudolines has a planar model.** -/
theorem PseudolineArrangement.exists_planarModel {n : ℕ} (A : PseudolineArrangement n) :
    Nonempty (PlanarModel A) := by
  obtain ⟨N, hN⟩ := A.exists_pole
  choose f _ hf himg hsym using fun i => (A.isPseudoline i).exists_sphere_lift
  have hNf : ∀ i, N ∉ f i '' Icc 0 1 := fun i => by rw [himg i]; exact hN i
  have hNK : ∀ k, N ∉ proj ⁻¹' A.curve k := hN
  have hsub : ∀ k, proj ⁻¹' A.curve k ⊆ (stereo N).source := fun k w hw =>
    mem_stereo_source.2 fun h => hN k (by rw [← h]; exact hw)
  refine ⟨⟨N, hN, fun i => stereo N ∘ f i, fun i => (hf i).isLoop_stereo (hNf i),
    fun i => ?_, fun i t ht => ?_, fun i j hij => ?_⟩⟩
  · rw [image_comp, himg i]; rfl
  · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have hft : f i t ≠ N := fun h => hNf i ⟨t, ht', h⟩
    simp only [Function.comp_apply]
    rw [hsym i t ht, planeAntipode_stereo hft]
  · obtain ⟨v, hvv, hinter, hcv, hcnv⟩ := A.lift_crossing hij
    have hv : v ∈ proj ⁻¹' A.curve i ∩ proj ⁻¹' A.curve j := by rw [hinter]; exact Or.inl rfl
    have hnv : -v ∈ proj ⁻¹' A.curve i ∩ proj ⁻¹' A.curve j := by
      rw [hinter]; exact Or.inr rfl
    have hvN : v ≠ N := fun h => hN i (by rw [← h]; exact hv.1)
    have hnvN : -v ≠ N := fun h => hN i (by rw [← h]; exact hnv.1)
    refine ⟨stereo N v, ?_, ?_, ?_, ?_⟩
    · rw [planeAntipode_stereo hvN]
      intro h
      exact hvv ((stereo N).injOn (mem_stereo_source.2 hvN) (mem_stereo_source.2 hnvN) h)
    · rw [planeAntipode_stereo hvN, planeCurve, planeCurve,
        ← (stereo N).injOn.image_inter (hsub i) (hsub j), hinter, image_pair]
    · exact hcv.stereo_image (hNK i) (hNK j) hvN
    · rw [planeAntipode_stereo hvN]
      exact hcnv.stereo_image (hNK i) (hNK j) hnvN

end PseudolineNOver3LowerBou
