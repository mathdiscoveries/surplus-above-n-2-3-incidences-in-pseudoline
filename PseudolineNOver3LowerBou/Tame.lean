/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Arrangement
public import PseudolineNOver3LowerBou.Straighten
public import Schoenflies.JordanSchoenflies

@[expose] public section

/-! # Every pseudoline is a line, up to a homeomorphism of the projective plane

`PseudolineTame`, one of the two inputs of step 4, is proved here (`pseudolineTame`): for any two
pseudolines `L₁`, `L₂` some homeomorphism of RP2 takes `L₁` onto `L₂`
(`exists_homeomorph_of_isPseudoline`), and `z = 0` is a pseudoline (`isPseudoline_lineZ`).

The proof works on the sphere. The preimage `J` of a pseudoline is a centrally symmetric loop.
Seen from a pole off `J` by stereographic projection, it is a Jordan curve of the plane, and the
preimage `U` of its inside is a side of `J` on the sphere. Because the complement of the
pseudoline is connected, the antipodal map takes `U` to the other side (`IsSphereSide`). The
matching of the two loops by their parameters is a homeomorphism `J₁ → J₂` that commutes with
the antipodal map (`loopMap`). The relative Jordan–Schoenflies theorem extends it over the closed
side `U₁ ∪ J₁`, and the antipodal map carries that extension over the other side
(`symmGlue`). The result is a homeomorphism of the sphere commuting with the antipodal map, and
it descends to RP2 (`descend`).

Uses the ported Jordan–Schoenflies theorem (`Schoenflies.closed_interior_extension`,
`Schoenflies.squareExtension`; github.com/alonamaloh/schoenflies-lean at 05a43d2, Apache-2.0), included
in this package. -/

open Set Topology Pointwise
open Schoenflies (Plane IsJordanCurve IsSeparating IsHomeoOn inside)

namespace PseudolineNOver3LowerBou

attribute [local instance] rp2_t2Space

/-! ## Matching two loops by their parameters -/

/-- The map from the loop `f` to the loop `g` that sends `f t` to `g t`. -/
noncomputable def loopMap (f g : ℝ → S2) (v : S2) : S2 := by
  classical
  exact if h : ∃ t ∈ Ico (0 : ℝ) 1, f t = v then g h.choose else v

section loopMap

variable {f g : ℝ → S2}

theorem loopMap_apply (hf : IsSphereLoop f) (hg : IsSphereLoop g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : loopMap f g (f t) = g t := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hex : ∃ s ∈ Ico (0 : ℝ) 1, f s = f t := by
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact ⟨0, h0, by rw [h1, hf.closes]⟩
    · exact ⟨t, ⟨ht.1, h1⟩, rfl⟩
  rw [loopMap, dite_eq_left hex]
  obtain ⟨hs, hfs⟩ := hex.choose_spec
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · have : hex.choose = 0 := hf.injOn hs h0 (by rw [hfs, h1, hf.closes])
    rw [this, hg.closes, h1]
  · rw [hf.injOn hs ⟨ht.1, h1⟩ hfs]

theorem loopMap_mem (hf : IsSphereLoop f) (hg : IsSphereLoop g) {v : S2}
    (hv : v ∈ f '' Icc 0 1) : loopMap f g v ∈ g '' Icc 0 1 := by
  obtain ⟨t, ht, rfl⟩ := hv
  rw [loopMap_apply hf hg ht]
  exact ⟨t, ht, rfl⟩

theorem loopMap_loopMap (hf : IsSphereLoop f) (hg : IsSphereLoop g) {v : S2}
    (hv : v ∈ f '' Icc 0 1) : loopMap g f (loopMap f g v) = v := by
  obtain ⟨t, ht, rfl⟩ := hv
  rw [loopMap_apply hf hg ht, loopMap_apply hg hf ht]

theorem continuousOn_loopMap (hf : IsSphereLoop f) (hg : IsSphereLoop g) :
    ContinuousOn (loopMap f g) (f '' Icc 0 1) := by
  refine continuousOn_iff_isClosed.2 fun Z hZ => ⟨f '' (Icc 0 1 ∩ g ⁻¹' Z), ?_, ?_⟩
  · have hc : IsCompact (Icc (0 : ℝ) 1 ∩ g ⁻¹' Z) :=
      isCompact_Icc.of_isClosed_subset
        (hg.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hZ) inter_subset_left
    exact (hc.image_of_continuousOn (hf.continuousOn.mono inter_subset_left)).isClosed
  · ext v
    simp only [mem_inter_iff, mem_preimage, mem_image]
    constructor
    · rintro ⟨hv, t, ht, rfl⟩
      rw [loopMap_apply hf hg ht] at hv
      exact ⟨⟨t, ⟨ht, hv⟩, rfl⟩, t, ht, rfl⟩
    · rintro ⟨⟨t, ⟨ht, hgt⟩, rfl⟩, -⟩
      exact ⟨by rwa [loopMap_apply hf hg ht], t, ht, rfl⟩

/-- Two loops whose second halves are the antipodal copies of their first halves are matched
compatibly with the antipodal map. -/
theorem loopMap_neg (hf : IsSphereLoop f) (hg : IsSphereLoop g)
    (hsf : ∀ t ∈ Icc (0 : ℝ) (1 / 2), f (t + 1 / 2) = -f t)
    (hsg : ∀ t ∈ Icc (0 : ℝ) (1 / 2), g (t + 1 / 2) = -g t) {v : S2}
    (hv : v ∈ f '' Icc 0 1) : loopMap f g (-v) = -loopMap f g v := by
  obtain ⟨t, ht, rfl⟩ := hv
  rw [loopMap_apply hf hg ht]
  rcases le_or_gt t (1 / 2) with h | h
  · have ht' : t + 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    rw [← hsf t ⟨ht.1, h⟩, loopMap_apply hf hg ht', hsg t ⟨ht.1, h⟩]
  · have hs : t - 1 / 2 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [ht.2]⟩
    have hs' : t - 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    have hft : f t = -f (t - 1 / 2) := by rw [← hsf _ hs]; congr 1; ring
    have hgt : g t = -g (t - 1 / 2) := by rw [← hsg _ hs]; congr 1; ring
    rw [hft, neg_neg, loopMap_apply hf hg hs', hgt, neg_neg]

end loopMap

/-! ## The two sides of a centrally symmetric curve on the sphere -/

/-- `U` is one side of the centrally symmetric curve `J`, and the antipodal map takes it to the
other side: the sphere is `U ∪ J ∪ -U`, disjointly. -/
structure IsSphereSide (J U : Set S2) : Prop where
  isCompact : IsCompact (U ∪ J)
  notMem : ∀ v ∈ U, v ∉ J
  neg_mem : ∀ v ∈ J, -v ∈ J
  neg_notMem : ∀ v ∈ U, -v ∉ U
  cover : ∀ v, v ∈ U ∨ v ∈ J ∨ -v ∈ U

theorem IsSphereSide.neg_mem_of_notMem {J U : Set S2} (h : IsSphereSide J U) {v : S2}
    (hv : v ∉ U ∪ J) : -v ∈ U := by
  rcases h.cover v with h1 | h1 | h1
  · exact absurd (Or.inl h1) hv
  · exact absurd (Or.inr h1) hv
  · exact h1

/-- **A side of the preimage of a pseudoline.** An open connected set `U` off the curve whose
union with the curve is compact, and which misses some point off the curve, is a side: since the
complement of the pseudoline is connected, the antipodal map takes `U` to the rest. -/
theorem isSphereSide_of {L : Set RP2} (hL : IsPseudoline L) {U : Set S2} (hUo : IsOpen U)
    (hUc : IsConnected U) (hUJ : ∀ v ∈ U, v ∉ proj ⁻¹' L) (hK : IsCompact (U ∪ proj ⁻¹' L))
    {N : S2} (hN : proj N ∉ L) (hNU : N ∉ U) : IsSphereSide (proj ⁻¹' L) U := by
  have hneg : ∀ v ∈ proj ⁻¹' L, -v ∈ proj ⁻¹' L := fun v hv => by
    simp only [mem_preimage, proj_neg] at hv ⊢; exact hv
  have hcov : ∀ v, proj v ∉ L → v ∈ U ∨ -v ∈ U := by
    have hou : IsOpen (proj '' U) := isOpenMap_proj U hUo
    have hov : IsOpen (proj '' (U ∪ proj ⁻¹' L))ᶜ :=
      (hK.image continuous_proj).isClosed.isOpen_compl
    have hsub : Lᶜ ⊆ proj '' U ∪ (proj '' (U ∪ proj ⁻¹' L))ᶜ := by
      intro p hp
      by_cases h : p ∈ proj '' (U ∪ proj ⁻¹' L)
      · obtain ⟨u, hu, rfl⟩ := h
        rcases hu with hu | hu
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact absurd hu hp
      · exact Or.inr h
    obtain ⟨u, hu⟩ := hUc.nonempty
    have h1 : (Lᶜ ∩ proj '' U).Nonempty := ⟨proj u, hUJ u hu, u, hu, rfl⟩
    have key : ¬ (Lᶜ ∩ (proj '' (U ∪ proj ⁻¹' L))ᶜ).Nonempty := by
      intro h2
      obtain ⟨p, -, ⟨w, hw, rfl⟩, hp⟩ := hL.2.isPreconnected _ _ hou hov hsub h1 h2
      exact hp ⟨w, Or.inl hw, rfl⟩
    intro v hv
    have hpv : proj v ∈ proj '' (U ∪ proj ⁻¹' L) := by
      by_contra h
      exact key ⟨proj v, hv, h⟩
    obtain ⟨w, hw, hwv⟩ := hpv
    rcases hw with hw | hw
    · rcases proj_eq_proj_iff.1 hwv with h | h
      · exact Or.inl (h ▸ hw)
      · exact Or.inr (by rw [h, neg_neg]; exact hw)
    · exact absurd (show proj v ∈ L by rw [← hwv]; exact hw) hv
  have hneg_notMem : ∀ v ∈ U, -v ∉ U := by
    intro v hv hnv
    have hpc : IsPreconnected ((fun w : S2 => -w) '' U) :=
      hUc.isPreconnected.image _ continuous_neg.continuousOn
    have hsub : (fun w : S2 => -w) '' U ⊆ U ∪ (U ∪ proj ⁻¹' L)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      by_cases h1 : -w ∈ U
      · exact Or.inl h1
      · refine Or.inr fun h2 => ?_
        rcases h2 with h2 | h2
        · exact h1 h2
        · exact hUJ w hw (by simpa using hneg _ h2)
    have hdisj : Disjoint U (U ∪ proj ⁻¹' L)ᶜ :=
      Disjoint.mono_left subset_union_left disjoint_compl_right
    have hle : (fun w : S2 => -w) '' U ⊆ U :=
      hpc.subset_left_of_subset_union hUo hK.isClosed.isOpen_compl hdisj hsub
        ⟨-v, ⟨v, hv, rfl⟩, hnv⟩
    rcases hcov N hN with h | h
    · exact hNU h
    · exact hNU (by simpa using hle ⟨-N, h, rfl⟩)
  refine ⟨hK, hUJ, hneg, hneg_notMem, fun v => ?_⟩
  by_cases hv : proj v ∈ L
  · exact Or.inr (Or.inl hv)
  · rcases hcov v hv with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- The side of the preimage of `L` given by the inside of its stereographic image. -/
noncomputable def sphereSide (N : S2) (L : Set RP2) : Set S2 :=
  (stereo N).symm '' inside (planeCurve N L)

theorem planeCurve_isJordanCurve {L : Set RP2} {f : ℝ → S2} (hf : IsSphereLoop f)
    (himg : f '' Icc 0 1 = proj ⁻¹' L) {N : S2} (hN : proj N ∉ L) :
    IsJordanCurve (planeCurve N L) := by
  have := hf.isJordanCurve_stereo (N := N) (by rw [himg]; exact hN)
  rwa [himg] at this

theorem ne_of_mem_preimage {L : Set RP2} {N : S2} (hN : proj N ∉ L) {v : S2}
    (hv : v ∈ proj ⁻¹' L) : v ≠ N := fun h => hN (h ▸ hv)

theorem symm_image_planeCurve {L : Set RP2} {N : S2} (hN : proj N ∉ L) :
    (stereo N).symm '' planeCurve N L = proj ⁻¹' L := by
  ext v
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [stereo_symm_stereo (ne_of_mem_preimage hN hw)]
    exact hw
  · intro hv
    exact ⟨stereo N v, ⟨v, hv, rfl⟩, stereo_symm_stereo (ne_of_mem_preimage hN hv)⟩

theorem symm_mem_preimage_iff {L : Set RP2} {N : S2} (hN : proj N ∉ L) (z : Plane) :
    (stereo N).symm z ∈ proj ⁻¹' L ↔ z ∈ planeCurve N L := by
  rw [planeCurve, stereo_image_eq_preimage (fun h => hN h)]
  rfl

/-- The closed side, read in the plane: a point of `U ∪ J` is off the pole and lands in the
closed inside. -/
theorem stereo_mem_of_mem_closedSide {L : Set RP2} {N : S2} (hN : proj N ∉ L) {v : S2}
    (hv : v ∈ sphereSide N L ∪ proj ⁻¹' L) :
    v ≠ N ∧ stereo N v ∈ planeCurve N L ∪ inside (planeCurve N L) := by
  rcases hv with ⟨z, hz, rfl⟩ | hv
  · exact ⟨stereo_symm_ne N z, Or.inr (by rw [stereo_stereo_symm]; exact hz)⟩
  · exact ⟨ne_of_mem_preimage hN hv, Or.inl ⟨v, hv, rfl⟩⟩

theorem isSphereSide_sphereSide {L : Set RP2} (hL : IsPseudoline L) {f : ℝ → S2}
    (hf : IsSphereLoop f) (himg : f '' Icc 0 1 = proj ⁻¹' L) {N : S2} (hN : proj N ∉ L) :
    IsSphereSide (proj ⁻¹' L) (sphereSide N L) := by
  have hC := planeCurve_isJordanCurve hf himg hN
  have hS : IsSeparating (planeCurve N L) := Schoenflies.jordan_curve_theorem hC
  have hcpt : IsCompact (planeCurve N L ∪ inside (planeCurve N L)) :=
    Metric.isCompact_of_isClosed_isBounded (Schoenflies.isClosed_union_inside hS)
      (hC.isCompact.isBounded.union hS.isBounded_inside)
  refine isSphereSide_of hL ?_ ?_ ?_ ?_ hN ?_
  · exact (stereo N).symm.isOpen_image_of_subset_source hS.isOpen_inside
      (by rw [OpenPartialHomeomorph.symm_source, stereo_target]; exact subset_univ _)
  · exact hS.isConnected_inside.image _ (continuous_stereo_symm N).continuousOn
  · rintro _ ⟨z, hz, rfl⟩ hzJ
    rw [symm_mem_preimage_iff hN] at hzJ
    exact Set.disjoint_left.1 (Schoenflies.disjoint_curve_inside _) hzJ hz
  · have : sphereSide N L ∪ proj ⁻¹' L =
        (stereo N).symm '' (planeCurve N L ∪ inside (planeCurve N L)) := by
      rw [image_union, symm_image_planeCurve hN, union_comm]; rfl
    rw [this]
    exact hcpt.image (continuous_stereo_symm N)
  · rintro ⟨z, -, hz⟩
    exact stereo_symm_ne N z hz

/-! ## Gluing a map of one closed side with its antipodal copy -/

/-- `θ` on `K`, and its antipodal copy `v ↦ -θ (-v)` off `K`. -/
noncomputable def symmGlue (K : Set S2) (θ : S2 → S2) (v : S2) : S2 := by
  classical
  exact if v ∈ K then θ v else -θ (-v)

theorem symmGlue_of_mem {K : Set S2} {θ : S2 → S2} {v : S2} (hv : v ∈ K) :
    symmGlue K θ v = θ v := by
  rw [symmGlue, ite_eq_left hv]

theorem symmGlue_of_notMem {K : Set S2} {θ : S2 → S2} {v : S2} (hv : v ∉ K) :
    symmGlue K θ v = -θ (-v) := by
  rw [symmGlue, ite_eq_right hv]

section glue

variable {J U J₂ U₂ : Set S2} {θ θ' : S2 → S2}

theorem IsSphereSide.mem_curve_of_neg_mem {J U : Set S2} (h : IsSphereSide J U) {v : S2}
    (hv : v ∈ U ∪ J) (hnv : -v ∈ U ∪ J) : v ∈ J := by
  rcases hv with hv | hv
  · rcases hnv with hnv | hnv
    · exact absurd hnv (h.neg_notMem v hv)
    · exact absurd (by simpa using h.neg_mem _ hnv) (h.notMem v hv)
  · exact hv

theorem continuous_symmGlue (h : IsSphereSide J U) (hc : ContinuousOn θ (U ∪ J))
    (hneg : ∀ v ∈ J, θ (-v) = -θ v) : Continuous (symmGlue (U ∪ J) θ) := by
  classical
  have hK : IsClosed (U ∪ J) := h.isCompact.isClosed
  have hnegK : IsClosed {v : S2 | -v ∈ U ∪ J} := hK.preimage continuous_neg
  have hcl : closure (U ∪ J)ᶜ ⊆ {v : S2 | -v ∈ U ∪ J} :=
    closure_minimal (fun v hv => Or.inl (h.neg_mem_of_notMem hv)) hnegK
  have e : symmGlue (U ∪ J) θ = fun v => if v ∈ U ∪ J then θ v else -θ (-v) := by
    funext v
    by_cases hv : v ∈ U ∪ J
    · rw [symmGlue_of_mem hv, ite_eq_left hv]
    · rw [symmGlue_of_notMem hv, ite_eq_right hv]
  rw [e]
  refine continuous_if (fun v hv => ?_) ?_ ?_
  · rw [ofPred_mem_eq, frontier_eq_closure_inter_closure, hK.closure_eq] at hv
    have hvJ := h.mem_curve_of_neg_mem hv.1 (hcl hv.2)
    rw [hneg v hvJ, neg_neg]
  · rw [ofPred_mem_eq, hK.closure_eq]; exact hc
  · exact (hc.comp continuous_neg.continuousOn fun v hv => hcl hv).neg

theorem symmGlue_neg (h : IsSphereSide J U) (hneg : ∀ v ∈ J, θ (-v) = -θ v) (v : S2) :
    symmGlue (U ∪ J) θ (-v) = -symmGlue (U ∪ J) θ v := by
  by_cases hv : v ∈ U ∪ J
  · rw [symmGlue_of_mem hv]
    rcases hv with hv | hv
    · have hnv : -v ∉ U ∪ J := fun hnv =>
        h.notMem v hv (h.mem_curve_of_neg_mem (Or.inl hv) hnv)
      rw [symmGlue_of_notMem hnv, neg_neg]
    · rw [symmGlue_of_mem (Or.inr (h.neg_mem v hv)), hneg v hv]
  · have hnv := h.neg_mem_of_notMem hv
    rw [symmGlue_of_notMem hv, symmGlue_of_mem (Or.inl hnv), neg_neg]

theorem symmGlue_symmGlue (h₂ : IsSphereSide J₂ U₂) (h : IsSphereSide J U)
    (hU : MapsTo θ U U₂) (hK : ∀ v ∈ U ∪ J, θ v ∈ U₂ ∪ J₂)
    (hinv : ∀ v ∈ U ∪ J, θ' (θ v) = v) (v : S2) :
    symmGlue (U₂ ∪ J₂) θ' (symmGlue (U ∪ J) θ v) = v := by
  by_cases hv : v ∈ U ∪ J
  · rw [symmGlue_of_mem hv, symmGlue_of_mem (hK v hv), hinv v hv]
  · have hnv := h.neg_mem_of_notMem hv
    have hθ : θ (-v) ∈ U₂ := hU hnv
    have hn : -θ (-v) ∉ U₂ ∪ J₂ := by
      rintro (h1 | h1)
      · exact h₂.neg_notMem _ hθ h1
      · exact h₂.notMem _ hθ (by simpa using h₂.neg_mem _ h1)
    rw [symmGlue_of_notMem hv, symmGlue_of_notMem hn, neg_neg, hinv _ (Or.inl hnv), neg_neg]

/-- **Gluing.** A homeomorphism between the closed sides `U₁ ∪ J₁` and `U₂ ∪ J₂`, taking the
sides to the sides and the curves to the curves, and commuting with the antipodal map on `J₁`,
extends to a homeomorphism of the sphere commuting with the antipodal map. -/
theorem exists_symm_homeomorph (h₁ : IsSphereSide J U) (h₂ : IsSphereSide J₂ U₂)
    (hc : ContinuousOn θ (U ∪ J)) (hc' : ContinuousOn θ' (U₂ ∪ J₂))
    (hU : MapsTo θ U U₂) (hU' : MapsTo θ' U₂ U) (hJ : MapsTo θ J J₂) (hJ' : MapsTo θ' J₂ J)
    (hinv : ∀ v ∈ U ∪ J, θ' (θ v) = v) (hinv' : ∀ w ∈ U₂ ∪ J₂, θ (θ' w) = w)
    (hneg : ∀ v ∈ J, θ (-v) = -θ v) :
    ∃ Θ : S2 ≃ₜ S2, (∀ v, Θ (-v) = -Θ v) ∧ Θ '' J = J₂ := by
  have hneg' : ∀ w ∈ J₂, θ' (-w) = -θ' w := by
    intro w hw
    have hv : θ' w ∈ J := hJ' hw
    have e : -w = θ (-θ' w) := by rw [hneg _ hv, hinv' w (Or.inr hw)]
    rw [e, hinv _ (Or.inr (h₁.neg_mem _ hv))]
  have hK : ∀ v ∈ U ∪ J, θ v ∈ U₂ ∪ J₂ := by
    rintro v (hv | hv)
    · exact Or.inl (hU hv)
    · exact Or.inr (hJ hv)
  have hK' : ∀ w ∈ U₂ ∪ J₂, θ' w ∈ U ∪ J := by
    rintro w (hw | hw)
    · exact Or.inl (hU' hw)
    · exact Or.inr (hJ' hw)
  let Θ : S2 ≃ₜ S2 :=
    { toFun := symmGlue (U ∪ J) θ
      invFun := symmGlue (U₂ ∪ J₂) θ'
      left_inv := symmGlue_symmGlue h₂ h₁ hU hK hinv
      right_inv := symmGlue_symmGlue h₁ h₂ hU' hK' hinv'
      continuous_toFun := continuous_symmGlue h₁ hc hneg
      continuous_invFun := continuous_symmGlue h₂ hc' hneg' }
  refine ⟨Θ, symmGlue_neg h₁ hneg, ?_⟩
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    show symmGlue (U ∪ J) θ v ∈ J₂
    rw [symmGlue_of_mem (Or.inr hv)]
    exact hJ hv
  · intro hw
    refine ⟨θ' w, hJ' hw, ?_⟩
    show symmGlue (U ∪ J) θ (θ' w) = w
    rw [symmGlue_of_mem (Or.inr (hJ' hw)), hinv' w (Or.inr hw)]

end glue

/-! ## The extension through the plane -/

/-- The loop matching read in the planes of two stereographic projections. -/
noncomputable def planeLoopMap (N₁ N₂ : S2) (f₁ f₂ : ℝ → S2) (z : Plane) : Plane :=
  stereo N₂ (loopMap f₁ f₂ ((stereo N₁).symm z))

/-- A plane map read on the sphere through two stereographic projections. -/
noncomputable def stereoConj (N₁ N₂ : S2) (F : Plane → Plane) (v : S2) : S2 :=
  (stereo N₂).symm (F (stereo N₁ v))

section stereo

variable {L₁ L₂ : Set RP2} {f₁ f₂ : ℝ → S2} {N₁ N₂ : S2}

theorem planeLoopMap_stereo (hN₁ : proj N₁ ∉ L₁) {v : S2} (hv : v ∈ proj ⁻¹' L₁) :
    planeLoopMap N₁ N₂ f₁ f₂ (stereo N₁ v) = stereo N₂ (loopMap f₁ f₂ v) := by
  rw [planeLoopMap, stereo_symm_stereo (ne_of_mem_preimage hN₁ hv)]

theorem loopMap_mem_preimage (hf₁ : IsSphereLoop f₁) (hf₂ : IsSphereLoop f₂)
    (himg₁ : f₁ '' Icc 0 1 = proj ⁻¹' L₁) (himg₂ : f₂ '' Icc 0 1 = proj ⁻¹' L₂) {v : S2}
    (hv : v ∈ proj ⁻¹' L₁) : loopMap f₁ f₂ v ∈ proj ⁻¹' L₂ := by
  rw [← himg₂]; exact loopMap_mem hf₁ hf₂ (by rw [himg₁]; exact hv)

theorem isHomeoOn_planeLoopMap (hf₁ : IsSphereLoop f₁) (hf₂ : IsSphereLoop f₂)
    (himg₁ : f₁ '' Icc 0 1 = proj ⁻¹' L₁) (himg₂ : f₂ '' Icc 0 1 = proj ⁻¹' L₂)
    (hN₁ : proj N₁ ∉ L₁) (hN₂ : proj N₂ ∉ L₂) :
    IsHomeoOn (planeLoopMap N₁ N₂ f₁ f₂) (planeLoopMap N₂ N₁ f₂ f₁)
      (planeCurve N₁ L₁) (planeCurve N₂ L₂) := by
  have hmaps : ∀ {L L' : Set RP2} {f f' : ℝ → S2} {N N' : S2}, IsSphereLoop f →
      IsSphereLoop f' → f '' Icc 0 1 = proj ⁻¹' L → f' '' Icc 0 1 = proj ⁻¹' L' →
      proj N ∉ L → proj N' ∉ L' →
      MapsTo (planeLoopMap N N' f f') (planeCurve N L) (planeCurve N' L') := by
    rintro L L' f f' N N' hf hf' himg himg' hN hN' _ ⟨v, hv, rfl⟩
    rw [planeLoopMap_stereo hN hv]
    exact ⟨_, loopMap_mem_preimage hf hf' himg himg' hv, rfl⟩
  have hcont : ∀ {L L' : Set RP2} {f f' : ℝ → S2} {N N' : S2}, IsSphereLoop f →
      IsSphereLoop f' → f '' Icc 0 1 = proj ⁻¹' L → f' '' Icc 0 1 = proj ⁻¹' L' →
      proj N ∉ L → proj N' ∉ L' →
      ContinuousOn (planeLoopMap N N' f f') (planeCurve N L) := by
    intro L L' f f' N N' hf hf' himg himg' hN hN'
    have h1 : MapsTo (stereo N).symm (planeCurve N L) (f '' Icc 0 1) := fun z hz => by
      rw [himg, symm_mem_preimage_iff hN]; exact hz
    have h2 : MapsTo (fun z => loopMap f f' ((stereo N).symm z)) (planeCurve N L)
        (stereo N').source := fun z hz =>
      mem_stereo_source.2 (ne_of_mem_preimage hN'
        (loopMap_mem_preimage hf hf' himg himg' (by rw [← himg]; exact h1 hz)))
    exact (stereo N').continuousOn.comp
      ((continuousOn_loopMap hf hf').comp (continuous_stereo_symm N).continuousOn h1) h2
  have hinv : ∀ {L L' : Set RP2} {f f' : ℝ → S2} {N N' : S2}, IsSphereLoop f →
      IsSphereLoop f' → f '' Icc 0 1 = proj ⁻¹' L → f' '' Icc 0 1 = proj ⁻¹' L' →
      proj N ∉ L → proj N' ∉ L' →
      LeftInvOn (planeLoopMap N' N f' f) (planeLoopMap N N' f f') (planeCurve N L) := by
    rintro L L' f f' N N' hf hf' himg himg' hN hN' _ ⟨v, hv, rfl⟩
    have hw := loopMap_mem_preimage hf hf' himg himg' hv
    rw [planeLoopMap_stereo hN hv,
      planeLoopMap_stereo hN' hw,
      loopMap_loopMap hf hf' (by rw [himg]; exact hv)]
  exact ⟨hmaps hf₁ hf₂ himg₁ himg₂ hN₁ hN₂, hmaps hf₂ hf₁ himg₂ himg₁ hN₂ hN₁,
    hcont hf₁ hf₂ himg₁ himg₂ hN₁ hN₂, hcont hf₂ hf₁ himg₂ himg₁ hN₂ hN₁,
    hinv hf₁ hf₂ himg₁ himg₂ hN₁ hN₂, hinv hf₂ hf₁ himg₂ himg₁ hN₂ hN₁⟩

/-- **One half of the extension.** A homeomorphism `F` of the closed insides that extends the
loop matching, read on the sphere, maps the closed side `U₁ ∪ J₁` continuously, sides to sides,
equal to the loop matching on the curve, and inverted by `G` read the same way. -/
theorem stereoConj_half (hf₁ : IsSphereLoop f₁) (hf₂ : IsSphereLoop f₂)
    (himg₁ : f₁ '' Icc 0 1 = proj ⁻¹' L₁) (himg₂ : f₂ '' Icc 0 1 = proj ⁻¹' L₂)
    (hN₁ : proj N₁ ∉ L₁) (hN₂ : proj N₂ ∉ L₂) {F G : Plane → Plane}
    (hFG : IsHomeoOn F G (planeCurve N₁ L₁ ∪ inside (planeCurve N₁ L₁))
      (planeCurve N₂ L₂ ∪ inside (planeCurve N₂ L₂)))
    (hFb : EqOn F (planeLoopMap N₁ N₂ f₁ f₂) (planeCurve N₁ L₁))
    (hFin : F '' inside (planeCurve N₁ L₁) = inside (planeCurve N₂ L₂)) :
    ContinuousOn (stereoConj N₁ N₂ F) (sphereSide N₁ L₁ ∪ proj ⁻¹' L₁) ∧
      MapsTo (stereoConj N₁ N₂ F) (sphereSide N₁ L₁) (sphereSide N₂ L₂) ∧
      (∀ v ∈ proj ⁻¹' L₁, stereoConj N₁ N₂ F v = loopMap f₁ f₂ v) ∧
      ∀ v ∈ sphereSide N₁ L₁ ∪ proj ⁻¹' L₁,
        stereoConj N₂ N₁ G (stereoConj N₁ N₂ F v) = v := by
  have hsrc : MapsTo (stereo N₁) (sphereSide N₁ L₁ ∪ proj ⁻¹' L₁)
      (planeCurve N₁ L₁ ∪ inside (planeCurve N₁ L₁)) := fun v hv =>
    (stereo_mem_of_mem_closedSide hN₁ hv).2
  refine ⟨?_, ?_, fun v hv => ?_, fun v hv => ?_⟩
  · exact (continuous_stereo_symm N₂).comp_continuousOn
      (hFG.continuousOn.comp ((stereo N₁).continuousOn.mono fun v hv =>
        mem_stereo_source.2 (stereo_mem_of_mem_closedSide hN₁ hv).1) hsrc)
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨F z, ?_, ?_⟩
    · rw [← hFin]; exact mem_image_of_mem F hz
    · rw [stereoConj, stereo_stereo_symm]
  · have hw := loopMap_mem_preimage hf₁ hf₂ himg₁ himg₂ hv
    rw [stereoConj, hFb ⟨v, hv, rfl⟩, planeLoopMap_stereo hN₁ hv,
      stereo_symm_stereo (ne_of_mem_preimage hN₂ hw)]
  · rw [stereoConj, stereoConj, stereo_stereo_symm, hFG.invOn.1 (hsrc hv),
      stereo_symm_stereo (stereo_mem_of_mem_closedSide hN₁ hv).1]

end stereo

/-! ## Two pseudolines -/

/-- **Any two pseudolines are matched by a homeomorphism of the sphere** that commutes with the
antipodal map and takes the preimage of one onto the preimage of the other. -/
theorem exists_sphere_homeomorph {L₁ L₂ : Set RP2} (hL₁ : IsPseudoline L₁)
    (hL₂ : IsPseudoline L₂) :
    ∃ Θ : S2 ≃ₜ S2, (∀ v, Θ (-v) = -Θ v) ∧ Θ '' (proj ⁻¹' L₁) = proj ⁻¹' L₂ := by
  obtain ⟨f₁, -, hf₁, himg₁, hs₁⟩ := hL₁.exists_sphere_lift
  obtain ⟨f₂, -, hf₂, himg₂, hs₂⟩ := hL₂.exists_sphere_lift
  obtain ⟨p₁, hp₁⟩ := hL₁.2.nonempty
  obtain ⟨p₂, hp₂⟩ := hL₂.2.nonempty
  obtain ⟨N₁, rfl⟩ := proj_surjective p₁
  obtain ⟨N₂, rfl⟩ := proj_surjective p₂
  have hC₁ := planeCurve_isJordanCurve hf₁ himg₁ hp₁
  have hC₂ := planeCurve_isJordanCurve hf₂ himg₂ hp₂
  have hb := isHomeoOn_planeLoopMap hf₁ hf₂ himg₁ himg₂ hp₁ hp₂
  obtain ⟨F, G, hFG, hFb⟩ :=
    Schoenflies.closed_interior_extension Schoenflies.squareExtension hC₁ hC₂ hb
  have hFin : F '' inside (planeCurve N₁ L₁) = inside (planeCurve N₂ L₂) :=
    Schoenflies.image_inside_eq hFG hFb hb.image_eq
  have hGb : EqOn G (planeLoopMap N₂ N₁ f₂ f₁) (planeCurve N₂ L₂) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hb.image_eq.symm ▸ hw
    rw [← hFb hz, hFG.invOn.1 (Or.inl hz), hFb hz, hb.invOn.1 hz]
  have hGin : G '' inside (planeCurve N₂ L₂) = inside (planeCurve N₁ L₁) :=
    Schoenflies.image_inside_eq hFG.symm hGb hb.symm.image_eq
  obtain ⟨hc, hU, hJ, hinv⟩ :=
    stereoConj_half hf₁ hf₂ himg₁ himg₂ hp₁ hp₂ hFG hFb hFin
  obtain ⟨hc', hU', hJ', hinv'⟩ :=
    stereoConj_half hf₂ hf₁ himg₂ himg₁ hp₂ hp₁ hFG.symm hGb hGin
  refine exists_symm_homeomorph (isSphereSide_sphereSide hL₁ hf₁ himg₁ hp₁)
    (isSphereSide_sphereSide hL₂ hf₂ himg₂ hp₂) hc hc' hU hU' (fun v hv => ?_)
    (fun w hw => ?_) hinv hinv' (fun v hv => ?_)
  · rw [hJ v hv]; exact loopMap_mem_preimage hf₁ hf₂ himg₁ himg₂ hv
  · rw [hJ' w hw]; exact loopMap_mem_preimage hf₂ hf₁ himg₂ himg₁ hw
  · have hnv : -v ∈ proj ⁻¹' L₁ := by
      simp only [mem_preimage, proj_neg] at hv ⊢; exact hv
    rw [hJ v hv, hJ _ hnv]
    exact loopMap_neg hf₁ hf₂ hs₁ hs₂ (by rw [himg₁]; exact hv)

/-! ## Down to the projective plane -/

/-- A map of the sphere commuting with the antipodal map, read on RP2. -/
noncomputable def descend (Θ : S2 → S2) (p : RP2) : RP2 :=
  proj (Θ (Function.surjInv proj_surjective p))

theorem descend_proj {Θ : S2 → S2} (hΘ : ∀ v, Θ (-v) = -Θ v) (v : S2) :
    descend Θ (proj v) = proj (Θ v) := by
  rw [descend]
  have h := Function.surjInv_eq proj_surjective (proj v)
  generalize Function.surjInv proj_surjective (proj v) = s at h ⊢
  rcases proj_eq_proj_iff.1 h with h1 | h1
  · rw [h1]
  · rw [h1, hΘ, proj_neg]

theorem continuous_descend {Θ : S2 → S2} (hΘ : ∀ v, Θ (-v) = -Θ v) (hc : Continuous Θ) :
    Continuous (descend Θ) := by
  rw [isQuotientMap_proj.continuous_iff]
  have : descend Θ ∘ proj = proj ∘ Θ := funext fun v => descend_proj hΘ v
  rw [this]
  exact continuous_proj.comp hc

/-- **Any two pseudolines are matched by a homeomorphism of the projective plane.** -/
theorem exists_homeomorph_of_isPseudoline {L₁ L₂ : Set RP2} (hL₁ : IsPseudoline L₁)
    (hL₂ : IsPseudoline L₂) : ∃ Φ : RP2 ≃ₜ RP2, Φ '' L₁ = L₂ := by
  obtain ⟨Θ, hΘ, himg⟩ := exists_sphere_homeomorph hL₁ hL₂
  have hΘ' : ∀ w, Θ.symm (-w) = -Θ.symm w := fun w => by
    rw [Homeomorph.symm_apply_eq, hΘ, Homeomorph.apply_symm_apply]
  let Φ : RP2 ≃ₜ RP2 :=
    { toFun := descend Θ
      invFun := descend Θ.symm
      left_inv := fun p => by
        obtain ⟨v, rfl⟩ := proj_surjective p
        rw [descend_proj hΘ, descend_proj hΘ', Homeomorph.symm_apply_apply]
      right_inv := fun p => by
        obtain ⟨v, rfl⟩ := proj_surjective p
        rw [descend_proj hΘ', descend_proj hΘ, Homeomorph.apply_symm_apply]
      continuous_toFun := continuous_descend hΘ Θ.continuous
      continuous_invFun := continuous_descend hΘ' Θ.symm.continuous }
  refine ⟨Φ, ?_⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨v, rfl⟩ := proj_surjective p
    show descend Θ (proj v) ∈ L₂
    rw [descend_proj hΘ]
    have : Θ v ∈ proj ⁻¹' L₂ := by rw [← himg]; exact mem_image_of_mem Θ hp
    exact this
  · intro hq
    obtain ⟨w, rfl⟩ := proj_surjective q
    have hw : w ∈ Θ '' (proj ⁻¹' L₁) := by rw [himg]; exact hq
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨proj v, hv, descend_proj hΘ v⟩

/-! ## The line `z = 0` -/

theorem cos_sin_ne (θ : ℝ) : ![Real.cos θ, Real.sin θ, 0] ≠ 0 := by
  intro h
  have h1 : Real.cos θ = 0 := by simpa using congrFun h 0
  have h2 : Real.sin θ = 0 := by simpa using congrFun h 1
  have := Real.sin_sq_add_cos_sq θ
  rw [h1, h2] at this
  norm_num at this

theorem isSimpleClosedCurve_lineZ : IsSimpleClosedCurve lineZ := by
  refine ⟨fun x => pt _ (cos_sin_ne (Real.pi * x)), ?_, ?_, ?_, ?_⟩
  · refine (continuous_point ?_ _).continuousOn
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · refine (represents_mk _ (cos_sin_ne (Real.pi * 0))).unique
      ((represents_mk _ (cos_sin_ne (Real.pi * 1))).of_smul (c := -1) (by norm_num) ?_)
    ext i
    fin_cases i <;> simp
  · rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ h
    have h1 := represents_mk _ (cos_sin_ne (Real.pi * x))
    have h2 : Represents _ (pt _ (cos_sin_ne (Real.pi * x))) :=
      ⟨cos_sin_ne (Real.pi * y), h.symm⟩
    obtain ⟨c, -, hc⟩ := h1.exists_smul h2
    have e1 : Real.cos (Real.pi * x) = c * Real.cos (Real.pi * y) := by
      simpa using congrFun hc 0
    have e2 : Real.sin (Real.pi * x) = c * Real.sin (Real.pi * y) := by
      simpa using congrFun hc 1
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
      simp [dot]
    · intro hp
      obtain ⟨v, hv⟩ := exists_represents p
      have h0 : v 2 = 0 := by
        have := (mem_line hv).1 hp
        simpa [dot] using this
      have hz : (⟨v 0, v 1⟩ : ℂ) ≠ 0 := by
        intro h
        have h1 : v 0 = 0 := congrArg Complex.re h
        have h2 : v 1 = 0 := congrArg Complex.im h
        refine hv.ne_zero ?_
        ext i
        fin_cases i
        · exact h1
        · exact h2
        · exact h0
      have c1 : ‖(⟨v 0, v 1⟩ : ℂ)‖ * Real.cos (Complex.arg ⟨v 0, v 1⟩) = v 0 :=
        Complex.norm_mul_cos_arg _
      have c2 : ‖(⟨v 0, v 1⟩ : ℂ)‖ * Real.sin (Complex.arg ⟨v 0, v 1⟩) = v 1 :=
        Complex.norm_mul_sin_arg _
      have hr := norm_ne_zero_iff.2 hz
      have hle : Complex.arg ⟨v 0, v 1⟩ ≤ Real.pi := Complex.arg_le_pi _
      have hlt : -Real.pi < Complex.arg ⟨v 0, v 1⟩ := Complex.neg_pi_lt_arg _
      generalize ‖(⟨v 0, v 1⟩ : ℂ)‖ = r at c1 c2 hr
      generalize Complex.arg ⟨v 0, v 1⟩ = θ at c1 c2 hle hlt
      have hpi := Real.pi_pos
      have k1 : Real.cos θ = r⁻¹ * v 0 := by rw [← c1]; field_simp
      have k2 : Real.sin θ = r⁻¹ * v 1 := by rw [← c2]; field_simp
      rcases le_or_gt 0 θ with h | h
      · refine ⟨θ / Real.pi, ⟨by positivity, (div_le_one hpi).2 hle⟩, ?_⟩
        refine (represents_mk _ _).unique (hv.of_smul (c := r⁻¹) (inv_ne_zero hr) ?_)
        have e : Real.pi * (θ / Real.pi) = θ := by field_simp
        rw [e, k1, k2]
        ext i
        fin_cases i
        · simp
        · simp
        · simp [h0]
      · refine ⟨(θ + Real.pi) / Real.pi, ⟨div_nonneg (by linarith) hpi.le,
          (div_le_one hpi).2 (by linarith)⟩, ?_⟩
        refine (represents_mk _ _).unique (hv.of_smul (c := -r⁻¹)
          (neg_ne_zero.2 (inv_ne_zero hr)) ?_)
        have e : Real.pi * ((θ + Real.pi) / Real.pi) = θ + Real.pi := by field_simp
        rw [e, Real.cos_add_pi, Real.sin_add_pi, k1, k2]
        ext i
        fin_cases i
        · simp
        · simp
        · simp [h0]

theorem isPseudoline_lineZ : IsPseudoline lineZ :=
  ⟨isSimpleClosedCurve_lineZ, isConnected_compl_line (by simp [dot])⟩

/-! ## Step 4 -/

/-- **`PseudolineTame` holds**: every pseudoline is the image of `z = 0` under a homeomorphism
of RP2 (in the direction the definition asks: a homeomorphism takes it onto `z = 0`). -/
theorem pseudolineTame : PseudolineTame := fun _ hL =>
  exists_homeomorph_of_isPseudoline hL isPseudoline_lineZ

/-- **Step 4 from the planar star straightening alone.** -/
theorem lineAtInfinity_of_plane (h : PlaneStarStraightening) : LineAtInfinityTheorem :=
  lineAtInfinity_of_tame_of_plane pseudolineTame h

/-- **Step 4 from the one-curve planar step alone.** -/
theorem lineAtInfinity_of_oneStep (h : PlaneOneStep) : LineAtInfinityTheorem :=
  lineAtInfinity_of_tame_of_oneStep pseudolineTame h

end PseudolineNOver3LowerBou
