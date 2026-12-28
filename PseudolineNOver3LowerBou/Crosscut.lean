/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Schoenflies.JordanSchoenflies
public import Schoenflies.GeneralCrosscut
public import Schoenflies.ArcCollars
public import Schoenflies.ModelCurve
public import Mathlib.Topology.LocallyFinite

@[expose] public section

/-! # Crosscuts of a Jordan domain, for arcs that need not be polygonal

The ported Schoenflies library proves the crosscut theorem for polygonal crosscuts
(`Schoenflies.general_crosscut`). With the relative Jordan–Schoenflies theorem it holds for
every arc: a homeomorphism of the plane first makes the crosscut a segment
(`crosscut_cells_of_arc`). From it, any two crosscuts of a Jordan domain with the same
endpoints are matched by a homeomorphism of the plane that moves no point off the open domain
(`exists_homeomorph_crosscut`).

Uses the ported Jordan–Schoenflies library (github.com/alonamaloh/schoenflies-lean at 05a43d2,
Apache-2.0), included in this package. -/

open Set Topology Bornology unitInterval
open Schoenflies

namespace PseudolineNOver3LowerBou

/-! ## Insides -/

/-- An open connected bounded set off a separating curve, whose closure adds only points of the
curve, is the inside of the curve. -/
theorem inside_eq_of {C V : Set Plane} (hC : IsSeparating C) (hVo : IsOpen V)
    (hVc : IsConnected V) (hVb : IsBounded V) (hVC : Disjoint V C)
    (hcl : closure V ⊆ V ∪ C) : inside C = V := by
  have key : ∀ T : Set Plane, IsPreconnected T → T ⊆ Cᶜ → (T ∩ V).Nonempty → T ⊆ V := by
    intro T hT hTC hTV
    refine hT.subset_left_of_subset_union hVo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_ hTV
    intro t ht
    by_cases h : t ∈ closure V
    · rcases hcl h with h' | h'
      · exact Or.inl h'
      · exact absurd h' (hTC ht)
    · exact Or.inr h
  have hVin : V ⊆ inside C := by
    intro x hx
    have hxC : x ∉ C := fun h => Set.disjoint_left.1 hVC hx h
    exact ⟨hxC, hVb.subset (key _ isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn hxC, hx⟩)⟩
  refine Subset.antisymm (key _ hC.isConnected_inside.isPreconnected inside_subset_compl ?_)
    hVin
  obtain ⟨x, hx⟩ := hVc.nonempty
  exact ⟨x, hVin hx, hx⟩

theorem isJordanCurve_image {C : Set Plane} (hC : IsJordanCurve C) (Φ : Plane ≃ₜ Plane) :
    IsJordanCurve (Φ '' C) := by
  obtain ⟨f, hf, rfl⟩ := hC
  refine ⟨Φ ∘ f, ⟨Φ.continuous.comp_continuousOn hf.continuousOn, ?_,
    Φ.injective.comp_injOn hf.injOn⟩, by rw [image_comp]⟩
  simp only [Function.comp_apply, hf.closes]

theorem isArcBetween_image {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q)
    (Φ : Plane ≃ₜ Plane) : IsArcBetween (Φ '' A) (Φ p) (Φ q) := by
  obtain ⟨f, hfc, hfi, rfl, rfl, rfl⟩ := h
  exact ⟨Φ ∘ f, Φ.continuous.comp_continuousOn hfc, Φ.injective.comp_injOn hfi,
    by rw [image_comp], rfl, rfl⟩

/-- **A homeomorphism of the plane takes the inside of a Jordan curve to the inside of its
image.** -/
theorem image_inside {C : Set Plane} (hC : IsJordanCurve C) (Φ : Plane ≃ₜ Plane) :
    Φ '' inside C = inside (Φ '' C) := by
  have hS := jordan_curve_theorem hC
  have hS' := jordan_curve_theorem (isJordanCurve_image hC Φ)
  symm
  refine inside_eq_of hS' (Φ.isOpenMap _ hS.isOpen_inside)
    (hS.isConnected_inside.image _ Φ.continuous.continuousOn) ?_ ?_ ?_
  · exact ((hS.isBounded_inside.isCompact_closure).image Φ.continuous).isBounded.subset
      (image_mono subset_closure)
  · exact (disjoint_image_iff Φ.injective).2 (disjoint_curve_inside C).symm
  · rw [← Φ.image_closure, (IsRegionOf.inside C).closure_eq hS, image_union]

/-! ## The general crosscut theorem -/

/-- The arc `f` run backwards. -/
def revPath (f : ℝ → Plane) (t : ℝ) : Plane := f (1 - t)

theorem revPath_image (f : ℝ → Plane) : revPath f '' I = f '' I := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [revPath]⟩

theorem continuousOn_revPath {f : ℝ → Plane} (hf : ContinuousOn f I) :
    ContinuousOn (revPath f) I :=
  hf.comp (continuous_const.sub continuous_id).continuousOn fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem injOn_revPath {f : ℝ → Plane} (hf : InjOn f I) : InjOn (revPath f) I := by
  intro s hs t ht h
  have := hf ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩ h
  linarith

/-- The loop that runs along `f` and back along `g`, two arcs with the same ends. -/
noncomputable def arcLoop (f g : ℝ → Plane) : ℝ → Plane := concatenate f (revPath g)

theorem isLoop_arcLoop {f g : ℝ → Plane} (hfc : ContinuousOn f I) (hfi : InjOn f I)
    (hgc : ContinuousOn g I) (hgi : InjOn g I) (h0 : g 0 = f 0) (h1 : g 1 = f 1)
    (hmeet : ∀ z ∈ f '' I, z ∈ g '' I → z = f 0 ∨ z = f 1) : IsLoop (arcLoop f g) :=
  IsLoop.concatenate hfc hfi (continuousOn_revPath hgc) (injOn_revPath hgi)
    (by simp [revPath, h1]) (by simp [revPath, h0]) (by rwa [revPath_image])

theorem image_arcLoop {f g : ℝ → Plane} (h1 : g 1 = f 1) :
    arcLoop f g '' I = f '' I ∪ g '' I := by
  rw [arcLoop, image_concatenate (by simp [revPath, h1]), revPath_image]

theorem arcLoop_lower (f g : ℝ → Plane) {t : ℝ} (ht : t ∈ I) : arcLoop f g (t / 2) = f t := by
  rw [arcLoop, concatenate_of_le (by linarith [ht.2])]
  congr 1; ring

theorem arcLoop_upper {f g : ℝ → Plane} (h1 : g 1 = f 1) {t : ℝ} (ht : t ∈ I) :
    arcLoop f g (1 - t / 2) = g t := by
  rw [arcLoop, concatenate_upperHalf (by simp [revPath, h1])
    ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  simp only [revPath]
  congr 1; ring

theorem half_mem_I {t : ℝ} (ht : t ∈ I) : t / 2 ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem one_sub_half_mem_I {t : ℝ} (ht : t ∈ I) : 1 - t / 2 ∈ I :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- A crosscut meets the curve only at its ends. -/
theorem crosscut_meet {C A P : Set Plane} {p q : Plane} (hAC : A ⊆ C)
    (hPin : P \ {p, q} ⊆ inside C) : ∀ z ∈ A, z ∈ P → z = p ∨ z = q := by
  intro z hzA hzP
  by_contra h
  have h1 : z ≠ p := fun e => h (Or.inl e)
  have h2 : z ≠ q := fun e => h (Or.inr e)
  have : z ∈ inside C := hPin ⟨hzP, by simp [h1, h2]⟩
  exact Set.disjoint_left.1 (disjoint_curve_inside C) (hAC hzA) this

/-- The three sides of the model square other than the bottom, from its south-east corner to
its south-west corner. -/
def threeSides : Set Plane := sideRight ∪ (sideTop ∪ sideLeft)

theorem isArcBetween_threeSides : IsArcBetween threeSides cornerSE cornerSW := by
  refine IsArcBetween.concatenate isArcBetween_sideRight isArcBetween_upperSides ?_
  rintro z hz (hz' | hz')
  · rw [mem_sideRight] at hz
    rw [mem_sideTop] at hz'
    ext i
    fin_cases i
    · simpa [cornerNE] using hz.1
    · simpa [cornerNE] using hz'.1
  · rw [mem_sideRight] at hz
    rw [mem_sideLeft] at hz'
    exact absurd (hz.1.symm.trans hz'.1) (by norm_num)

theorem sideBottom_meet_threeSides :
    ∀ z ∈ sideBottom, z ∈ threeSides → z = cornerSW ∨ z = cornerSE := by
  intro z hz hz'
  rw [mem_sideBottom] at hz
  rcases hz' with hz' | hz' | hz'
  · rw [mem_sideRight] at hz'
    right
    ext i
    fin_cases i
    · simpa [cornerSE] using hz'.1
    · simpa [cornerSE] using hz.1
  · rw [mem_sideTop] at hz'
    exact absurd (hz.1.symm.trans hz'.1) (by norm_num)
  · rw [mem_sideLeft] at hz'
    left
    ext i
    fin_cases i
    · simpa [cornerSW] using hz'.1
    · simpa [cornerSW] using hz.1

/-- **The crosscut theorem for any arc.** An arc `P` from `p` to `q` through the inside of a
Jordan curve `C` cuts the inside into the insides of the two Jordan curves it forms with the two
arcs of `C` between `p` and `q`. -/
theorem crosscut_cells_of_arc {C P A₁ A₂ : Set Plane} {p q : Plane} (hC : IsJordanCurve C)
    (hP : IsArcBetween P p q) (hPin : P \ {p, q} ⊆ inside C)
    (hcut : IsCutPair C p q A₁ A₂) :
    inside C \ P = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) := by
  have hm₁ := crosscut_meet hcut.fst_subset hPin
  have hm₂ := crosscut_meet hcut.snd_subset hPin
  have hJ₁ : IsJordanCurve (A₁ ∪ P) := isJordanCurve_union hcut.fst hP hm₁
  have hJ₂ : IsJordanCurve (A₂ ∪ P) := isJordanCurve_union hcut.snd hP hm₂
  obtain ⟨φ, hφc, hφi, hφim, hφ0, hφ1⟩ := hP
  obtain ⟨α, hαc, hαi, hαim, hα0, hα1⟩ := hcut.fst
  obtain ⟨sb, hsbc, hsbi, hsbim, hsb0, hsb1⟩ := isArcBetween_sideBottom
  obtain ⟨ts, htsc, htsi, htsim, hts0, hts1⟩ := isArcBetween_threeSides
  -- the loop along `P` and back along `A₁`, and the loop around the model square
  have hf : IsLoop (arcLoop φ α) := isLoop_arcLoop hφc hφi hαc hαi (by rw [hα0, hφ0])
    (by rw [hα1, hφ1]) (by
      rw [hφim, hαim, hφ0, hφ1]; intro z hz hz'; exact hm₁ z hz' hz)
  have hts' : IsArcBetween (revPath ts '' I) cornerSW cornerSE := by
    refine ⟨revPath ts, continuousOn_revPath htsc, injOn_revPath htsi, rfl, ?_, ?_⟩
    · simp [revPath, hts1]
    · simp [revPath, hts0]
  have hg : IsLoop (arcLoop sb (revPath ts)) := isLoop_arcLoop hsbc hsbi
    (continuousOn_revPath htsc) (injOn_revPath htsi) (by simp [revPath, hts1, hsb0])
    (by simp [revPath, hts0, hsb1]) (by
      rw [hsbim, revPath_image, htsim, hsb0, hsb1]; exact sideBottom_meet_threeSides)
  obtain ⟨e, he⟩ := IsLoop.exists_homeomorph hf hg
  obtain ⟨F, hF⟩ := jordan_schoenflies_of_homeomorph ⟨_, hf, rfl⟩ ⟨_, hg, rfl⟩ e
  have hFφ : ∀ t ∈ I, F (φ t) = sb t := by
    intro t ht
    have := hF ⟨arcLoop φ α (t / 2), mem_image_of_mem _ (half_mem_I ht)⟩
    rw [he _ (half_mem_I ht)] at this
    simpa only [arcLoop_lower _ _ ht] using this
  have hFP : F '' P = sideBottom := by
    rw [← hφim, ← hsbim, ← image_comp]
    exact image_congr fun t ht => hFφ t ht
  have hFp : F p = cornerSW := by rw [← hφ0, hFφ 0 zero_mem_I, hsb0]
  have hFq : F q = cornerSE := by rw [← hφ1, hFφ 1 one_mem_I, hsb1]
  -- the image configuration has a polygonal crosscut
  set C' := F '' C
  have hC' : IsJordanCurve C' := isJordanCurve_image hC F
  have hin' : inside C' = F '' inside C := (image_inside hC F).symm
  have hcross : IsCrosscut C' sideBottom cornerSW cornerSE := by
    refine ⟨hC', isArcBetween_sideBottom, isPolygonal_segment _ _, ?_, ?_, ?_⟩
    · rw [← hFp]; exact mem_image_of_mem F (hcut.fst_subset hcut.fst.left_mem)
    · rw [← hFq]; exact mem_image_of_mem F (hcut.fst_subset hcut.fst.right_mem)
    · rintro z ⟨hz, hz'⟩
      rw [← hFP] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [hin']
      refine mem_image_of_mem F (hPin ⟨hw, ?_⟩)
      rintro (rfl | rfl)
      · exact hz' (by simp [hFp])
      · exact hz' (by simp [hFq])
  have hcut' : IsCutPair C' cornerSW cornerSE (F '' A₁) (F '' A₂) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := isArcBetween_image hcut.fst F; rwa [hFp, hFq] at this
    · have := isArcBetween_image hcut.snd F; rwa [hFp, hFq] at this
    · rw [← image_union, hcut.union_eq]
    · rw [← image_inter F.injective, hcut.inter_eq, image_pair, hFp, hFq]
  have hcollars : HasArcCollars (inside C') sideBottom :=
    hasArcCollars (jordan_curve_theorem hC').isOpen_inside
      (fun h => Set.disjoint_left.1 (disjoint_curve_inside C') hcross.left_mem h)
      (fun h => Set.disjoint_left.1 (disjoint_curve_inside C') hcross.right_mem h)
      hcross.sdiff_subset (isPolyArcCarrier_segment cornerSW_ne_cornerSE)
  obtain ⟨hdiff, hdisj, -⟩ := general_crosscut (fun S hS => jordan_curve_theorem hS) hcross
    hcut' hcollars
  have himg : ∀ k : Set Plane, IsJordanCurve (k ∪ P) →
      F '' inside (k ∪ P) = inside (F '' k ∪ sideBottom) := fun k hk => by
    rw [image_inside hk F, image_union, hFP]
  refine ⟨F.injective.image_injective ?_, (disjoint_image_iff F.injective).1 ?_⟩
  · rw [image_sdiff F.injective, ← hin', hFP, hdiff, image_union, himg _ hJ₁, himg _ hJ₂]
  · rw [himg _ hJ₁, himg _ hJ₂]; exact hdisj

/-! ## Replacing one crosscut by another -/

/-- `F₁` on `P₁`, `F₂` on the rest of `P₂`, and the identity elsewhere. -/
noncomputable def glue2 (P₁ P₂ : Set Plane) (F₁ F₂ : Plane → Plane) (z : Plane) : Plane := by
  classical
  exact if z ∈ P₁ then F₁ z else if z ∈ P₂ then F₂ z else z

section glue2

variable {P₁ P₂ P₁' P₂' Q : Set Plane} {F₁ F₂ G₁ G₂ : Plane → Plane} {z : Plane}

theorem glue2_of_mem₁ (h : z ∈ P₁) : glue2 P₁ P₂ F₁ F₂ z = F₁ z := by
  rw [glue2, ite_eq_left h]

theorem glue2_of_mem₂ (h₁ : z ∉ P₁) (h : z ∈ P₂) : glue2 P₁ P₂ F₁ F₂ z = F₂ z := by
  rw [glue2, ite_eq_right h₁, ite_eq_left h]

theorem glue2_of_notMem (h₁ : z ∉ P₁) (h₂ : z ∉ P₂) : glue2 P₁ P₂ F₁ F₂ z = z := by
  rw [glue2, ite_eq_right h₁, ite_eq_right h₂]

theorem glue2_glue2 (h₁ : ∀ z ∈ P₁, F₁ z ∈ P₁' ∧ G₁ (F₁ z) = z)
    (h₂ : ∀ z ∈ P₂, F₂ z ∈ P₂' ∧ G₂ (F₂ z) = z) (h₃ : ∀ z ∈ P₂, z ∉ P₁ → F₂ z ∉ P₁')
    (h₄ : ∀ z, z ∉ P₁ → z ∉ P₂ → z ∉ P₁' ∧ z ∉ P₂') (z : Plane) :
    glue2 P₁' P₂' G₁ G₂ (glue2 P₁ P₂ F₁ F₂ z) = z := by
  by_cases hz₁ : z ∈ P₁
  · rw [glue2_of_mem₁ hz₁, glue2_of_mem₁ (h₁ z hz₁).1, (h₁ z hz₁).2]
  · by_cases hz₂ : z ∈ P₂
    · rw [glue2_of_mem₂ hz₁ hz₂, glue2_of_mem₂ (h₃ z hz₂ hz₁) (h₂ z hz₂).1, (h₂ z hz₂).2]
    · rw [glue2_of_notMem hz₁ hz₂, glue2_of_notMem (h₄ z hz₁ hz₂).1 (h₄ z hz₁ hz₂).2]

theorem continuous_glue2 (hP₁ : IsClosed P₁) (hP₂ : IsClosed P₂) (hQ : IsClosed Q)
    (hcov : ∀ z, z ∈ P₁ ∨ z ∈ P₂ ∨ z ∈ Q) (hF₁ : ContinuousOn F₁ P₁)
    (hF₂ : ContinuousOn F₂ P₂) (h12 : ∀ z ∈ P₁, z ∈ P₂ → F₁ z = F₂ z)
    (h1Q : ∀ z ∈ P₁, z ∈ Q → F₁ z = z) (h2Q : ∀ z ∈ P₂, z ∈ Q → F₂ z = z) :
    Continuous (glue2 P₁ P₂ F₁ F₂) := by
  refine (locallyFinite_of_finite ![P₁, P₂, Q]).continuous ?_ ?_ ?_
  · refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    rcases hcov z with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · intro i; fin_cases i
    · exact hP₁
    · exact hP₂
    · exact hQ
  · intro i; fin_cases i
    · exact hF₁.congr fun z hz => glue2_of_mem₁ hz
    · refine hF₂.congr fun z hz => ?_
      by_cases h : z ∈ P₁
      · rw [glue2_of_mem₁ h]; exact h12 z h hz
      · exact glue2_of_mem₂ h hz
    · refine continuousOn_id.congr fun z hz => ?_
      by_cases h : z ∈ P₁
      · rw [glue2_of_mem₁ h]; exact h1Q z h hz
      · by_cases h' : z ∈ P₂
        · rw [glue2_of_mem₂ h h']; exact h2Q z h' hz
        · exact glue2_of_notMem h h'

end glue2

/-- The two closed pieces cut out of a closed Jordan domain by a crosscut. -/
theorem crosscut_pieces {C X A₁ A₂ : Set Plane} {p q : Plane} (hC : IsJordanCurve C)
    (hp : p ∈ C) (hq : q ∈ C) (hX : IsArcBetween X p q) (hXin : X \ {p, q} ⊆ inside C)
    (hcut : IsCutPair C p q A₁ A₂) :
    (∀ z, z ∈ (A₁ ∪ X) ∪ inside (A₁ ∪ X) ∨ z ∈ (A₂ ∪ X) ∪ inside (A₂ ∪ X) ↔
      z ∈ C ∨ z ∈ inside C) ∧
    (∀ z ∈ (A₁ ∪ X) ∪ inside (A₁ ∪ X), z ∈ (A₂ ∪ X) ∪ inside (A₂ ∪ X) → z ∈ X) ∧
    (∀ z ∈ (A₁ ∪ X) ∪ inside (A₁ ∪ X), z ∉ inside C → z ∈ A₁) ∧
    (∀ z ∈ (A₂ ∪ X) ∪ inside (A₂ ∪ X), z ∉ inside C → z ∈ A₂) ∧
    IsClosed ((A₁ ∪ X) ∪ inside (A₁ ∪ X)) ∧ IsClosed ((A₂ ∪ X) ∪ inside (A₂ ∪ X)) := by
  obtain ⟨hdiff, hdisj⟩ := crosscut_cells_of_arc hC hX hXin hcut
  have hJ₁ := isJordanCurve_union hcut.fst hX (crosscut_meet hcut.fst_subset hXin)
  have hJ₂ := isJordanCurve_union hcut.snd hX (crosscut_meet hcut.snd_subset hXin)
  have hin₁ : inside (A₁ ∪ X) ⊆ inside C \ X := hdiff ▸ subset_union_left
  have hin₂ : inside (A₂ ∪ X) ⊆ inside C \ X := hdiff ▸ subset_union_right
  have hCin : ∀ z ∈ C, z ∉ inside C := fun z hz h =>
    Set.disjoint_left.1 (disjoint_curve_inside C) hz h
  have hXends : ∀ z ∈ X, z ∉ inside C → z = p ∨ z = q := by
    intro z hz h
    by_contra h'
    exact h (hXin ⟨hz, fun e => h' (by simpa using e)⟩)
  have hends : ∀ {A' : Set Plane}, IsArcBetween A' p q → ∀ z ∈ X, z ∉ inside C → z ∈ A' := by
    intro A' hA' z hz h
    rcases hXends z hz h with rfl | rfl
    · exact hA'.left_mem
    · exact hA'.right_mem
  refine ⟨fun z => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (((h | h) | h) | ((h | h) | h))
    · exact Or.inl (hcut.fst_subset h)
    · by_cases h' : z ∈ inside C
      · exact Or.inr h'
      · rcases hXends z h h' with rfl | rfl
        · exact Or.inl hp
        · exact Or.inl hq
    · exact Or.inr (hin₁ h).1
    · exact Or.inl (hcut.snd_subset h)
    · by_cases h' : z ∈ inside C
      · exact Or.inr h'
      · rcases hXends z h h' with rfl | rfl
        · exact Or.inl hp
        · exact Or.inl hq
    · exact Or.inr (hin₂ h).1
  · rintro (h | h)
    · rw [← hcut.union_eq] at h
      rcases h with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inl h))
    · by_cases h' : z ∈ X
      · exact Or.inl (Or.inl (Or.inr h'))
      · have : z ∈ inside C \ X := ⟨h, h'⟩
        rw [hdiff] at this
        rcases this with h'' | h''
        · exact Or.inl (Or.inr h'')
        · exact Or.inr (Or.inr h'')
  · rintro z ((h | h) | h) ((h' | h') | h')
    · have : z ∈ A₁ ∩ A₂ := ⟨h, h'⟩
      rw [hcut.inter_eq] at this
      rcases this with rfl | rfl
      · exact hX.left_mem
      · exact hX.right_mem
    · exact h'
    · exact absurd (hin₂ h').1 (hCin z (hcut.fst_subset h))
    · exact h
    · exact h
    · exact absurd h (hin₂ h').2
    · exact absurd (hin₁ h).1 (hCin z (hcut.snd_subset h'))
    · exact absurd h' (hin₁ h).2
    · exact absurd h' (Set.disjoint_left.1 hdisj h)
  · rintro z ((h | h) | h) hz
    · exact h
    · exact hends hcut.fst z h hz
    · exact absurd (hin₁ h).1 hz
  · rintro z ((h | h) | h) hz
    · exact h
    · exact hends hcut.snd z h hz
    · exact absurd (hin₂ h).1 hz
  · exact isClosed_union_inside (jordan_curve_theorem hJ₁)
  · exact isClosed_union_inside (jordan_curve_theorem hJ₂)

/-- One side of the replacement: Schoenflies extends the map that sends the arc `A` to the arc
`B` by parameter and fixes the side arc `A'`, over the closed domains. -/
theorem exists_side_extension {A B A' : Set Plane} {p q : Plane} {φ ψ : ℝ → Plane}
    (hφc : ContinuousOn φ I) (hφi : InjOn φ I) (hφim : φ '' I = A) (hφ0 : φ 0 = p)
    (hφ1 : φ 1 = q) (hψc : ContinuousOn ψ I) (hψi : InjOn ψ I) (hψim : ψ '' I = B)
    (hψ0 : ψ 0 = p) (hψ1 : ψ 1 = q) (hA' : IsArcBetween A' p q)
    (hmA : ∀ z ∈ A', z ∈ A → z = p ∨ z = q) (hmB : ∀ z ∈ A', z ∈ B → z = p ∨ z = q) :
    ∃ F G : Plane → Plane, IsHomeoOn F G ((A' ∪ A) ∪ inside (A' ∪ A))
      ((A' ∪ B) ∪ inside (A' ∪ B)) ∧ (∀ t ∈ I, F (φ t) = ψ t) ∧ ∀ z ∈ A', F z = z := by
  obtain ⟨α, hαc, hαi, hαim, hα0, hα1⟩ := hA'
  have hf : IsLoop (arcLoop φ α) := isLoop_arcLoop hφc hφi hαc hαi (by rw [hα0, hφ0])
    (by rw [hα1, hφ1]) (by
      rw [hφim, hαim, hφ0, hφ1]; intro z hz hz'; exact hmA z hz' hz)
  have hg : IsLoop (arcLoop ψ α) := isLoop_arcLoop hψc hψi hαc hαi (by rw [hα0, hψ0])
    (by rw [hα1, hψ1]) (by
      rw [hψim, hαim, hψ0, hψ1]; intro z hz hz'; exact hmB z hz' hz)
  have hfim : arcLoop φ α '' I = A' ∪ A := by
    rw [image_arcLoop (by rw [hα1, hφ1]), hφim, hαim, union_comm]
  have hgim : arcLoop ψ α '' I = A' ∪ B := by
    rw [image_arcLoop (by rw [hα1, hψ1]), hψim, hαim, union_comm]
  obtain ⟨e, he⟩ := IsLoop.exists_homeomorph hf hg
  obtain ⟨f₁, g₁, hfg, hf₁⟩ := exists_isHomeoOn_of_homeomorph e
  obtain ⟨F, G, hFG, hFf⟩ :=
    closed_interior_extension squareExtension ⟨_, hf, rfl⟩ ⟨_, hg, rfl⟩ hfg
  have hval : ∀ s ∈ I, F (arcLoop φ α s) = arcLoop ψ α s := fun s hs => by
    rw [hFf (mem_image_of_mem _ hs), hf₁ _ (mem_image_of_mem _ hs), he s hs]
  refine ⟨F, G, hfim ▸ hgim ▸ hFG, fun t ht => ?_, fun z hz => ?_⟩
  · have := hval _ (half_mem_I ht)
    rwa [arcLoop_lower _ _ ht, arcLoop_lower _ _ ht] at this
  · rw [← hαim] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have := hval _ (one_sub_half_mem_I ht)
    rwa [arcLoop_upper (by rw [hα1, hφ1]) ht, arcLoop_upper (by rw [hα1, hψ1]) ht] at this

/-- **Replacing a crosscut.** Two arcs `A`, `B` from `p` to `q` through the inside of a Jordan
curve `C` are matched by a homeomorphism of the plane that fixes every point off the inside. -/
theorem exists_homeomorph_crosscut {C A B : Set Plane} {p q : Plane} (hC : IsJordanCurve C)
    (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) (hA : IsArcBetween A p q)
    (hB : IsArcBetween B p q) (hAin : A \ {p, q} ⊆ inside C) (hBin : B \ {p, q} ⊆ inside C) :
    ∃ h : Plane ≃ₜ Plane, (∀ z, z ∉ inside C → h z = z) ∧ h '' A = B := by
  obtain ⟨A₁, A₂, hcut⟩ := exists_isCutPair hC hp hq hpq
  obtain ⟨hcovA, hmeetA, hQ₁A, hQ₂A, hcl₁A, hcl₂A⟩ := crosscut_pieces hC hp hq hA hAin hcut
  obtain ⟨hcovB, hmeetB, hQ₁B, hQ₂B, hcl₁B, hcl₂B⟩ := crosscut_pieces hC hp hq hB hBin hcut
  have hAA := hA
  have hBB := hB
  obtain ⟨φ, hφc, hφi, hφim, hφ0, hφ1⟩ := hAA
  obtain ⟨ψ, hψc, hψi, hψim, hψ0, hψ1⟩ := hBB
  obtain ⟨F₁, G₁, hFG₁, hF₁v, hF₁A⟩ := exists_side_extension hφc hφi hφim hφ0 hφ1 hψc hψi
    hψim hψ0 hψ1 hcut.fst (crosscut_meet hcut.fst_subset hAin)
    (crosscut_meet hcut.fst_subset hBin)
  obtain ⟨F₂, G₂, hFG₂, hF₂v, hF₂A⟩ := exists_side_extension hφc hφi hφim hφ0 hφ1 hψc hψi
    hψim hψ0 hψ1 hcut.snd (crosscut_meet hcut.snd_subset hAin)
    (crosscut_meet hcut.snd_subset hBin)
  set P₁ := (A₁ ∪ A) ∪ inside (A₁ ∪ A)
  set P₂ := (A₂ ∪ A) ∪ inside (A₂ ∪ A)
  set P₁' := (A₁ ∪ B) ∪ inside (A₁ ∪ B)
  set P₂' := (A₂ ∪ B) ∪ inside (A₂ ∪ B)
  have hAP₁ : A ⊆ P₁ := fun z hz => Or.inl (Or.inr hz)
  have hBP₁' : B ⊆ P₁' := fun z hz => Or.inl (Or.inr hz)
  have hG₁v : ∀ t ∈ I, G₁ (ψ t) = φ t := fun t ht => by
    rw [← hF₁v t ht]; exact hFG₁.invOn.1 (hAP₁ (hφim ▸ mem_image_of_mem φ ht))
  have hG₂v : ∀ t ∈ I, G₂ (ψ t) = φ t := fun t ht => by
    rw [← hF₂v t ht]
    exact hFG₂.invOn.1 (Or.inl (Or.inr (hφim ▸ mem_image_of_mem φ ht)))
  have hG₁A : ∀ z ∈ A₁, G₁ z = z := fun z hz => by
    have h := hFG₁.invOn.1 (show z ∈ P₁ from Or.inl (Or.inl hz))
    rwa [hF₁A z hz] at h
  have hG₂A : ∀ z ∈ A₂, G₂ z = z := fun z hz => by
    have h := hFG₂.invOn.1 (show z ∈ P₂ from Or.inl (Or.inl hz))
    rwa [hF₂A z hz] at h
  have hQ : IsClosed (inside C)ᶜ := (jordan_curve_theorem hC).isOpen_inside.isClosed_compl
  have hcov : ∀ {P P' : Set Plane}, (∀ z, z ∈ P ∨ z ∈ P' ↔ z ∈ C ∨ z ∈ inside C) →
      ∀ z, z ∈ P ∨ z ∈ P' ∨ z ∈ (inside C)ᶜ := by
    intro P P' h z
    by_cases hz : z ∈ inside C
    · rcases (h z).2 (Or.inr hz) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr hz)
  have hcont : Continuous (glue2 P₁ P₂ F₁ F₂) := by
    refine continuous_glue2 hcl₁A hcl₂A hQ (hcov hcovA) hFG₁.continuousOn hFG₂.continuousOn
      (fun z h1 h2 => ?_) (fun z h1 hz => hF₁A z (hQ₁A z h1 hz))
      (fun z h2 hz => hF₂A z (hQ₂A z h2 hz))
    have hz := hmeetA z h1 h2
    rw [← hφim] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [hF₁v t ht, hF₂v t ht]
  have hcont' : Continuous (glue2 P₁' P₂' G₁ G₂) := by
    refine continuous_glue2 hcl₁B hcl₂B hQ (hcov hcovB) hFG₁.continuousOn_inv
      hFG₂.continuousOn_inv (fun z h1 h2 => ?_) (fun z h1 hz => hG₁A z (hQ₁B z h1 hz))
      (fun z h2 hz => hG₂A z (hQ₂B z h2 hz))
    have hz := hmeetB z h1 h2
    rw [← hψim] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [hG₁v t ht, hG₂v t ht]
  have hleft : ∀ z, glue2 P₁' P₂' G₁ G₂ (glue2 P₁ P₂ F₁ F₂ z) = z := by
    refine glue2_glue2 (fun z hz => ⟨hFG₁.mapsTo hz, hFG₁.invOn.1 hz⟩)
      (fun z hz => ⟨hFG₂.mapsTo hz, hFG₂.invOn.1 hz⟩) (fun z hz hz₁ h => ?_)
      (fun z h₁ h₂ => ?_)
    · have hw := hmeetB _ h (hFG₂.mapsTo hz)
      rw [← hψim] at hw
      obtain ⟨t, ht, ht'⟩ := hw
      have : z = φ t := by rw [← hFG₂.invOn.1 hz, ← ht', hG₂v t ht]
      exact hz₁ (hAP₁ (this ▸ hφim ▸ mem_image_of_mem φ ht))
    · have h₀ : ¬ (z ∈ C ∨ z ∈ inside C) := fun h => by
        rcases (hcovA z).2 h with h' | h'
        · exact h₁ h'
        · exact h₂ h'
      exact ⟨fun h => h₀ ((hcovB z).1 (Or.inl h)), fun h => h₀ ((hcovB z).1 (Or.inr h))⟩
  have hright : ∀ w, glue2 P₁ P₂ F₁ F₂ (glue2 P₁' P₂' G₁ G₂ w) = w := by
    refine glue2_glue2 (fun w hw => ⟨hFG₁.mapsTo_inv hw, hFG₁.invOn.2 hw⟩)
      (fun w hw => ⟨hFG₂.mapsTo_inv hw, hFG₂.invOn.2 hw⟩) (fun w hw hw₁ h => ?_)
      (fun w h₁ h₂ => ?_)
    · have hz := hmeetA _ h (hFG₂.mapsTo_inv hw)
      rw [← hφim] at hz
      obtain ⟨t, ht, ht'⟩ := hz
      have : w = ψ t := by rw [← hFG₂.invOn.2 hw, ← ht', hF₂v t ht]
      exact hw₁ (hBP₁' (this ▸ hψim ▸ mem_image_of_mem ψ ht))
    · have h₀ : ¬ (w ∈ C ∨ w ∈ inside C) := fun h => by
        rcases (hcovB w).2 h with h' | h'
        · exact h₁ h'
        · exact h₂ h'
      exact ⟨fun h => h₀ ((hcovA w).1 (Or.inl h)), fun h => h₀ ((hcovA w).1 (Or.inr h))⟩
  let h : Plane ≃ₜ Plane :=
    { toFun := glue2 P₁ P₂ F₁ F₂
      invFun := glue2 P₁' P₂' G₁ G₂
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont
      continuous_invFun := hcont' }
  refine ⟨h, fun z hz => ?_, ?_⟩
  · show glue2 P₁ P₂ F₁ F₂ z = z
    by_cases h₁ : z ∈ P₁
    · rw [glue2_of_mem₁ h₁]; exact hF₁A z (hQ₁A z h₁ hz)
    · by_cases h₂ : z ∈ P₂
      · rw [glue2_of_mem₂ h₁ h₂]; exact hF₂A z (hQ₂A z h₂ hz)
      · exact glue2_of_notMem h₁ h₂
  · rw [← hφim, ← hψim, ← image_comp]
    refine image_congr fun t ht => ?_
    show glue2 P₁ P₂ F₁ F₂ (φ t) = ψ t
    rw [glue2_of_mem₁ (hAP₁ (hφim ▸ mem_image_of_mem φ ht)), hF₁v t ht]

end PseudolineNOver3LowerBou
