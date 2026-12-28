/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Plane
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # A pseudoline lifts to one centrally symmetric loop on the sphere

Lift a parametrization `γ` of a pseudoline `L` to the sphere through the covering
`proj`. If the lift closed up, it would be a loop `C` on the sphere disjoint from
its antipodal copy `-C`, and the preimage of `L` would be `C ∪ -C`. A side of `C`
away from `-C` (from the Jordan curve theorem) and its antipodal copy would then
cut `RP2 ∖ L` into two open pieces, against `IsConnected Lᶜ`. So the lift ends at
the antipode of its start, and running it and then its antipodal copy gives one
loop on the sphere, symmetric under `v ↦ -v`, whose image is the whole preimage of
`L`. -/

open Set Topology Pointwise

namespace PseudolineNOver3LowerBou

/-- Two parameters of a loop that is injective on `[0, 1)` and hit the same point
are equal or are the two ends. -/
theorem param_eq_of_eq {X : Type*} {γ : ℝ → X} (h01 : γ 0 = γ 1) (hinj : InjOn γ (Ico 0 1))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (h : γ s = γ t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_refl 0, zero_lt_one⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hs1 <;> rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨rfl, hinj ⟨ht.1, ht1⟩ h0 (h.symm.trans h01.symm)⟩)
  · exact Or.inr (Or.inl ⟨hinj ⟨hs.1, hs1⟩ h0 (h.trans h01.symm), rfl⟩)
  · exact Or.inl (hinj ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩ h)

/-- Path lifting through `proj`: a curve in `RP2`, continuous on `[0, 1]`, lifts to
a continuous curve on the sphere from any point over its start. -/
theorem exists_lift {γ : ℝ → RP2} (hγ : ContinuousOn γ (Icc 0 1)) {e : S2}
    (he : proj e = γ 0) :
    ∃ Γ : ℝ → S2, Continuous Γ ∧ Γ 0 = e ∧ ∀ t ∈ Icc (0 : ℝ) 1, proj (Γ t) = γ t := by
  let c : C(unitInterval, RP2) := ⟨(Icc 0 1).domRestrict γ, hγ.domRestrict⟩
  obtain ⟨Γ, hΓ, hΓ0⟩ := isCoveringMap_proj.exists_path_lifts c e he.symm
  let P : Path (Γ 0) (Γ 1) := ⟨Γ, rfl, rfl⟩
  refine ⟨P.extend, P.continuous_extend, ?_, fun t ht => ?_⟩
  · rw [Path.extend_zero]; exact hΓ0
  · rw [Path.extend_apply P ht]
    exact congrFun hΓ ⟨t, ht⟩

/-- The topological heart of the lifting argument. Let `C` be a closed set of the
sphere disjoint from its antipodal copy `-C`, with `-C` preconnected, and let `U`
be a nonempty open set off `C` whose closure adds only points of `C` and misses a
point `N` of `-C`. Then the complement of the image of `C` in `RP2` is not
preconnected. -/
theorem not_isPreconnected_compl_proj_image {C U : Set S2} {N : S2} (hC : IsClosed C)
    (hCn : IsPreconnected (-C)) (hdisj : Disjoint C (-C)) (hN : N ∈ -C) (hU : IsOpen U)
    (hUne : U.Nonempty) (hUC : Disjoint U C) (hcl : closure U ⊆ U ∪ C)
    (hNU : N ∉ closure U) : ¬ IsPreconnected (proj '' C)ᶜ := by
  intro hconn
  have hnegC : IsClosed (-C) := hC.preimage continuous_neg
  have hnegU : IsOpen (-U) := hU.preimage continuous_neg
  have hNC : N ∉ C := fun h => disjoint_left.1 hdisj h hN
  -- `U` misses `-C`, because `-C` is preconnected and reaches `N` outside `closure U`.
  have hUnC : Disjoint U (-C) := by
    have hsub : -C ⊆ (closure U)ᶜ := by
      refine hCn.subset_left_of_subset_union isClosed_closure.isOpen_compl hU
        (disjoint_compl_left.mono_right subset_closure) (fun x hx => ?_) ⟨N, hN, hNU⟩
      by_cases h : x ∈ closure U
      · right
        rcases hcl h with h' | h'
        · exact h'
        · exact absurd hx (disjoint_left.1 hdisj h')
      · exact Or.inl h
    rw [disjoint_left]
    intro x hxU hxC
    exact hsub hxC (subset_closure hxU)
  have hcl' : closure (-U) ⊆ -U ∪ -C := by
    refine (closure_minimal (Set.neg_subset_neg.2 subset_closure)
      (isClosed_closure.preimage continuous_neg)).trans ?_
    rw [← Set.union_neg]
    exact Set.neg_subset_neg.2 hcl
  -- `X = U ∪ -U` and `Y`, the rest off `C ∪ -C`, are open and antipodally symmetric.
  set X := U ∪ -U with hX
  have hXo : IsOpen X := hU.union hnegU
  have hnegX : -X = X := by rw [hX, Set.union_neg, neg_neg, union_comm]
  have hXC : Disjoint X C := by
    rw [hX, disjoint_union_left]
    refine ⟨hUC, ?_⟩
    rw [disjoint_left]
    intro x hx hxC
    exact disjoint_left.1 hUnC hx (by rwa [Set.mem_neg, neg_neg])
  have hXnC : Disjoint X (-C) := by
    rw [hX, disjoint_union_left]
    refine ⟨hUnC, ?_⟩
    rw [disjoint_left]
    intro x hx hxC
    exact disjoint_left.1 hUC hx hxC
  have hclX : closure X ⊆ X ∪ (C ∪ -C) := by
    rw [hX, closure_union]
    intro x hx
    rcases hx with hx | hx
    · rcases hcl hx with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases hcl' hx with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  set Y := (X ∪ (C ∪ -C))ᶜ with hY
  have hYo : IsOpen Y := by
    have : X ∪ (C ∪ -C) = closure X ∪ (C ∪ -C) :=
      Subset.antisymm (union_subset_union_left _ subset_closure)
        (union_subset hclX subset_union_right)
    rw [hY, this]
    exact (isClosed_closure.union (hC.union hnegC)).isOpen_compl
  have hnegY : -Y = Y := by
    have : -Y = (-(X ∪ (C ∪ -C)))ᶜ := rfl
    rw [this, Set.union_neg, hnegX, Set.union_neg, neg_neg, union_comm (-C) C]
  have hXY : Disjoint X Y := disjoint_compl_right.mono_left subset_union_left
  have hout : ∀ x : S2, x ∉ C → x ∉ -C → proj x ∉ proj '' C := by
    rintro x h1 h2 ⟨c, hc, hcx⟩
    rcases proj_eq_proj_iff.1 hcx with rfl | rfl
    · exact h1 hc
    · exact h2 (by rwa [Set.mem_neg, neg_neg])
  have hpX := proj_preimage_image_of_neg_eq hnegX
  have hpY := proj_preimage_image_of_neg_eq hnegY
  have hcover : (proj '' C)ᶜ ⊆ proj '' X ∪ proj '' Y := by
    intro q hq
    obtain ⟨x, rfl⟩ := proj_surjective q
    have h1 : x ∉ C := fun h => hq ⟨x, h, rfl⟩
    have h2 : x ∉ -C := fun h => hq ⟨-x, h, proj_neg x⟩
    by_cases hx : x ∈ X
    · exact Or.inl ⟨x, hx, rfl⟩
    · refine Or.inr ⟨x, fun h => ?_, rfl⟩
      rcases h with h | h | h
      exacts [hx h, h1 h, h2 h]
  have hsep : (proj '' C)ᶜ ∩ (proj '' X ∩ proj '' Y) = ∅ := by
    refine subset_empty_iff.mp fun q hq => ?_
    obtain ⟨-, ⟨x, hx, rfl⟩, hy⟩ := hq
    have : x ∈ Y := by rw [← hpY]; exact hy
    exact disjoint_left.1 hXY hx this
  rcases isPreconnected_iff_subset_of_disjoint.1 hconn _ _ (isOpenMap_proj X hXo)
    (isOpenMap_proj Y hYo) hcover hsep with h | h
  · -- Then `Y` is empty, and `U ∪ C` is a proper nonempty clopen set of the sphere.
    have hYe : ∀ x, x ∈ X ∨ x ∈ C ∨ x ∈ -C := by
      intro x
      by_contra hx
      simp only [not_or] at hx
      have h' := h (hout x hx.2.1 hx.2.2)
      rw [← mem_preimage, hpX] at h'
      exact hx.1 h'
    have hZc : IsClosed (U ∪ C) := by
      have : U ∪ C = closure U ∪ C :=
        Subset.antisymm (union_subset_union_left _ subset_closure)
          (union_subset hcl subset_union_right)
      rw [this]
      exact isClosed_closure.union hC
    have hZo : IsOpen (U ∪ C) := by
      have : (U ∪ C)ᶜ = (closure (-U) ∪ -C) ∩ Uᶜ := by
        ext x
        constructor
        · intro hx
          simp only [mem_compl_iff, mem_union, not_or] at hx
          refine ⟨?_, hx.1⟩
          rcases hYe x with h' | h' | h'
          · obtain h'' | h'' := (h' : x ∈ U ∪ -U)
            · exact absurd h'' hx.1
            · exact Or.inl (subset_closure h'')
          · exact absurd h' hx.2
          · exact Or.inr h'
        · rintro ⟨h1, h2⟩ h3
          rcases h3 with h3 | h3
          · exact h2 h3
          · rcases h1 with h1 | h1
            · rcases hcl' h1 with h4 | h4
              · exact disjoint_left.1 hXC (Or.inr h4) h3
              · exact disjoint_left.1 hdisj h3 h4
            · exact disjoint_left.1 hdisj h3 h1
      rw [← isClosed_compl_iff, this]
      exact (isClosed_closure.union hnegC).inter hU.isClosed_compl
    rcases isClopen_iff.1 ⟨hZc, hZo⟩ with h' | h'
    · obtain ⟨u, hu⟩ := hUne
      have : u ∈ U ∪ C := Or.inl hu
      rw [h'] at this
      exact this
    · have : N ∈ U ∪ C := h' ▸ mem_univ N
      rcases this with h'' | h''
      · exact hNU (subset_closure h'')
      · exact hNC h''
  · -- Then `X` would lie in `Y`.
    obtain ⟨u, hu⟩ := hUne
    have h' := h (hout u (disjoint_left.1 hUC hu) (disjoint_left.1 hUnC hu))
    rw [← mem_preimage, hpY] at h'
    exact disjoint_left.1 hXY (Or.inl hu) h'

/-- **A lift of a pseudoline does not close up.** If `γ` parametrizes a pseudoline
as in `IsSimpleClosedCurve`, every lift of `γ` to the sphere ends at the antipode
of its start. -/
theorem IsPseudoline.lift_end {L : Set RP2} (hL : IsPseudoline L) {γ : ℝ → RP2}
    (hγ01 : γ 0 = γ 1) (hγi : InjOn γ (Ico 0 1)) (hγL : γ '' Icc 0 1 = L)
    {Γ : ℝ → S2} (hΓc : ContinuousOn Γ (Icc 0 1))
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, proj (Γ t) = γ t) : Γ 1 = -Γ 0 := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hend : proj (Γ 1) = proj (Γ 0) := by rw [hΓ 1 hI1, hΓ 0 hI0, hγ01]
  rcases proj_eq_proj_iff.1 hend with h | h
  swap
  · rw [h, neg_neg]
  exfalso
  set C := Γ '' Icc 0 1 with hCdef
  have hloop : IsSphereLoop Γ := by
    refine ⟨hΓc, h, fun s hs t ht hst => ?_⟩
    have := congrArg proj hst
    rw [hΓ s (Ico_subset_Icc_self hs), hΓ t (Ico_subset_Icc_self ht)] at this
    exact hγi hs ht this
  have hpar : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      proj (Γ s) = proj (Γ t) → Γ s = Γ t := by
    intro s hs t ht hst
    rw [hΓ s hs, hΓ t ht] at hst
    rcases param_eq_of_eq hγ01 hγi hs ht hst with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact h
    · exact h.symm
  have hdisj : Disjoint C (-C) := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hx
    obtain ⟨t, ht, hts⟩ := (hx : -Γ s ∈ C)
    have : Γ t = Γ s := hpar t ht s hs (by rw [hts, proj_neg])
    exact S2.neg_ne (Γ s) (hts.symm.trans this)
  have hnegC : -C = (fun t => -Γ t) '' Icc 0 1 := by
    ext x
    simp only [Set.mem_neg, mem_image, hCdef]
    constructor
    · rintro ⟨t, ht, h'⟩
      exact ⟨t, ht, by rw [h', neg_neg]⟩
    · rintro ⟨t, ht, h'⟩
      exact ⟨t, ht, by rw [← h', neg_neg]⟩
  have hCn : IsPreconnected (-C) := by
    rw [hnegC]
    exact isPreconnected_Icc.image _ (continuous_neg.comp_continuousOn hΓc)
  have hN : -Γ 0 ∈ -C := by
    rw [Set.mem_neg, neg_neg]
    exact ⟨0, hI0, rfl⟩
  have hNC : -Γ 0 ∉ C := fun h' => disjoint_left.1 hdisj h' hN
  obtain ⟨U, hUo, hUne, hUC, hcl, hNU⟩ := hloop.exists_side hNC
  have hproj : proj '' C = L := by
    rw [hCdef, ← hγL, image_image]
    exact image_congr hΓ
  exact not_isPreconnected_compl_proj_image hloop.isCompact.isClosed hCn hdisj hN hUo hUne
    hUC hcl hNU (hproj ▸ hL.2.isPreconnected)

/-- **Every pseudoline lifts to one centrally symmetric loop on the sphere.** The
preimage of a pseudoline `L` under `proj` is the image of a single loop `f` on the
sphere in the shape of `IsSimpleClosedCurve`, and its second half is the antipodal
copy of its first half. -/
theorem IsPseudoline.exists_sphere_lift {L : Set RP2} (hL : IsPseudoline L) :
    ∃ f : ℝ → S2, Continuous f ∧ IsSphereLoop f ∧ f '' Icc 0 1 = proj ⁻¹' L ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2), f (t + 1 / 2) = -f t := by
  obtain ⟨γ, hγc, hγ01, hγi, hγL⟩ := hL.1
  obtain ⟨e, he⟩ := proj_surjective (γ 0)
  obtain ⟨Γ, hΓc, -, hΓ⟩ := exists_lift hγc he
  have h1 : Γ 1 = -Γ 0 := hL.lift_end hγ01 hγi hγL hΓc.continuousOn hΓ
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Γ s = Γ t → s = t := by
    intro s hs t ht hst
    have := congrArg proj hst
    rw [hΓ s hs, hΓ t ht] at this
    rcases param_eq_of_eq hγ01 hγi hs ht this with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd (hst.trans h1) (S2.ne_neg _)
    · exact absurd (h1.symm.trans hst) (S2.neg_ne _)
  have hanti : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Γ s = -Γ t →
      (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro s hs t ht hst
    have := congrArg proj hst
    rw [proj_neg, hΓ s hs, hΓ t ht] at this
    rcases param_eq_of_eq hγ01 hγi hs ht this with rfl | h | h
    · exact absurd hst (S2.ne_neg _)
    · exact Or.inl h
    · exact Or.inr h
  set f : ℝ → S2 := fun t => if t ≤ 1 / 2 then Γ (2 * t) else -Γ (2 * t - 1) with hf
  have hfc : Continuous f := by
    refine Continuous.if_le (hΓc.comp (continuous_const.mul continuous_id))
      (continuous_neg.comp (hΓc.comp ((continuous_const.mul continuous_id).sub
        continuous_const))) continuous_id continuous_const ?_
    intro t ht
    show Γ (2 * t) = -Γ (2 * t - 1)
    rw [show t = 1 / 2 from ht]
    norm_num
    exact h1
  have hf_le : ∀ t, t ≤ 1 / 2 → f t = Γ (2 * t) := fun t ht => by
    simp only [hf, ht, ↓reduceIte]
  have hf_gt : ∀ t, 1 / 2 < t → f t = -Γ (2 * t - 1) := fun t ht => by
    simp only [hf, not_le.2 ht, ↓reduceIte]
  refine ⟨f, hfc, ⟨hfc.continuousOn, ?_, ?_⟩, ?_, ?_⟩
  · rw [hf_le 0 (by norm_num), hf_gt 1 (by norm_num)]
    norm_num
    rw [h1, neg_neg]
  · intro s hs t ht hst
    obtain ⟨hs0, hs1⟩ := hs
    obtain ⟨ht0, ht1⟩ := ht
    rcases le_or_gt s (1 / 2) with hs2 | hs2 <;> rcases le_or_gt t (1 / 2) with ht2 | ht2
    · rw [hf_le s hs2, hf_le t ht2] at hst
      have := hinj _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ hst
      linarith
    · rw [hf_le s hs2, hf_gt t ht2] at hst
      rcases hanti _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ hst with
        h | h <;> linarith [h.1, h.2]
    · rw [hf_gt s hs2, hf_le t ht2] at hst
      rcases hanti _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ hst.symm with
        h | h <;> linarith [h.1, h.2]
    · rw [hf_gt s hs2, hf_gt t ht2, neg_inj] at hst
      have := hinj _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ hst
      linarith
  · ext x
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rw [mem_preimage, ← hγL]
      rcases le_or_gt t (1 / 2) with ht2 | ht2
      · rw [hf_le t ht2, hΓ _ ⟨by linarith, by linarith⟩]
        exact mem_image_of_mem γ ⟨by linarith, by linarith⟩
      · rw [hf_gt t ht2, proj_neg, hΓ _ ⟨by linarith, by linarith⟩]
        exact mem_image_of_mem γ ⟨by linarith, by linarith⟩
    · intro hx
      rw [mem_preimage, ← hγL] at hx
      obtain ⟨s, hs, hsx⟩ := hx
      have hps : proj x = proj (Γ s) := by rw [hΓ s hs, hsx]
      rcases proj_eq_proj_iff.1 hps with h | h
      · refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        rw [hf_le _ (by linarith [hs.2]), show 2 * (s / 2) = s by ring, h]
      · have hx : x = -Γ s := by rw [h, neg_neg]
        rcases eq_or_lt_of_le hs.1 with hs0 | hs0
        · subst hs0
          refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
          rw [hf_le _ le_rfl, hx]
          norm_num
          exact h1
        · refine ⟨(s + 1) / 2, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
          rw [hf_gt _ (by linarith), show 2 * ((s + 1) / 2) - 1 = s by ring, hx]
  · rintro t ⟨ht0, ht1⟩
    rw [hf_le t ht1]
    rcases eq_or_lt_of_le ht0 with ht | ht
    · subst ht
      rw [hf_le _ (by norm_num)]
      norm_num
      exact h1
    · rw [hf_gt _ (by linarith), show 2 * (t + 1 / 2) - 1 = 2 * t by ring]

end PseudolineNOver3LowerBou
