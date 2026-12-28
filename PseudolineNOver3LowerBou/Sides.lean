/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Lift

@[expose] public section

/-! # The two sides of a lifted pseudoline, and arcs in a hemisphere

The preimage `C` on the sphere of a pseudoline `K` separates the sphere into an open set `P`
and its antipodal copy `-P` (`IsPseudoline.exists_isSides`). The proof uses the Jordan curve
theorem only through `IsSphereLoop.exists_side`: a side `U` of `C` is open and closed in the
complement of `C`, and so are `U ∪ -U` and `U ∩ -U`; since the complement of `K` is connected,
the first is everything and the second is empty.

So every connected set off `C` lies on one side of it. That is all the topology that step 5
needs:

* the interior of a half-turn of a symmetric loop meeting `C` only at its two ends stays on one
  side of `C` (`IsSymLoop.side_iff`);
* the half of the lift of another pseudoline that lies in a hemisphere `H` of a line at
  infinity is an arc `h` from a point `a` to `-a` (`IsSymLoop.exists_isHemiArc`), and when it
  meets `C` once, at `x`, its points before `x` are on the side of `a` and its points after
  `x` are on the other side (`IsHemiArc.lt_iff`), because the antipodal image of the portion
  strictly after `x` is connected, misses `C` and contains `a`.

No crossing chart is used. -/

open Set Topology Pointwise

namespace PseudolineNOver3LowerBou

/-! ## Symmetric sets -/

theorem neg_proj_preimage (K : Set RP2) : -(proj ⁻¹' K) = proj ⁻¹' K := by
  ext v
  simp only [Set.mem_neg, mem_preimage, proj_neg]

theorem neg_mem_iff_of_neg_eq {C : Set S2} (hC : -C = C) {v : S2} : -v ∈ C ↔ v ∈ C := by
  rw [← Set.mem_neg, hC]

/-- Let the complement of `K` be preconnected and let `C` be the preimage of `K`. A symmetric
open set `W` off `C` whose rest `Cᶜ \ W` is open as well is empty or all of `Cᶜ`. -/
theorem eq_empty_or_eq_compl {K : Set RP2} (hK : IsPreconnected Kᶜ) {W : Set S2}
    (hWo : IsOpen W) (hWn : -W = W) (hWC : W ⊆ (proj ⁻¹' K)ᶜ)
    (hR : IsOpen ((proj ⁻¹' K)ᶜ \ W)) : W = ∅ ∨ W = (proj ⁻¹' K)ᶜ := by
  have hmemW : ∀ {v w : S2}, proj v = proj w → v ∈ W → w ∈ W := by
    intro v w h hv
    rcases proj_eq_proj_iff.1 h with rfl | rfl
    · exact hv
    · exact (neg_mem_iff_of_neg_eq hWn).2 hv
  have hcover : Kᶜ ⊆ proj '' W ∪ proj '' ((proj ⁻¹' K)ᶜ \ W) := by
    intro q hq
    obtain ⟨v, rfl⟩ := proj_surjective q
    by_cases hvW : v ∈ W
    · exact Or.inl ⟨v, hvW, rfl⟩
    · exact Or.inr ⟨v, ⟨hq, hvW⟩, rfl⟩
  have hdisj : Kᶜ ∩ (proj '' W ∩ proj '' ((proj ⁻¹' K)ᶜ \ W)) = ∅ := by
    refine subset_empty_iff.mp fun q hq => ?_
    obtain ⟨-, ⟨v, hv, rfl⟩, ⟨w, hw, hwv⟩⟩ := hq
    exact hw.2 (hmemW hwv.symm hv)
  rcases isPreconnected_iff_subset_of_disjoint.1 hK (proj '' W)
    (proj '' ((proj ⁻¹' K)ᶜ \ W)) (isOpenMap_proj W hWo) (isOpenMap_proj _ hR) hcover hdisj
    with h | h
  · right
    refine Subset.antisymm hWC fun v hv => ?_
    obtain ⟨w, hw, hwv⟩ := h (show proj v ∈ Kᶜ from hv)
    exact hmemW hwv hw
  · left
    refine eq_empty_of_subset_empty fun v hv => ?_
    obtain ⟨w, hw, hwv⟩ := h (show proj v ∈ Kᶜ from hWC hv)
    exact hw.2 (hmemW hwv.symm hv)

/-! ## Sides -/

/-- `P` and `-P` are the two sides of `C`: they are open, disjoint and cover the complement
of `C`. -/
structure IsSides (C P : Set S2) : Prop where
  isOpen : IsOpen P
  disjoint : Disjoint P (-P)
  union_eq : P ∪ -P = Cᶜ

namespace IsSides

variable {C P : Set S2}

theorem notMem_of_mem (h : IsSides C P) {v : S2} (hv : v ∈ P) : v ∉ C := by
  have : v ∈ P ∪ -P := Or.inl hv
  rw [h.union_eq] at this
  exact this

theorem notMem_of_neg_mem (h : IsSides C P) {v : S2} (hv : v ∈ -P) : v ∉ C := by
  have : v ∈ P ∪ -P := Or.inr hv
  rw [h.union_eq] at this
  exact this

theorem mem_or_neg_mem (h : IsSides C P) {v : S2} (hv : v ∉ C) : v ∈ P ∨ v ∈ -P := by
  have : v ∈ Cᶜ := hv
  rw [← h.union_eq] at this
  exact this

theorem notMem_neg (h : IsSides C P) {v : S2} (hv : v ∈ P) : v ∉ -P :=
  fun h' => disjoint_left.1 h.disjoint hv h'

/-- Off `C`, a point is on the side `P` exactly when its antipode is not. -/
theorem neg_mem_iff (h : IsSides C P) {v : S2} (hv : v ∉ C) : -v ∈ P ↔ v ∉ P := by
  constructor
  · intro h1 h2
    exact h.notMem_neg h2 (Set.mem_neg.2 h1)
  · intro h1
    rcases h.mem_or_neg_mem hv with h2 | h2
    · exact absurd h2 h1
    · exact Set.mem_neg.1 h2

/-- A preconnected set off `C` lies on one side of it. -/
theorem subset_or_subset (h : IsSides C P) {S : Set S2} (hS : IsPreconnected S)
    (hSC : S ⊆ Cᶜ) : S ⊆ P ∨ S ⊆ -P := by
  refine isPreconnected_iff_subset_of_disjoint.1 hS P (-P) h.isOpen
    (h.isOpen.preimage continuous_neg) (by rw [h.union_eq]; exact hSC) ?_
  rw [disjoint_iff_inter_eq_empty.1 h.disjoint, inter_empty]

/-- Two points of a preconnected set off `C` are on the same side of it. -/
theorem iff_of_isPreconnected (h : IsSides C P) {S : Set S2} (hS : IsPreconnected S)
    (hSC : S ⊆ Cᶜ) {v w : S2} (hv : v ∈ S) (hw : w ∈ S) : v ∈ P ↔ w ∈ P := by
  rcases h.subset_or_subset hS hSC with h1 | h1
  · exact iff_of_true (h1 hv) (h1 hw)
  · exact iff_of_false (fun h' => h.notMem_neg h' (h1 hv)) (fun h' => h.notMem_neg h' (h1 hw))

end IsSides

/-- **The two sides of a lifted pseudoline.** The complement of the preimage of a pseudoline
on the sphere is the disjoint union of an open set and its antipodal copy. -/
theorem IsPseudoline.exists_isSides {K : Set RP2} (hK : IsPseudoline K) :
    ∃ P, IsSides (proj ⁻¹' K) P := by
  obtain ⟨f, -, hf, himg, -⟩ := hK.exists_sphere_lift
  have hCc : IsClosed (proj ⁻¹' K) := by rw [← himg]; exact hf.isCompact.isClosed
  obtain ⟨q, hq⟩ := hK.2.nonempty
  obtain ⟨N, rfl⟩ := proj_surjective q
  have hN : N ∉ f '' Icc 0 1 := by rw [himg]; exact hq
  obtain ⟨U, hUo, hUne, hUC, hcl, hNU⟩ := hf.exists_side hN
  rw [himg] at hUC hcl
  have hUsub : U ⊆ (proj ⁻¹' K)ᶜ := fun v hv hvC => disjoint_left.1 hUC hv hvC
  have hnegUsub : -U ⊆ (proj ⁻¹' K)ᶜ := fun v hv hvC =>
    hUsub (Set.mem_neg.1 hv) (show proj (-v) ∈ K by rw [proj_neg]; exact hvC)
  have hR : IsOpen ((proj ⁻¹' K)ᶜ \ U) := by
    have : (proj ⁻¹' K)ᶜ \ U = (closure U ∪ proj ⁻¹' K)ᶜ := by
      ext v
      simp only [mem_sdiff, mem_compl_iff, mem_union, not_or]
      constructor
      · rintro ⟨hvC, hvU⟩
        exact ⟨fun hc => (hcl hc).elim hvU hvC, hvC⟩
      · rintro ⟨hc, hvC⟩
        exact ⟨hvC, fun hu => hc (subset_closure hu)⟩
    rw [this]
    exact (isClosed_closure.union hCc).isOpen_compl
  have hRn : IsOpen ((proj ⁻¹' K)ᶜ \ -U) := by
    have : (proj ⁻¹' K)ᶜ \ -U = Neg.neg ⁻¹' ((proj ⁻¹' K)ᶜ \ U) := by
      ext v
      simp only [mem_sdiff, mem_compl_iff, mem_preimage, Set.mem_neg, proj_neg]
    rw [this]
    exact hR.preimage continuous_neg
  have hKc := hK.2.isPreconnected
  have hnU : IsOpen (-U) := hUo.preimage continuous_neg
  -- `U ∪ -U` is everything off the preimage.
  have h1 := eq_empty_or_eq_compl hKc (hUo.union hnU)
    (by rw [Set.union_neg, neg_neg, union_comm]) (union_subset hUsub hnegUsub)
    (by
      have : (proj ⁻¹' K)ᶜ \ (U ∪ -U) =
          ((proj ⁻¹' K)ᶜ \ U) ∩ ((proj ⁻¹' K)ᶜ \ -U) := by
        ext v
        simp only [mem_sdiff, mem_inter_iff, mem_union]
        tauto
      rw [this]
      exact hR.inter hRn)
  -- `U ∩ -U` is empty.
  have h2 := eq_empty_or_eq_compl hKc (hUo.inter hnU)
    (by rw [Set.inter_neg, neg_neg, inter_comm]) (inter_subset_left.trans hUsub)
    (by
      have : (proj ⁻¹' K)ᶜ \ (U ∩ -U) =
          ((proj ⁻¹' K)ᶜ \ U) ∪ ((proj ⁻¹' K)ᶜ \ -U) := by
        ext v
        simp only [mem_sdiff, mem_inter_iff, mem_union]
        tauto
      rw [this]
      exact hR.union hRn)
  refine ⟨U, hUo, ?_, ?_⟩
  · rcases h2 with h2 | h2
    · exact disjoint_iff_inter_eq_empty.2 h2
    · exfalso
      have : N ∈ U ∩ -U := by rw [h2]; exact hq
      exact hNU (subset_closure this.1)
  · rcases h1 with h1 | h1
    · exfalso
      obtain ⟨u, hu⟩ := hUne
      have : u ∈ U ∪ -U := Or.inl hu
      rw [h1] at this
      exact this
    · exact h1

/-! ## Symmetric loops -/

/-- A loop on the sphere in the shape of `IsSimpleClosedCurve`, continuous everywhere, whose
second half is the antipodal copy of its first half: the lift of a pseudoline
(`IsPseudoline.exists_isSymLoop`). -/
structure IsSymLoop (f : ℝ → S2) : Prop where
  continuous : Continuous f
  closes : f 0 = f 1
  injOn : InjOn f (Ico 0 1)
  half : ∀ t ∈ Icc (0 : ℝ) (1 / 2), f (t + 1 / 2) = -f t

theorem IsPseudoline.exists_isSymLoop {K : Set RP2} (hK : IsPseudoline K) :
    ∃ f, IsSymLoop f ∧ f '' Icc 0 1 = proj ⁻¹' K := by
  obtain ⟨f, hfc, hf, himg, hhalf⟩ := hK.exists_sphere_lift
  exact ⟨f, ⟨hfc, hf.closes, hf.injOn, hhalf⟩, himg⟩

namespace IsSymLoop

variable {f g : ℝ → S2}

theorem neg_mem (hf : IsSymLoop f) {v : S2} (hv : v ∈ f '' Icc 0 1) :
    -v ∈ f '' Icc 0 1 := by
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hv
  rcases le_or_gt s (1 / 2) with h | h
  · exact ⟨s + 1 / 2, ⟨by linarith, by linarith⟩, hf.half s ⟨hs0, h⟩⟩
  · refine ⟨s - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have := hf.half (s - 1 / 2) ⟨by linarith, by linarith⟩
    rw [sub_add_cancel] at this
    rw [this, neg_neg]

/-- Two parameters in `[0, 1/2)` whose points have the same image in `RP2` are equal. -/
theorem eq_of_proj_eq (hf : IsSymLoop f) {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) (1 / 2))
    (ht : t ∈ Ico (0 : ℝ) (1 / 2)) (h : proj (f s) = proj (f t)) : s = t := by
  rcases proj_eq_proj_iff.1 h with h' | h'
  · exact (hf.injOn ⟨ht.1, by linarith [ht.2]⟩ ⟨hs.1, by linarith [hs.2]⟩ h').symm
  · rw [← hf.half s ⟨hs.1, hs.2.le⟩] at h'
    have := hf.injOn ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ h'
    exfalso
    linarith [ht.2, hs.1]

/-- Every point of the loop has the image in `RP2` of a point of its first half. -/
theorem exists_half_param (hf : IsSymLoop f) {v : S2} (hv : v ∈ f '' Icc 0 1) :
    ∃ t ∈ Ico (0 : ℝ) (1 / 2), proj (f t) = proj v := by
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hv
  rcases lt_or_ge s (1 / 2) with h | h
  · exact ⟨s, ⟨hs0, h⟩, rfl⟩
  · rcases eq_or_lt_of_le hs1 with rfl | h1
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, by rw [hf.closes]⟩
    · refine ⟨s - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have := hf.half (s - 1 / 2) ⟨by linarith, by linarith⟩
      rw [sub_add_cancel] at this
      rw [this, proj_neg]

/-- The loop misses `C` for `tk < t < tk + 1/2` if it meets `C` only at `f tk` and `-f tk`. -/
theorem notMem_of_meet (hf : IsSymLoop f) {C : Set S2} {tk : ℝ}
    (htk : tk ∈ Ico (0 : ℝ) (1 / 2))
    (hmeet : ∀ t ∈ Ico (0 : ℝ) 1, f t ∈ C → f t = f tk ∨ f t = -f tk)
    {t : ℝ} (ht : t ∈ Ioo tk (tk + 1 / 2)) : f t ∉ C := by
  intro hC
  have ht1 : t ∈ Ico (0 : ℝ) 1 := ⟨by linarith [htk.1, ht.1], by linarith [htk.2, ht.2]⟩
  rcases hmeet t ht1 hC with h | h
  · have := hf.injOn ht1 ⟨htk.1, by linarith [htk.2]⟩ h
    linarith [ht.1]
  · rw [← hf.half tk ⟨htk.1, htk.2.le⟩] at h
    have := hf.injOn ht1 ⟨by linarith [htk.1], by linarith [htk.2]⟩ h
    linarith [ht.2]

/-- If the loop meets `C` only at `f tk` and `-f tk`, the open half-turn `tk < t < tk + 1/2`
stays on one side of `C`. -/
theorem side_iff (hf : IsSymLoop f) {C P : Set S2} (hs : IsSides C P) {tk : ℝ}
    (htk : tk ∈ Ico (0 : ℝ) (1 / 2))
    (hmeet : ∀ t ∈ Ico (0 : ℝ) 1, f t ∈ C → f t = f tk ∨ f t = -f tk)
    {s t : ℝ} (hs' : s ∈ Ioo tk (tk + 1 / 2)) (ht : t ∈ Ioo tk (tk + 1 / 2)) :
    f s ∈ P ↔ f t ∈ P :=
  hs.iff_of_isPreconnected (isPreconnected_Ioo.image f hf.continuous.continuousOn)
    (by rintro _ ⟨u, hu, rfl⟩; exact hf.notMem_of_meet htk hmeet hu) ⟨s, hs', rfl⟩
    ⟨t, ht, rfl⟩

end IsSymLoop

/-! ## Halves and arcs -/

/-- `k` runs, on `[0, 1/2]`, along half of the loop `g` from `a` to `-a`. -/
structure IsHalf (g k : ℝ → S2) (a : S2) : Prop where
  continuous : Continuous k
  zero : k 0 = a
  half : k (1 / 2) = -a
  injOn : InjOn k (Icc 0 (1 / 2))
  mem : ∀ t ∈ Icc (0 : ℝ) (1 / 2), k t ∈ g '' Icc 0 1
  cover : ∀ v ∈ g '' Icc 0 1, v ∈ k '' Icc 0 (1 / 2) ∨ -v ∈ k '' Icc 0 (1 / 2)

namespace IsHalf

variable {g k : ℝ → S2} {a : S2}

/-- The antipodal copy of a half from `-a` is a half from `a`. -/
theorem neg (hg : IsSymLoop g) (h : IsHalf g k (-a)) : IsHalf g (fun t => -k t) a where
  continuous := continuous_neg.comp h.continuous
  zero := by simp only [h.zero, neg_neg]
  half := by simp only [h.half, neg_neg]
  injOn s hs t ht hst := h.injOn hs ht (neg_inj.1 hst)
  mem t ht := hg.neg_mem (h.mem t ht)
  cover v hv := by
    rcases h.cover v hv with ⟨x, hx, hxv⟩ | ⟨x, hx, hxv⟩
    · exact Or.inr ⟨x, hx, by simp only [hxv]⟩
    · exact Or.inl ⟨x, hx, by simp only [hxv, neg_neg]⟩

/-- The other half, run backwards from `a`. -/
theorem reverse (hg : IsSymLoop g) (h : IsHalf g k a) :
    IsHalf g (fun t => -k (1 / 2 - t)) a where
  continuous := continuous_neg.comp (h.continuous.comp (continuous_const.sub continuous_id))
  zero := by simp only [sub_zero, h.half, neg_neg]
  half := by simp only [sub_self, h.zero]
  injOn s hs t ht hst := by
    have := h.injOn (show 1 / 2 - s ∈ Icc (0 : ℝ) (1 / 2) from ⟨by linarith [hs.2],
      by linarith [hs.1]⟩) (show 1 / 2 - t ∈ Icc (0 : ℝ) (1 / 2) from ⟨by linarith [ht.2],
      by linarith [ht.1]⟩) (neg_inj.1 hst)
    linarith
  mem t ht := hg.neg_mem (h.mem _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  cover v hv := by
    rcases h.cover v hv with ⟨x, hx, hxv⟩ | ⟨x, hx, hxv⟩
    · refine Or.inr ⟨1 / 2 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      simp only [sub_sub_cancel, hxv]
    · refine Or.inl ⟨1 / 2 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      simp only [sub_sub_cancel, hxv, neg_neg]

end IsHalf

namespace IsSymLoop

variable {g : ℝ → S2}

/-- The half of the loop that starts at a parameter `r ≤ 1/2`. -/
theorem isHalf_of_param (hg : IsSymLoop g) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) :
    IsHalf g (fun t => g (r + t)) (g r) where
  continuous := hg.continuous.comp (continuous_const.add continuous_id)
  zero := by simp only [add_zero]
  half := hg.half r hr
  injOn s hs t ht hst := by
    rcases param_eq_of_eq hg.closes hg.injOn (show r + s ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩) (show r + t ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [hr.1, ht.1], by linarith [hr.2, ht.2]⟩) hst with h | h | h
    · linarith
    · linarith [h.1, h.2, hr.1, hs.1, ht.2]
    · linarith [h.1, h.2, hr.1, ht.1, hs.2]
  mem t ht := ⟨r + t, ⟨by linarith [hr.1, ht.1], by linarith [hr.2, ht.2]⟩, rfl⟩
  cover v hv := by
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hv
    rcases lt_or_ge s r with h1 | h1
    · -- `g s = -g (s + 1/2)`
      refine Or.inr ⟨s + 1 / 2 - r, ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩,
        ?_⟩
      show g (r + (s + 1 / 2 - r)) = -g s
      rw [show r + (s + 1 / 2 - r) = s + 1 / 2 by ring]
      exact hg.half s ⟨hs0, by linarith [hr.2]⟩
    · rcases le_or_gt s (r + 1 / 2) with h2 | h2
      · refine Or.inl ⟨s - r, ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩, ?_⟩
        show g (r + (s - r)) = g s
        rw [show r + (s - r) = s by ring]
      · refine Or.inr ⟨s - 1 / 2 - r, ⟨by linarith [hr.1, hr.2],
          by linarith [hr.1, hr.2]⟩, ?_⟩
        show g (r + (s - 1 / 2 - r)) = -g s
        have := hg.half (s - 1 / 2) ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
        rw [sub_add_cancel] at this
        rw [show r + (s - 1 / 2 - r) = s - 1 / 2 by ring, this, neg_neg]

/-- **Half of a symmetric loop** from any point `a` on it to `-a`. -/
theorem exists_isHalf (hg : IsSymLoop g) {a : S2} (ha : a ∈ g '' Icc 0 1) :
    ∃ k, IsHalf g k a := by
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := ha
  rcases le_or_gt s (1 / 2) with h | h
  · exact ⟨_, hg.isHalf_of_param ⟨hs0, h⟩⟩
  · have hr : s - 1 / 2 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have hgs : g s = -g (s - 1 / 2) := by
      have := hg.half (s - 1 / 2) hr
      rwa [sub_add_cancel] at this
    have h' := hg.isHalf_of_param hr
    rw [show g (s - 1 / 2) = -g s by rw [hgs, neg_neg]] at h'
    exact ⟨_, h'.neg hg⟩

end IsSymLoop

/-- `h` runs along the half of the loop `g` from `a` to `-a` whose inner points lie in `H`,
and every point of the loop in `H` is one of these inner points. -/
structure IsHemiArc (g h : ℝ → S2) (a : S2) (H : Set S2) : Prop extends IsHalf g h a where
  inside : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), h t ∈ H
  onto : ∀ v ∈ g '' Icc 0 1, v ∈ H → ∃ s ∈ Ioo (0 : ℝ) (1 / 2), h s = v

namespace IsHalf

variable {g h : ℝ → S2} {a : S2} {CL H : Set S2}

theorem isHemiArc (hh : IsHalf g h a) (hH : IsSides CL H) (hCLn : -CL = CL) (haL : a ∈ CL)
    (hin : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), h t ∈ H) : IsHemiArc g h a H where
  toIsHalf := hh
  inside := hin
  onto v hv hvH := by
    have hvL : v ∉ CL := hH.notMem_of_mem hvH
    have hnaL : -a ∈ CL := (neg_mem_iff_of_neg_eq hCLn).2 haL
    rcases hh.cover v hv with ⟨s, hs, rfl⟩ | ⟨s, hs, hsv⟩
    · rcases eq_or_lt_of_le hs.1 with h0 | h0
      · rw [← h0, hh.zero] at hvL
        exact absurd haL hvL
      rcases eq_or_lt_of_le hs.2 with h1 | h1
      · rw [h1, hh.half] at hvL
        exact absurd hnaL hvL
      exact ⟨s, ⟨h0, h1⟩, rfl⟩
    · exfalso
      rcases eq_or_lt_of_le hs.1 with h0 | h0
      · rw [← h0, hh.zero] at hsv
        rw [← neg_neg v, ← hsv] at hvL
        exact hvL hnaL
      rcases eq_or_lt_of_le hs.2 with h1 | h1
      · rw [h1, hh.half, neg_inj] at hsv
        rw [← hsv] at hvL
        exact hvL haL
      have := hin s ⟨h0, h1⟩
      rw [hsv] at this
      exact hH.notMem_neg hvH (Set.mem_neg.2 this)

end IsHalf

namespace IsSymLoop

variable {g : ℝ → S2}

/-- **The arc of a lifted pseudoline in a hemisphere.** Let `H` be a side of a symmetric set
`CL`, and let the loop `g` meet `CL` only at `a` and `-a`. Then the loop has an arc from `a` to
`-a` through `H` that contains all its points in `H`. -/
theorem exists_isHemiArc (hg : IsSymLoop g) {CL H : Set S2} (hH : IsSides CL H)
    (hCLn : -CL = CL) {a : S2} (ha : a ∈ g '' Icc 0 1) (haL : a ∈ CL)
    (hmeet : ∀ v ∈ g '' Icc 0 1, v ∈ CL → v = a ∨ v = -a) :
    ∃ h, IsHemiArc g h a H := by
  obtain ⟨k, hk⟩ := hg.exists_isHalf ha
  have hkL : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), k t ∉ CL := by
    intro t ht hC
    have ht' : t ∈ Icc (0 : ℝ) (1 / 2) := Ioo_subset_Icc_self ht
    rcases hmeet (k t) (hk.mem t ht') hC with h | h
    · rw [← hk.zero] at h
      have := hk.injOn ht' ⟨le_rfl, by norm_num⟩ h
      linarith [ht.1]
    · rw [← hk.half] at h
      have := hk.injOn ht' ⟨by norm_num, le_rfl⟩ h
      linarith [ht.2]
  rcases hH.subset_or_subset (isPreconnected_Ioo.image k hk.continuous.continuousOn)
    (by rintro _ ⟨t, ht, rfl⟩; exact hkL t ht) with hsub | hsub
  · exact ⟨k, hk.isHemiArc hH hCLn haL fun t ht => hsub ⟨t, ht, rfl⟩⟩
  · refine ⟨_, (hk.reverse hg).isHemiArc hH hCLn haL fun t ht => ?_⟩
    exact Set.mem_neg.1 (hsub ⟨1 / 2 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩)

end IsSymLoop

namespace IsHemiArc

variable {g h : ℝ → S2} {a : S2} {H Ck P : Set S2}

/-- **Before and after a crossing.** Suppose every point where the loop `g` meets the symmetric
set `Ck` (with sides `P`, `-P`) is `x` or `-x`. Its arc `h` through the hemisphere `H` meets
`Ck` only at `x ∈ H`.
Then a point of the arc off `Ck` comes before `x` exactly when it is on the same side of `Ck`
as the start `a` of the arc. -/
theorem lt_iff (hh : IsHemiArc g h a H) (hsk : IsSides Ck P) (hCkn : -Ck = Ck)
    (haH : a ∉ H) (haH' : -a ∉ H) (hdH : Disjoint H (-H)) {x : S2} (hxH : x ∈ H)
    (hxCk : x ∈ Ck) (hmeet : ∀ v ∈ g '' Icc 0 1, v ∈ Ck → v = x ∨ v = -x) {sx sq : ℝ}
    (hsx : sx ∈ Ioo (0 : ℝ) (1 / 2)) (hx : h sx = x) (hsq : sq ∈ Icc (0 : ℝ) (1 / 2))
    (hq : h sq ∉ Ck) : sq < sx ↔ (h sq ∈ P ↔ a ∈ P) := by
  have hnot : ∀ t ∈ Icc (0 : ℝ) (1 / 2), t ≠ sx → h t ∉ Ck := by
    intro t ht hne hC
    rcases hmeet (h t) (hh.mem t ht) hC with h1 | h1
    · exact hne (hh.injOn ht (Ioo_subset_Icc_self hsx) (h1.trans hx.symm))
    · rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0, hh.zero] at h1
        exact haH' (by rw [h1, neg_neg]; exact hxH)
      rcases eq_or_lt_of_le ht.2 with h2 | h2
      · rw [h2, hh.half, neg_inj] at h1
        exact haH (by rw [h1]; exact hxH)
      have := hh.inside t ⟨h0, h2⟩
      rw [h1] at this
      exact disjoint_left.1 hdH hxH (Set.mem_neg.2 this)
  have hS1 : IsPreconnected (h '' Ico 0 sx) :=
    isPreconnected_Ico.image h hh.continuous.continuousOn
  have hS1C : h '' Ico 0 sx ⊆ Ckᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hnot t ⟨ht.1, by linarith [ht.2, hsx.2]⟩ (ne_of_lt ht.2)
  have haS1 : a ∈ h '' Ico 0 sx := ⟨0, ⟨le_rfl, hsx.1⟩, hh.zero⟩
  have hS2 : IsPreconnected ((fun t => -h t) '' Ioc sx (1 / 2)) :=
    isPreconnected_Ioc.image _ (continuous_neg.comp hh.continuous).continuousOn
  have hS2C : (fun t => -h t) '' Ioc sx (1 / 2) ⊆ Ckᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hC
    exact hnot t ⟨by linarith [ht.1, hsx.1], ht.2⟩ (ne_of_gt ht.1)
      ((neg_mem_iff_of_neg_eq hCkn).1 hC)
  have haS2 : a ∈ (fun t => -h t) '' Ioc sx (1 / 2) :=
    ⟨1 / 2, ⟨hsx.2, le_rfl⟩, by simp only [hh.half, neg_neg]⟩
  constructor
  · intro hlt
    exact hsk.iff_of_isPreconnected hS1 hS1C ⟨sq, ⟨hsq.1, hlt⟩, rfl⟩ haS1
  · intro hiff
    by_contra hge
    push Not at hge
    have hne : sq ≠ sx := fun e => hq (by rw [e, hx]; exact hxCk)
    have hlt : sx < sq := lt_of_le_of_ne hge (Ne.symm hne)
    have h2 : -h sq ∈ P ↔ a ∈ P :=
      hsk.iff_of_isPreconnected hS2 hS2C ⟨sq, ⟨hlt, hsq.2⟩, rfl⟩ haS2
    exact iff_not_self (hiff.trans (h2.symm.trans (hsk.neg_mem_iff hq)))

end IsHemiArc

end PseudolineNOver3LowerBou
