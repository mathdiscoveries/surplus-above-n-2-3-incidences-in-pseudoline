/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Lines
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A line at infinity

Step 4 of the plan for proving `WiringIncidence`: every nonempty arrangement of pseudolines can be
extended by one more pseudoline `L` that passes through none of its vertices and crosses each
of its pseudolines exactly once. Reading the arrangement from `L` gives the vertex orders of
step 5.

This file fixes the statement (`IsLineAtInfinity`, `LineAtInfinityTheorem`), shows how a line
at infinity extends the arrangement (`PseudolineArrangement.extend`), proves the statement for
arrangements of straight lines (`linesOf_exists_lineAtInfinity`), and proves the local facts
at a vertex that the general construction starts from:

* `RP2` is Hausdorff, so pseudolines are closed and every point has a neighbourhood that meets
  only the pseudolines through it (`PseudolineArrangement.exists_isOpen_avoid`);
* two crossing charts at a point that share a curve `L` see the same two sides of `L` near the
  point, possibly swapped (`IsCrossChart.sides`);
* hence every curve that crosses `L` at `p` has points on both sides of `L` arbitrarily close to
  `p`, in every crossing chart of `L` at `p` (`IsCrossChart.branch_sides`);
* a third curve through a crossing of two others avoids two opposite open quadrants of their
  chart near the crossing (`IsCrossChart.quadrants`).

It then reduces step 4 to two topological inputs, proved via `Tame.lean`, `Straighten.lean` and
`OneStep.lean`.

* `PseudolineTame`: some homeomorphism of `RP2` takes a given pseudoline to the line `z = 0`;
* `LocalStraightening`: if the first pseudoline is `z = 0`, some homeomorphism of `RP2` that
  keeps `z = 0` makes the pseudolines straight near each vertex on `z = 0`.

`lineAtInfinity_of_tame_of_straightening` proves `LineAtInfinityTheorem` from the two. The
reduction moves the arrangement by homeomorphisms (`PseudolineArrangement.map`) and then takes
for the line at infinity a straight line close to `z = 0` (`exists_lineAtInfinity_of_straight`):
it keeps below the height of every vertex off `z = 0` (`height`,
`IsCompact.exists_height_le`) and meets each pseudoline once, inside the neighbourhood where
that pseudoline is straight. -/

public section

namespace PseudolineNOver3LowerBou

open Set Topology Metric Filter

/-! ## The statement -/

/-- `L` is a line at infinity for `A`: a pseudoline through no vertex of `A` that meets every
pseudoline of `A` in exactly one point and crosses it there. -/
@[expose] def IsLineAtInfinity {n : ℕ} (A : PseudolineArrangement n) (L : Set RP2) : Prop :=
  IsPseudoline L ∧ (∀ p ∈ L, p ∉ A.vertices) ∧
    ∀ i, ∃ p, L ∩ A.curve i = {p} ∧ CrossesAt L (A.curve i) p

/-- Step 4: every arrangement of at least one pseudoline has a line at infinity. -/
@[expose] def LineAtInfinityTheorem : Prop :=
  ∀ (n : ℕ) (A : PseudolineArrangement n), 0 < n → ∃ L, IsLineAtInfinity A L

/-! ## Crossing charts -/

/-- `e` is a chart witnessing `CrossesAt K L p`: it takes `p` to the origin, `K` to the line
`x = 0` and `L` to the line `y = 0`. -/
@[expose] def IsCrossChart (e : OpenPartialHomeomorph RP2 (ℝ × ℝ)) (K L : Set RP2) (p : RP2) : Prop :=
  p ∈ e.source ∧ e p = (0, 0) ∧ ∀ q ∈ e.source, (q ∈ K ↔ (e q).1 = 0) ∧ (q ∈ L ↔ (e q).2 = 0)

theorem crossesAt_iff {K L : Set RP2} {p : RP2} :
    CrossesAt K L p ↔ ∃ e, IsCrossChart e K L p := Iff.rfl

namespace IsCrossChart

variable {e f g : OpenPartialHomeomorph RP2 (ℝ × ℝ)} {K K' L : Set RP2} {p : RP2}

theorem mem_left (h : IsCrossChart e K L p) : p ∈ K :=
  ((h.2.2 p h.1).1).2 (by rw [h.2.1])

theorem mem_right (h : IsCrossChart e K L p) : p ∈ L :=
  ((h.2.2 p h.1).2).2 (by rw [h.2.1])

/-- The chart with its two coordinates exchanged. -/
@[expose] noncomputable def swapChart (e : OpenPartialHomeomorph RP2 (ℝ × ℝ)) :
    OpenPartialHomeomorph RP2 (ℝ × ℝ) :=
  e.transHomeomorph (Homeomorph.prodComm ℝ ℝ)

theorem swapChart_apply (e : OpenPartialHomeomorph RP2 (ℝ × ℝ)) (q : RP2) :
    swapChart e q = (e q).swap := rfl

theorem swapChart_source (e : OpenPartialHomeomorph RP2 (ℝ × ℝ)) :
    (swapChart e).source = e.source := rfl

theorem swap (h : IsCrossChart e K L p) : IsCrossChart (swapChart e) L K p := by
  obtain ⟨hp, h0, hq⟩ := h
  refine ⟨hp, ?_, fun q hq' => ?_⟩
  · rw [swapChart_apply, h0]; rfl
  · rw [swapChart_apply, Prod.fst_swap, Prod.snd_swap]
    exact (hq q hq').symm

/-- On the chart's domain, the curve `K` is the preimage of the line `x = 0`. -/
theorem mem_left_iff (h : IsCrossChart e K L p) {q : RP2} (hq : q ∈ e.source) :
    q ∈ K ↔ (e q).1 = 0 := (h.2.2 q hq).1

theorem mem_right_iff (h : IsCrossChart e K L p) {q : RP2} (hq : q ∈ e.source) :
    q ∈ L ↔ (e q).2 = 0 := (h.2.2 q hq).2

theorem zero_mem_target (h : IsCrossChart e K L p) : ((0, 0) : ℝ × ℝ) ∈ e.target := by
  rw [← h.2.1]; exact e.map_source h.1

theorem symm_zero (h : IsCrossChart e K L p) : e.symm (0, 0) = p := by
  rw [← h.2.1]; exact e.left_inv h.1

end IsCrossChart

theorem CrossesAt.symm {K L : Set RP2} {p : RP2} (h : CrossesAt K L p) : CrossesAt L K p := by
  obtain ⟨e, he⟩ := h
  exact ⟨_, IsCrossChart.swap he⟩

theorem CrossesAt.mem_left {K L : Set RP2} {p : RP2} (h : CrossesAt K L p) : p ∈ K := by
  obtain ⟨e, he⟩ := h
  exact IsCrossChart.mem_left he

theorem CrossesAt.mem_right {K L : Set RP2} {p : RP2} (h : CrossesAt K L p) : p ∈ L := by
  obtain ⟨e, he⟩ := h
  exact IsCrossChart.mem_right he

/-! ## Extending an arrangement by a line at infinity -/

/-- A simple closed curve has two distinct points. -/
theorem IsSimpleClosedCurve.nontrivial {L : Set RP2} (h : IsSimpleClosedCurve L) :
    L.Nontrivial := by
  obtain ⟨γ, -, -, hinj, rfl⟩ := h
  refine ⟨γ 0, ⟨0, ⟨le_refl _, zero_le_one⟩, rfl⟩, γ (1 / 2),
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, fun e => ?_⟩
  have := hinj ⟨le_refl 0, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩ e
  norm_num at this

namespace PseudolineArrangement

variable {n : ℕ} (A : PseudolineArrangement n)

/-- The arrangement `A` with a line at infinity `L` added as the last pseudoline. -/
@[expose] noncomputable def extend {L : Set RP2} (h : IsLineAtInfinity A L) :
    PseudolineArrangement (n + 1) where
  curve := Fin.lastCases L A.curve
  isPseudoline i := by
    cases i using Fin.lastCases with
    | last => simpa using h.1
    | cast i => simpa using A.isPseudoline i
  distinct := by
    have hne : ∀ i, L ≠ A.curve i := by
      intro i e
      obtain ⟨p, hp, -⟩ := h.2.2 i
      rw [← e, inter_self] at hp
      obtain ⟨x, hx, y, hy, hxy⟩ := h.1.1.nontrivial
      rw [hp, mem_singleton_iff] at hx hy
      exact hxy (hx.trans hy.symm)
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j => simp at hij; exact absurd hij (hne j)
    | cast i =>
      cases j using Fin.lastCases with
      | last => simp at hij; exact absurd hij.symm (hne i)
      | cast j => simp at hij; rw [A.distinct hij]
  crossing i j hij := by
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simpa using h.2.2 j
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        obtain ⟨p, hp, hc⟩ := h.2.2 i
        exact ⟨p, by simpa [inter_comm] using hp, by simpa using hc.symm⟩
      | cast j =>
        have hij' : i ≠ j := fun e => hij (by rw [e])
        simpa using A.crossing i j hij'

@[simp] theorem extend_curve_last {L : Set RP2} (h : IsLineAtInfinity A L) :
    (A.extend h).curve (Fin.last n) = L := by
  simp [extend]

@[simp] theorem extend_curve_castSucc {L : Set RP2} (h : IsLineAtInfinity A L) (i : Fin n) :
    (A.extend h).curve i.castSucc = A.curve i := by
  simp [extend]

/-- Every point of a line at infinity lies on at most one of the old pseudolines. -/
theorem IsLineAtInfinity.subsingleton {L : Set RP2} (h : IsLineAtInfinity A L) {p : RP2}
    (hp : p ∈ L) {i j : Fin n} (hi : p ∈ A.curve i) (hj : p ∈ A.curve j) : i = j := by
  by_contra hij
  exact h.2.1 p hp ⟨i, j, hij, hi, hj⟩

end PseudolineArrangement

/-! ## Arrangements of straight lines have a line at infinity -/

/-- In an arrangement of straight lines, a line with a new slope that avoids the finitely many
vertices is a line at infinity. -/
theorem linesOf_exists_lineAtInfinity {n : ℕ} (s t : Fin n → ℝ) (hs : Function.Injective s) :
    ∃ L, IsLineAtInfinity (linesOf s t hs) L := by
  set A := linesOf s t hs
  have hV := vertices_finite A
  -- a real number outside a finite set
  have fresh : ∀ S : Set ℝ, S.Finite → ∃ x, x ∉ S := by
    intro S hS
    obtain ⟨M, hM⟩ := hS.bddAbove
    exact ⟨M + 1, fun hx => by linarith [hM hx]⟩
  -- a slope that is new and makes no vertex at infinity lie on the line
  obtain ⟨s₀, hs₀⟩ := fresh _ ((Set.finite_range s).union
    (hV.image fun p => -(rep p 0) / rep p 1))
  -- an intercept that puts no other vertex on the line
  obtain ⟨t₀, ht₀⟩ := fresh _ (hV.image fun p => -(rep p 0 + s₀ * rep p 1) / rep p 2)
  simp only [mem_union, mem_range, mem_image, not_or, not_exists, not_and] at hs₀ ht₀
  refine ⟨line (normal s₀ t₀), isPseudoline_line s₀ t₀, fun p hp hpV => ?_, fun i => ?_⟩
  · have hv := represents_rep p
    rw [mem_line hv, dot_normal] at hp
    by_cases h2 : rep p 2 = 0
    · by_cases h1 : rep p 1 = 0
      · rw [h1, h2] at hp
        refine hv.ne_zero (funext fun k => ?_)
        fin_cases k
        · simpa using hp
        · exact h1
        · exact h2
      · refine hs₀.2 p hpV ?_
        rw [h2] at hp
        field_simp
        linarith
    · refine ht₀ p hpV ?_
      field_simp
      linarith
  · have hne : s₀ ≠ s i := fun e => hs₀.1 i e.symm
    exact ⟨_, lines_inter (cross_normal (t := t₀) (t' := t i) hne),
      lines_cross (cross_normal hne)⟩

/-! ## The projective plane is Hausdorff -/

/-- For nonzero vectors `v` and `u` this is the squared sine of their angle times `dot u u`.
It is invariant under nonzero rescaling of `v`. -/
private noncomputable def sine2 (u v : Fin 3 → ℝ) : ℝ := dot (cross v u) (cross v u) / dot v v

private theorem sine2_smul (u v : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0) :
    sine2 u (c • v) = sine2 u v := by
  unfold sine2
  have e1 : cross (c • v) u = c • cross v u := by
    ext k; fin_cases k <;> simp [cross] <;> ring
  have e2 : dot (c • v) (c • v) = c ^ 2 * dot v v := by
    simp only [dot, Pi.smul_apply, smul_eq_mul]; ring
  have e3 : dot (c • cross v u) (c • cross v u) = c ^ 2 * dot (cross v u) (cross v u) := by
    simp only [dot, Pi.smul_apply, smul_eq_mul]; ring
  rw [e1, e2, e3, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

private theorem cross_eq_zero {u w : Fin 3 → ℝ} (hu : u ≠ 0) (h : cross w u = 0) :
    ∃ c : ℝ, w = c • u := by
  have h0 : w 1 * u 2 - w 2 * u 1 = 0 := congrFun h 0
  have h1 : w 2 * u 0 - w 0 * u 2 = 0 := congrFun h 1
  have h2 : w 0 * u 1 - w 1 * u 0 = 0 := congrFun h 2
  have key : ∀ i j, w i * u j = w j * u i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | linear_combination h0
      | linear_combination -h0
      | linear_combination h1
      | linear_combination -h1
      | linear_combination h2
      | linear_combination -h2
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hu (funext h')
  refine ⟨w k / u k, funext fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hk]
  exact key i k

theorem rp2_t2Space : T2Space RP2 := by
  refine ⟨fun p q hpq => ?_⟩
  set u := rep p
  have hu := represents_rep p
  have hq := represents_rep q
  let f : RP2 → ℝ := fun x => sine2 u (rep x)
  have hf : Continuous f := by
    refine isQuotientMap_mk.continuous_iff.2 ?_
    have e : (f ∘ fun v : {v : Fin 3 → ℝ // v ≠ 0} => pt v.1 v.2) =
        fun v => sine2 u v.1 := by
      funext v
      obtain ⟨c, hc, e⟩ := (represents_rep (pt v.1 v.2)).exists_smul (represents_mk v.1 v.2)
      simp only [Function.comp_apply, f, e, sine2_smul u _ hc]
    rw [e]
    have hc : Continuous fun v : Fin 3 → ℝ => cross v u := by
      refine continuous_pi fun k => ?_
      fin_cases k <;> simp [cross] <;> fun_prop
    have hd : Continuous fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => dot x.1 x.2 := by
      unfold dot; fun_prop
    refine Continuous.div ((hd.comp (hc.prodMk hc)).comp continuous_subtype_val)
      ((hd.comp (continuous_id.prodMk continuous_id)).comp continuous_subtype_val) ?_
    intro v
    exact (dot_self_pos v.2).ne'
  refine separated_by_continuous hf ?_
  have hp0 : f p = 0 := by
    have : cross u u = 0 := by ext k; fin_cases k <;> simp [cross] <;> ring
    show sine2 u u = 0
    rw [sine2, this]
    simp [dot]
  have hq0 : 0 < f q := by
    refine div_pos (dot_self_pos fun h => hpq ?_) (dot_self_pos hq.ne_zero)
    obtain ⟨c, hc⟩ := cross_eq_zero hu.ne_zero h
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hq.ne_zero (by rw [hc, zero_smul])
    exact (hu.of_smul hc0 hc).unique hq
  rw [hp0]; exact hq0.ne

attribute [local instance] rp2_t2Space

theorem IsSimpleClosedCurve.isCompact {L : Set RP2} (h : IsSimpleClosedCurve L) :
    IsCompact L := by
  obtain ⟨γ, hγ, -, -, rfl⟩ := h
  exact isCompact_Icc.image_of_continuousOn hγ

theorem IsSimpleClosedCurve.isClosed {L : Set RP2} (h : IsSimpleClosedCurve L) :
    IsClosed L := h.isCompact.isClosed

/-- Every point has an open neighbourhood that meets only the pseudolines through it. -/
theorem PseudolineArrangement.exists_isOpen_avoid {n : ℕ} (A : PseudolineArrangement n)
    (p : RP2) : ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ i, p ∉ A.curve i → Disjoint U (A.curve i) := by
  refine ⟨(⋃ i ∈ {i | p ∉ A.curve i}, A.curve i)ᶜ, ?_, ?_, fun i hi => ?_⟩
  · exact ((Set.toFinite _).isClosed_biUnion
      fun i _ => (A.isPseudoline i).1.isClosed).isOpen_compl
  · simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists]
    exact fun i hi h => hi h
  · rw [disjoint_compl_left_iff_subset]
    exact subset_biUnion_of_mem (u := A.curve) hi

/-! ## Sides of a curve at a crossing -/

/-- A real function that is continuous and nonzero on two preconnected sets, and takes both
signs on their union, has one sign on the first and the other on the second. -/
theorem sign_split {α : Type*} [TopologicalSpace α] {P N : Set α} {ψ : α → ℝ}
    (hP : IsPreconnected P) (hN : IsPreconnected N) (hcP : ContinuousOn ψ P)
    (hcN : ContinuousOn ψ N) (h0 : ∀ x ∈ P ∪ N, ψ x ≠ 0) (hpos : ∃ x ∈ P ∪ N, 0 < ψ x)
    (hneg : ∃ x ∈ P ∪ N, ψ x < 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ x ∈ P, 0 < s * ψ x) ∧ ∀ x ∈ N, s * ψ x < 0 := by
  have cover : ∀ S ⊆ P ∪ N, ψ '' S ⊆ Ioi 0 ∪ Iio 0 := by
    rintro S hS _ ⟨x, hx, rfl⟩
    rcases lt_or_gt_of_ne (h0 x (hS hx)) with h | h
    · exact Or.inr h
    · exact Or.inl h
  have dj : Disjoint (Ioi (0 : ℝ)) (Iio 0) := by
    rw [Set.disjoint_left]; intro x h1 h2; exact lt_asymm h1 h2
  have sP := (hP.image ψ hcP).subset_or_subset isOpen_Ioi isOpen_Iio dj
    (cover P subset_union_left)
  have sN := (hN.image ψ hcN).subset_or_subset isOpen_Ioi isOpen_Iio dj
    (cover N subset_union_right)
  have mem : ∀ {S : Set α} {T : Set ℝ}, ψ '' S ⊆ T → ∀ x ∈ S, ψ x ∈ T :=
    fun h x hx => h ⟨x, hx, rfl⟩
  rcases sP with sP | sP <;> rcases sN with sN | sN
  · obtain ⟨x, hx, hx'⟩ := hneg
    rcases hx with hx | hx
    · exact absurd (mem sP x hx) (not_lt.2 hx'.le)
    · exact absurd (mem sN x hx) (not_lt.2 hx'.le)
  · refine ⟨1, Or.inl rfl, fun x hx => ?_, fun x hx => ?_⟩
    · simpa using mem sP x hx
    · simpa using mem sN x hx
  · refine ⟨-1, Or.inr rfl, fun x hx => ?_, fun x hx => ?_⟩
    · have := mem sP x hx; simp only [mem_Iio] at this; linarith
    · have := mem sN x hx; simp only [mem_Ioi] at this; linarith
  · obtain ⟨x, hx, hx'⟩ := hpos
    rcases hx with hx | hx
    · exact absurd (mem sP x hx) (not_lt.2 hx'.le)
    · exact absurd (mem sN x hx) (not_lt.2 hx'.le)

/-- The balls of `ℝ × ℝ` are squares. -/
theorem mem_ball_zero_iff' {z : ℝ × ℝ} {r : ℝ} :
    z ∈ ball (0 : ℝ × ℝ) r ↔ |z.1| < r ∧ |z.2| < r := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  simp

namespace IsCrossChart

variable {e f g : OpenPartialHomeomorph RP2 (ℝ × ℝ)} {K K' L : Set RP2} {p : RP2}

/-- A ball about the origin in the chart `f` that `f.symm` maps into a given neighbourhood of
`p`. -/
theorem exists_ball (hf : IsCrossChart f K L p) {U : Set RP2} (hU : U ∈ 𝓝 p) :
    ∃ r > 0, ball (0 : ℝ × ℝ) r ⊆ f.target ∧ f.symm '' ball 0 r ⊆ U := by
  have h0 := hf.zero_mem_target
  have h1 : f.symm ⁻¹' U ∈ 𝓝 ((0, 0) : ℝ × ℝ) :=
    (f.continuousAt_symm h0).preimage_mem_nhds (by rw [hf.symm_zero]; exact hU)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 (f.open_target.mem_nhds h0))
  refine ⟨r, hr, fun z hz => (hsub hz).2, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hsub hz).1

/-- **Two crossing charts at `p` that share the curve `L` see the same two sides of `L` near
`p`**, possibly swapped: there is a sign `s` such that, near the origin of `f`, the points above
`L` in `f` are the points on the side `s` of `L` in `e`. -/
theorem sides (he : IsCrossChart e K L p) (hf : IsCrossChart f K' L p) :
    ∃ r > 0, ball (0 : ℝ × ℝ) r ⊆ f.target ∧ f.symm '' ball 0 r ⊆ e.source ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z ∈ ball (0 : ℝ × ℝ) r,
        (0 < z.2 → 0 < s * (e (f.symm z)).2) ∧ (z.2 < 0 → s * (e (f.symm z)).2 < 0) := by
  obtain ⟨r, hr, hrt, hrs⟩ := hf.exists_ball (e.open_source.mem_nhds he.1)
  refine ⟨r, hr, hrt, hrs, ?_⟩
  set φ : ℝ × ℝ → ℝ := fun z => (e (f.symm z)).2
  have hφ : ContinuousOn φ (ball 0 r) :=
    continuous_snd.comp_continuousOn
      (e.continuousOn.comp (f.continuousOn_symm.mono hrt) fun z hz => hrs ⟨z, hz, rfl⟩)
  -- off the line `y = 0` of `f`, a point is off `L`, so off the line `y = 0` of `e`
  have hne : ∀ z ∈ ball (0 : ℝ × ℝ) r, z.2 ≠ 0 → φ z ≠ 0 := by
    intro z hz hz2 h
    have hq : f.symm z ∈ f.source := f.map_target (hrt hz)
    have hL : f.symm z ∈ L := (he.mem_right_iff (hrs ⟨z, hz, rfl⟩)).2 h
    rw [hf.mem_right_iff hq, f.right_inv (hrt hz)] at hL
    exact hz2 hL
  -- both sides of `L` in `e` come arbitrarily close to `p`
  have hW : f.source ∩ f ⁻¹' ball 0 r ∈ 𝓝 p := by
    refine (f.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hf.1, ?_⟩
    rw [mem_preimage, hf.2.1]; exact mem_ball_self hr
  obtain ⟨δ, hδ, hδt, hδs⟩ := he.exists_ball hW
  have hval : ∀ c : ℝ, c ≠ 0 → |c| < δ → ∃ z ∈ ball (0 : ℝ × ℝ) r, z.2 ≠ 0 ∧ φ z = c := by
    intro c hc hcδ
    have hw : ((0 : ℝ), c) ∈ ball (0 : ℝ × ℝ) δ := mem_ball_zero_iff'.2 ⟨by simpa using hδ, hcδ⟩
    obtain ⟨hq1, hq2⟩ := hδs ⟨_, hw, rfl⟩
    have hq : e.symm (0, c) ∈ e.source := e.map_target (hδt hw)
    have hec : e (e.symm (0, c)) = (0, c) := e.right_inv (hδt hw)
    refine ⟨f (e.symm (0, c)), hq2, fun h => ?_, ?_⟩
    · have hL : e.symm (0, c) ∈ L := (hf.mem_right_iff hq1).2 h
      rw [he.mem_right_iff hq, hec] at hL
      exact hc hL
    · simp only [φ, f.left_inv hq1, hec]
  have hδ2 : |δ / 2| < δ := by rw [abs_of_pos (by linarith)]; linarith
  have hδ2' : |-(δ / 2)| < δ := by rw [abs_neg]; exact hδ2
  obtain ⟨z₁, hz₁, hz₁2, hφ₁⟩ := hval (δ / 2) (by positivity) hδ2
  obtain ⟨z₂, hz₂, hz₂2, hφ₂⟩ := hval (-(δ / 2)) (by simp [hδ.ne']) hδ2'
  have hPb : Ioo (-r) r ×ˢ Ioo 0 r ⊆ ball (0 : ℝ × ℝ) r := fun z hz =>
    mem_ball_zero_iff'.2 ⟨abs_lt.2 hz.1, abs_lt.2 ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have hNb : Ioo (-r) r ×ˢ Ioo (-r) 0 ⊆ ball (0 : ℝ × ℝ) r := fun z hz =>
    mem_ball_zero_iff'.2 ⟨abs_lt.2 hz.1, abs_lt.2 ⟨hz.2.1, by linarith [hz.2.2]⟩⟩
  have hside : ∀ z ∈ ball (0 : ℝ × ℝ) r, z.2 ≠ 0 →
      z ∈ Ioo (-r) r ×ˢ Ioo 0 r ∨ z ∈ Ioo (-r) r ×ˢ Ioo (-r) 0 := by
    intro z hz hz2
    obtain ⟨h1, h2⟩ := mem_ball_zero_iff'.1 hz
    obtain ⟨h1, h1'⟩ := abs_lt.1 h1
    obtain ⟨h2, h2'⟩ := abs_lt.1 h2
    rcases lt_or_gt_of_ne hz2 with h | h
    · exact Or.inr ⟨⟨h1, h1'⟩, h2, h⟩
    · exact Or.inl ⟨⟨h1, h1'⟩, h, h2'⟩
  have hsplit := sign_split (P := Ioo (-r) r ×ˢ Ioo 0 r) (N := Ioo (-r) r ×ˢ Ioo (-r) 0)
    (ψ := φ) (isPreconnected_Ioo.prod isPreconnected_Ioo)
    (isPreconnected_Ioo.prod isPreconnected_Ioo) (hφ.mono hPb) (hφ.mono hNb) ?_ ?_ ?_
  · obtain ⟨s, hs, hP, hN⟩ := hsplit
    refine ⟨s, hs, fun z hz => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rcases hside z hz (ne_of_gt h) with h' | h'
      · exact hP z h'
      · exact absurd h'.2.2 (not_lt.2 h.le)
    · rcases hside z hz (ne_of_lt h) with h' | h'
      · exact absurd h'.2.1 (not_lt.2 h.le)
      · exact hN z h'
  · rintro z (hz | hz)
    · exact hne z (hPb hz) (ne_of_gt hz.2.1)
    · exact hne z (hNb hz) (ne_of_lt hz.2.2)
  · exact ⟨z₁, hside z₁ hz₁ hz₁2, by rw [hφ₁]; positivity⟩
  · exact ⟨z₂, hside z₂ hz₂ hz₂2, by rw [hφ₂]; linarith⟩

/-- **A curve that crosses `L` at `p` has points on both sides of `L` arbitrarily close to `p`**,
in every crossing chart `e` of `L` at `p`: the two halves of `K` near `p` in its own chart `f`
lie on opposite sides of `L` in `e`. -/
theorem branch_sides (he : IsCrossChart e K' L p) (hf : IsCrossChart f K L p) :
    ∃ r > 0, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t : ℝ, |t| < r →
      f.symm (0, t) ∈ K ∩ e.source ∧ (0 < t → 0 < s * (e (f.symm (0, t))).2) ∧
        (t < 0 → s * (e (f.symm (0, t))).2 < 0) := by
  obtain ⟨r, hr, hrt, hrs, s, hs, h⟩ := sides he hf
  refine ⟨r, hr, s, hs, fun t ht => ?_⟩
  have hz : ((0 : ℝ), t) ∈ ball (0 : ℝ × ℝ) r := mem_ball_zero_iff'.2 ⟨by simpa using hr, ht⟩
  refine ⟨⟨?_, hrs ⟨_, hz, rfl⟩⟩, by simpa using (h _ hz).1, by simpa using (h _ hz).2⟩
  rw [hf.mem_left_iff (f.map_target (hrt hz)), f.right_inv (hrt hz)]

private theorem pos_mul_of_sign {s x t : ℝ} (ht : t ≠ 0) (h1 : 0 < t → 0 < s * x)
    (h2 : t < 0 → s * x < 0) : 0 < t * (s * x) := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact mul_pos_of_neg_of_neg h (h2 h)
  · exact mul_pos h (h1 h)

/-- **A third curve through a crossing avoids two opposite quadrants.** Let `e` be a crossing
chart of `K₁` and `K₂` at `p`, and let a third curve `K₃` cross both of them at `p`. Near `p`,
the points of `K₃` other than `p` lie in the two opposite open quadrants of `e` on which the
product of the coordinates has a fixed sign `s`. -/
theorem quadrants {K₁ K₂ K₃ : Set RP2} (he : IsCrossChart e K₁ K₂ p)
    (hf : IsCrossChart f K₃ K₂ p) (hg : IsCrossChart g K₃ K₁ p) :
    ∃ r > 0, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t : ℝ, t ≠ 0 → |t| < r →
      f.symm (0, t) ∈ K₃ ∩ e.source ∧
        0 < s * ((e (f.symm (0, t))).1 * (e (f.symm (0, t))).2) := by
  obtain ⟨r₁, hr₁, -, hr₁s, s₁, hs₁, h₁⟩ := sides he hf
  obtain ⟨r₂, hr₂, -, -, s₂, hs₂, h₂⟩ := sides he.swap hg
  have hW₂ : g.source ∩ g ⁻¹' ball 0 r₂ ∈ 𝓝 p := by
    refine (g.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hg.1, ?_⟩
    rw [mem_preimage, hg.2.1]; exact mem_ball_self hr₂
  obtain ⟨ρ₀, hρ₀, hρ₀t, hρ₀s⟩ := hf.exists_ball hW₂
  set ρ := min ρ₀ r₁ with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ hr₁
  have hz : ∀ t : ℝ, |t| < ρ →
      ((0 : ℝ), t) ∈ ball (0 : ℝ × ℝ) ρ₀ ∧ ((0 : ℝ), t) ∈ ball (0 : ℝ × ℝ) r₁ := fun t ht =>
    ⟨mem_ball_zero_iff'.2 ⟨by simpa using hρ₀, lt_of_lt_of_le ht (min_le_left _ _)⟩,
      mem_ball_zero_iff'.2 ⟨by simpa using hr₁, lt_of_lt_of_le ht (min_le_right _ _)⟩⟩
  -- the half of `K₃` near `p`, read in the chart `f`
  have hqK : ∀ t : ℝ, |t| < ρ →
      f.symm (0, t) ∈ K₃ ∧ f.symm (0, t) ∈ f.source ∧ f (f.symm (0, t)) = (0, t) := by
    intro t ht
    have h0 := hρ₀t (hz t ht).1
    refine ⟨?_, f.map_target h0, f.right_inv h0⟩
    rw [hf.mem_left_iff (f.map_target h0), f.right_inv h0]
  have hqW : ∀ t : ℝ, |t| < ρ →
      f.symm (0, t) ∈ g.source ∧ g (f.symm (0, t)) ∈ ball (0 : ℝ × ℝ) r₂ :=
    fun t ht => hρ₀s ⟨_, (hz t ht).1, rfl⟩
  -- the same point read in the chart `g`, where `K₃` is again the line `x = 0`
  set ψ : ℝ → ℝ := fun t => (g (f.symm (0, t))).2 with hψdef
  have hg1 : ∀ t : ℝ, |t| < ρ → (g (f.symm (0, t))).1 = 0 := fun t ht =>
    (hg.mem_left_iff (hqW t ht).1).1 (hqK t ht).1
  have hψ0 : ∀ t : ℝ, t ≠ 0 → |t| < ρ → ψ t ≠ 0 := by
    intro t ht0 ht h
    have hgq : g (f.symm (0, t)) = g p := by rw [hg.2.1]; exact Prod.ext (hg1 t ht) h
    have hqp : f.symm (0, t) = p := g.injOn (hqW t ht).1 hg.1 hgq
    have := (hqK t ht).2.2
    rw [hqp, hf.2.1] at this
    exact ht0 (congrArg Prod.snd this).symm
  have hψc : ContinuousOn ψ (Ioo (-ρ) ρ) := by
    have hmaps : MapsTo (fun t : ℝ => ((0 : ℝ), t)) (Ioo (-ρ) ρ) f.target :=
      fun t ht => hρ₀t (hz t (abs_lt.2 ht)).1
    have h1 : ContinuousOn (fun t : ℝ => f.symm (0, t)) (Ioo (-ρ) ρ) :=
      f.continuousOn_symm.comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t)).continuousOn
        hmaps
    exact continuous_snd.comp_continuousOn
      (g.continuousOn.comp h1 fun t ht => (hqW t (abs_lt.2 ht)).1)
  -- `ψ` takes both signs: the two halves of `K₃` in `g` come back into the window of `f`
  have hW₁ : f.source ∩ f ⁻¹' ball 0 ρ ∈ 𝓝 p := by
    refine (f.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hf.1, ?_⟩
    rw [mem_preimage, hf.2.1]; exact mem_ball_self hρ
  obtain ⟨δ, hδ, hδt, hδs⟩ := hg.exists_ball hW₁
  have hval : ∀ c : ℝ, c ≠ 0 → |c| < δ → ∃ t, t ≠ 0 ∧ |t| < ρ ∧ ψ t = c := by
    intro c hc hcδ
    have hw : ((0 : ℝ), c) ∈ ball (0 : ℝ × ℝ) δ := mem_ball_zero_iff'.2 ⟨by simpa using hδ, hcδ⟩
    obtain ⟨hx1, hx2⟩ := hδs ⟨_, hw, rfl⟩
    have hxg : g.symm (0, c) ∈ g.source := g.map_target (hδt hw)
    have hgx : g (g.symm (0, c)) = (0, c) := g.right_inv (hδt hw)
    have hxK : g.symm (0, c) ∈ K₃ := (hg.mem_left_iff hxg).2 (by rw [hgx])
    have hfx1 : (f (g.symm (0, c))).1 = 0 := (hf.mem_left_iff hx1).1 hxK
    have hft : |(f (g.symm (0, c))).2| < ρ := (mem_ball_zero_iff'.1 hx2).2
    have hfx : f (g.symm (0, c)) = (0, (f (g.symm (0, c))).2) := Prod.ext hfx1 rfl
    have hqx : f.symm (0, (f (g.symm (0, c))).2) = g.symm (0, c) := by
      rw [← hfx]; exact f.left_inv hx1
    refine ⟨(f (g.symm (0, c))).2, fun h => ?_, hft, ?_⟩
    · have : f (g.symm (0, c)) = f p := by rw [hf.2.1, hfx, h]
      have hxp : g.symm (0, c) = p := f.injOn hx1 hf.1 this
      rw [hxp, hg.2.1] at hgx
      exact hc (congrArg Prod.snd hgx).symm
    · simp only [hψdef, hqx, hgx]
  have hδ2 : |δ / 2| < δ := by rw [abs_of_pos (by linarith)]; linarith
  have hδ2' : |-(δ / 2)| < δ := by rw [abs_neg]; exact hδ2
  obtain ⟨t₁, ht₁0, ht₁, hψ₁⟩ := hval (δ / 2) (by positivity) hδ2
  obtain ⟨t₂, ht₂0, ht₂, hψ₂⟩ := hval (-(δ / 2)) (by simp [hδ.ne']) hδ2'
  have memPN : ∀ t : ℝ, t ≠ 0 → |t| < ρ → t ∈ Ioo 0 ρ ∪ Ioo (-ρ) 0 := by
    intro t ht0 ht
    obtain ⟨a, b⟩ := abs_lt.1 ht
    rcases lt_or_gt_of_ne ht0 with h | h
    · exact Or.inr ⟨a, h⟩
    · exact Or.inl ⟨h, b⟩
  obtain ⟨s₃, hs₃, hP, hN⟩ := sign_split (P := Ioo 0 ρ) (N := Ioo (-ρ) 0) (ψ := ψ)
    isPreconnected_Ioo isPreconnected_Ioo
    (hψc.mono (Ioo_subset_Ioo (by linarith) le_rfl))
    (hψc.mono (Ioo_subset_Ioo le_rfl (by linarith)))
    (by
      rintro t (⟨a, b⟩ | ⟨a, b⟩)
      · exact hψ0 t (ne_of_gt a) (abs_lt.2 ⟨by linarith, b⟩)
      · exact hψ0 t (ne_of_lt b) (abs_lt.2 ⟨a, by linarith⟩))
    ⟨t₁, memPN t₁ ht₁0 ht₁, by rw [hψ₁]; positivity⟩
    ⟨t₂, memPN t₂ ht₂0 ht₂, by rw [hψ₂]; linarith⟩
  refine ⟨ρ, hρ, s₁ * s₂ * s₃, ?_, fun t ht0 ht => ⟨⟨(hqK t ht).1, hr₁s ⟨_, (hz t ht).2, rfl⟩⟩,
    ?_⟩⟩
  · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;>
      norm_num
  · have A : 0 < t * (s₁ * (e (f.symm (0, t))).2) :=
      pos_mul_of_sign ht0 (by simpa using (h₁ _ (hz t ht).2).1)
        (by simpa using (h₁ _ (hz t ht).2).2)
    have B : 0 < t * (s₃ * ψ t) :=
      pos_mul_of_sign ht0 (fun h => hP t ⟨h, (abs_lt.1 ht).2⟩)
        (fun h => hN t ⟨(abs_lt.1 ht).1, h⟩)
    have hgq : g (f.symm (0, t)) = (0, ψ t) := Prod.ext (hg1 t ht) rfl
    have hgs : g.symm (0, ψ t) = f.symm (0, t) := by rw [← hgq]; exact g.left_inv (hqW t ht).1
    have hb : ((0 : ℝ), ψ t) ∈ ball (0 : ℝ × ℝ) r₂ := by rw [← hgq]; exact (hqW t ht).2
    have C : 0 < ψ t * (s₂ * (e (f.symm (0, t))).1) := by
      have h := h₂ _ hb
      simp only [hgs, swapChart_apply, Prod.snd_swap] at h
      exact pos_mul_of_sign (hψ0 t ht0 ht) h.1 h.2
    have key : 0 < (s₁ * s₂ * s₃ * ((e (f.symm (0, t))).1 * (e (f.symm (0, t))).2)) *
        ((t * ψ t) * (t * ψ t)) := by
      have := mul_pos (mul_pos A B) C
      convert this using 1
      ring
    exact (mul_pos_iff_of_pos_right (mul_self_pos.2 (mul_ne_zero ht0 (hψ0 t ht0 ht)))).1 key

end IsCrossChart

/-! ## Moving an arrangement by a homeomorphism

A homeomorphism of the projective plane carries pseudolines, crossings, arrangements and lines
at infinity to the same objects. With a homeomorphism that straightens one pseudoline
(`PseudolineTame`), step 4 reduces to arrangements whose first pseudoline is the line `z = 0`
(`lineAtInfinity_of_tame`). -/

theorem IsSimpleClosedCurve.image {L : Set RP2} (h : IsSimpleClosedCurve L) (Φ : RP2 ≃ₜ RP2) :
    IsSimpleClosedCurve (Φ '' L) := by
  obtain ⟨γ, hc, h01, hinj, rfl⟩ := h
  refine ⟨Φ ∘ γ, Φ.continuous.comp_continuousOn hc, by simp [h01],
    Φ.injective.comp_injOn hinj, ?_⟩
  rw [image_comp]

theorem IsPseudoline.image {L : Set RP2} (h : IsPseudoline L) (Φ : RP2 ≃ₜ RP2) :
    IsPseudoline (Φ '' L) := by
  refine ⟨h.1.image Φ, ?_⟩
  rw [show (Φ '' L)ᶜ = Φ '' Lᶜ from (Φ.toEquiv.image_compl L).symm]
  exact h.2.image _ Φ.continuous.continuousOn

theorem IsCrossChart.image {e : OpenPartialHomeomorph RP2 (ℝ × ℝ)} {K L : Set RP2} {p : RP2}
    (h : IsCrossChart e K L p) (Φ : RP2 ≃ₜ RP2) :
    IsCrossChart (Φ.symm.transOpenPartialHomeomorph e) (Φ '' K) (Φ '' L) (Φ p) := by
  obtain ⟨hp, h0, hq⟩ := h
  refine ⟨?_, ?_, fun q hq' => ?_⟩
  · simpa using hp
  · simpa using h0
  · simp only [Homeomorph.transOpenPartialHomeomorph_source, mem_preimage] at hq'
    simp only [Homeomorph.transOpenPartialHomeomorph_apply, Function.comp_apply,
      Φ.image_eq_preimage_symm, mem_preimage]
    exact hq _ hq'

theorem CrossesAt.image {K L : Set RP2} {p : RP2} (h : CrossesAt K L p) (Φ : RP2 ≃ₜ RP2) :
    CrossesAt (Φ '' K) (Φ '' L) (Φ p) := by
  obtain ⟨e, he⟩ := h
  exact ⟨_, IsCrossChart.image he Φ⟩

namespace PseudolineArrangement

variable {n : ℕ} (A : PseudolineArrangement n)

/-- The image of an arrangement under a homeomorphism of the projective plane. -/
@[expose] noncomputable def map (Φ : RP2 ≃ₜ RP2) : PseudolineArrangement n where
  curve i := Φ '' A.curve i
  isPseudoline i := (A.isPseudoline i).image Φ
  distinct i j h := A.distinct (Φ.injective.image_injective h)
  crossing i j hij := by
    obtain ⟨p, hp, hc⟩ := A.crossing i j hij
    exact ⟨Φ p, by rw [← image_inter Φ.injective, hp, image_singleton], hc.image Φ⟩

@[simp] theorem map_curve (Φ : RP2 ≃ₜ RP2) (i : Fin n) : (A.map Φ).curve i = Φ '' A.curve i :=
  rfl

theorem map_vertices (Φ : RP2 ≃ₜ RP2) : (A.map Φ).vertices = Φ '' A.vertices := by
  ext q
  constructor
  · rintro ⟨i, j, hij, ⟨p, hi, rfl⟩, hj⟩
    obtain ⟨p', hj', e⟩ := hj
    rw [Φ.injective e] at hj'
    exact ⟨p, ⟨i, j, hij, hi, hj'⟩, rfl⟩
  · rintro ⟨p, ⟨i, j, hij, hi, hj⟩, rfl⟩
    exact ⟨i, j, hij, ⟨p, hi, rfl⟩, ⟨p, hj, rfl⟩⟩

theorem map_symm_map (Φ : RP2 ≃ₜ RP2) : (A.map Φ).map Φ.symm = A :=
  arrangement_ext fun i => by simp [image_image]

/-- A homeomorphism carries a line at infinity to a line at infinity of the image. -/
theorem IsLineAtInfinity.image {L : Set RP2} (h : IsLineAtInfinity A L) (Φ : RP2 ≃ₜ RP2) :
    IsLineAtInfinity (A.map Φ) (Φ '' L) := by
  obtain ⟨hL, hV, hc⟩ := h
  refine ⟨hL.image Φ, ?_, fun i => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ hq
    rw [map_vertices] at hq
    obtain ⟨p', hp', e⟩ := hq
    rw [Φ.injective e] at hp'
    exact hV p hp hp'
  · obtain ⟨p, hp, hcr⟩ := hc i
    exact ⟨Φ p, by rw [map_curve, ← image_inter Φ.injective, hp, image_singleton],
      hcr.image Φ⟩

end PseudolineArrangement

/-- The line `z = 0`. -/
@[expose] def lineZ : Set RP2 := line ![0, 0, 1]

/-- Every pseudoline is the image of the line `z = 0` under a homeomorphism of the projective
plane. The proof of `pseudolineTame` in `Tame.lean` uses Jordan–Schoenflies on the lift of
the pseudoline. -/
@[expose] def PseudolineTame : Prop :=
  ∀ L : Set RP2, IsPseudoline L → ∃ Φ : RP2 ≃ₜ RP2, Φ '' L = lineZ

/-- Step 4 for arrangements whose first pseudoline is the line `z = 0`. -/
@[expose] def StandardLineAtInfinity : Prop :=
  ∀ (n : ℕ) (A : PseudolineArrangement (n + 1)), A.curve 0 = lineZ → ∃ L, IsLineAtInfinity A L

/-- **Step 4 reduces to the standard position**: if every pseudoline can be straightened by a
homeomorphism, it is enough to find lines at infinity for arrangements whose first pseudoline is
the line `z = 0`. -/
theorem lineAtInfinity_of_tame (h₁ : PseudolineTame) (h₂ : StandardLineAtInfinity) :
    LineAtInfinityTheorem := by
  intro n A hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Φ, hΦ⟩ := h₁ _ (A.isPseudoline 0)
  obtain ⟨L, hL⟩ := h₂ m (A.map Φ) (by rw [PseudolineArrangement.map_curve, hΦ])
  exact ⟨Φ.symm '' L, by
    simpa [PseudolineArrangement.map_symm_map] using
      PseudolineArrangement.IsLineAtInfinity.image _ hL Φ.symm⟩

/-! ## Height above the line `z = 0`

`height p = z² / (x² + y² + z²)` for `p = [x : y : z]` vanishes exactly on the line `z = 0`.
If a compact set meets the line `z = 0` only inside an open set `U`, its height outside `U` is
bounded below by a positive constant. This keeps the pseudolines away from the push-off of the line
`z = 0` between its vertices. -/

private theorem height_smul (v : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • v) 2 ^ 2 / dot (c • v) (c • v) = v 2 ^ 2 / dot v v := by
  have e2 : dot (c • v) (c • v) = c ^ 2 * dot v v := by
    simp only [dot, Pi.smul_apply, smul_eq_mul]; ring
  rw [e2, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- The height of a point above the line `z = 0`. -/
@[expose] noncomputable def height (p : RP2) : ℝ := rep p 2 ^ 2 / dot (rep p) (rep p)

theorem height_eq {v : Fin 3 → ℝ} {p : RP2} (h : Represents v p) :
    height p = v 2 ^ 2 / dot v v := by
  obtain ⟨c, hc, e⟩ := (represents_rep p).exists_smul h
  simp only [height, e, height_smul v hc]

theorem continuous_height : Continuous height := by
  refine isQuotientMap_mk.continuous_iff.2 ?_
  have e : (height ∘ fun v : {v : Fin 3 → ℝ // v ≠ 0} => pt v.1 v.2) =
      fun v => v.1 2 ^ 2 / dot v.1 v.1 := by
    funext v
    exact height_eq (represents_mk v.1 v.2)
  rw [e]
  have hd : Continuous fun v : Fin 3 → ℝ => dot v v := by unfold dot; fun_prop
  refine Continuous.div (((continuous_apply 2).comp continuous_subtype_val).pow 2)
    (hd.comp continuous_subtype_val) fun v => ?_
  exact (dot_self_pos v.2).ne'

theorem height_nonneg (p : RP2) : 0 ≤ height p :=
  div_nonneg (sq_nonneg _) (dot_self_pos (represents_rep p).ne_zero).le

theorem height_eq_zero_iff {p : RP2} : height p = 0 ↔ p ∈ lineZ := by
  have hv := represents_rep p
  have hd := (dot_self_pos hv.ne_zero).ne'
  rw [height, div_eq_zero_iff, or_iff_left hd, pow_eq_zero_iff two_ne_zero, lineZ, mem_line hv]
  simp [dot]

/-- **Outside any open neighbourhood of its intersection with `z = 0`, a compact set stays at
a uniformly positive height.** -/
theorem IsCompact.exists_height_le {K U : Set RP2} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ∩ lineZ ⊆ U) : ∃ δ > 0, ∀ q ∈ K, q ∉ U → δ ≤ height q := by
  have hc : IsCompact (K ∩ Uᶜ) := hK.inter_right hU.isClosed_compl
  rcases (K ∩ Uᶜ).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun q hq hqU => ?_⟩
    exact absurd (show q ∈ K ∩ Uᶜ from ⟨hq, hqU⟩) (by simp [he])
  · obtain ⟨q₀, hq₀, hmin⟩ := hc.exists_isMinOn hne continuous_height.continuousOn
    refine ⟨height q₀, lt_of_le_of_ne (height_nonneg q₀) fun h => ?_, fun q hq hqU =>
      hmin ⟨hq, hqU⟩⟩
    exact hq₀.2 (hKU ⟨hq₀.1, height_eq_zero_iff.1 h.symm⟩)

/-! ## The push-off of the line `z = 0`

If, near each of its vertices on the line `z = 0`, the pseudolines of `A` are straight, then a
straight line `u x + s u y + z = 0` with `u` small enough is a line at infinity
(`exists_lineAtInfinity_of_straight`). It crosses `z = 0` at the point `[s : -1 : 0]`, chosen
off the vertices; it stays below any given height, so it misses the vertices off `z = 0` and the
parts of the pseudolines away from their vertices on `z = 0`; and near such a vertex it meets
each straight pseudoline in one point, close to the vertex. -/

theorem line_smul (a : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0) : line (c • a) = line a := by
  ext p
  obtain ⟨v, hv⟩ := exists_represents p
  rw [mem_line hv, mem_line hv]
  have : dot (c • a) v = c * dot a v := by simp only [dot, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, mul_eq_zero, or_iff_right hc]

/-- The line `u x + s u y + z = 0`. -/
@[expose] def pushLine (s u : ℝ) : Set RP2 := line ![u, s * u, 1]

theorem pushLine_eq (s : ℝ) {u : ℝ} (hu : u ≠ 0) : pushLine s u = line (normal s (1 / u)) := by
  have e : (![u, s * u, 1] : Fin 3 → ℝ) = u • normal s (1 / u) := by
    ext k; fin_cases k <;> simp [normal] <;> field_simp
  rw [pushLine, e, line_smul _ hu]

theorem isPseudoline_pushLine (s : ℝ) {u : ℝ} (hu : u ≠ 0) : IsPseudoline (pushLine s u) := by
  rw [pushLine_eq s hu]; exact isPseudoline_line _ _

theorem height_le_of_mem_pushLine {s u : ℝ} {p : RP2} (hp : p ∈ pushLine s u) :
    height p ≤ u ^ 2 * (1 + s ^ 2) := by
  have hv := represents_rep p
  rw [pushLine, mem_line hv] at hp
  rw [height_eq hv, div_le_iff₀ (dot_self_pos hv.ne_zero)]
  have h2 : rep p 2 = -(u * (rep p 0 + s * rep p 1)) := by
    simp [dot] at hp; linear_combination hp
  have key : u ^ 2 * (1 + s ^ 2) * dot (rep p) (rep p) - rep p 2 ^ 2 =
      u ^ 2 * (s * rep p 0 - rep p 1) ^ 2 + u ^ 2 * (1 + s ^ 2) * rep p 2 ^ 2 := by
    simp only [dot]; rw [h2]; ring
  nlinarith [key, mul_nonneg (sq_nonneg u) (sq_nonneg (s * rep p 0 - rep p 1)),
    mul_nonneg (mul_nonneg (sq_nonneg u) (by positivity : (0 : ℝ) ≤ 1 + s ^ 2))
      (sq_nonneg (rep p 2))]

/-- Points with homogeneous coordinates near a nonzero vector `f x₀` lie near its point. -/
theorem eventually_pt_mem {X : Type*} [TopologicalSpace X] {f : X → Fin 3 → ℝ} {x₀ : X}
    (hf : ContinuousAt f x₀) (h0 : f x₀ ≠ 0) {U : Set RP2} (hU : IsOpen U)
    (hmem : pt (f x₀) h0 ∈ U) : ∀ᶠ x in 𝓝 x₀, ∃ h : f x ≠ 0, pt (f x) h ∈ U := by
  have hne : IsOpen {v : Fin 3 → ℝ | v ≠ 0} := isOpen_ne
  set S : Set {v : Fin 3 → ℝ // v ≠ 0} := (fun v => pt v.1 v.2) ⁻¹' U
  have hS : IsOpen S := hU.preimage isQuotientMap_mk.continuous
  have hS' : IsOpen (Subtype.val '' S : Set (Fin 3 → ℝ)) := hne.isOpenMap_subtype_val S hS
  filter_upwards [hf.preimage_mem_nhds (hS'.mem_nhds ⟨⟨f x₀, h0⟩, hmem, rfl⟩)] with x hx
  obtain ⟨⟨w, hw0⟩, hw, hwx⟩ := hx
  simp only at hwx
  subst hwx
  exact ⟨hw0, hw⟩

/-- A crossing chart may be cut down to an open set on which a curve agrees with another. -/
theorem IsCrossChart.restr {e : OpenPartialHomeomorph RP2 (ℝ × ℝ)} {K L L' : Set RP2} {p : RP2}
    (h : IsCrossChart e K L p) {U : Set RP2} (hU : IsOpen U) (hp : p ∈ U)
    (hL : L' ∩ U = L ∩ U) : IsCrossChart (e.restrOpen U hU) K L' p := by
  obtain ⟨hp', h0, hq⟩ := h
  refine ⟨⟨hp', hp⟩, by simpa using h0, fun q hq' => ?_⟩
  rw [OpenPartialHomeomorph.restrOpen_source] at hq'
  rw [OpenPartialHomeomorph.coe_restrOpen]
  have hiff : q ∈ L' ↔ q ∈ L :=
    ⟨fun h => ((Set.ext_iff.1 hL q).1 ⟨h, hq'.2⟩).1,
      fun h => ((Set.ext_iff.1 hL q).2 ⟨h, hq'.2⟩).1⟩
  rw [hiff]
  exact hq q hq'.1

/-- `A` is straight at `v`: near `v`, every pseudoline of `A` through `v` is a straight line. -/
@[expose] def PseudolineArrangement.StraightAt {n : ℕ} (A : PseudolineArrangement n) (v : RP2) : Prop :=
  ∃ U, IsOpen U ∧ v ∈ U ∧
    ∀ i, v ∈ A.curve i → ∃ a : Fin 3 → ℝ, a ≠ 0 ∧ A.curve i ∩ U = line a ∩ U

private theorem exists_notMem_of_finite (S : Set ℝ) (hS : S.Finite) : ∃ x, x ∉ S := by
  obtain ⟨M, hM⟩ := hS.bddAbove
  exact ⟨M + 1, fun hx => by linarith [hM hx]⟩

private theorem cross_pushLine_lineZ (s : ℝ) {u : ℝ} (hu : u ≠ 0) :
    cross ![u, s * u, 1] ![0, 0, 1] ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [cross] at this
  exact hu this

/-- **The push-off.** If the pseudolines of `A` are straight near each vertex on the line
`z = 0`, and the first pseudoline is that line, then `A` has a line at infinity: a straight line
close to `z = 0`. -/
theorem exists_lineAtInfinity_of_straight {n : ℕ} (A : PseudolineArrangement (n + 1))
    (h0 : A.curve 0 = lineZ) (hs : ∀ v ∈ lineZ, v ∈ A.vertices → A.StraightAt v) :
    ∃ L, IsLineAtInfinity A L := by
  classical
  have hV := vertices_finite A
  -- the point `[s : -1 : 0]` where the push-off crosses `z = 0` is not a vertex
  have hg0 : ∀ s : ℝ, (![s, -1, 0] : Fin 3 → ℝ) ≠ 0 := fun s h => by
    have := congrFun h 1; simp at this
  have hginj : Function.Injective fun s : ℝ => pt _ (hg0 s) := by
    intro s s' h
    have h2 : Represents ![s', -1, 0] (pt _ (hg0 s)) := by
      rw [show pt _ (hg0 s) = pt _ (hg0 s') from h]; exact represents_mk _ _
    obtain ⟨c, -, e⟩ := (represents_mk _ (hg0 s)).exists_smul h2
    have e1 := congrFun e 1
    have e0 := congrFun e 0
    simp at e1 e0
    rw [e0, ← e1, one_mul]
  obtain ⟨s, hs₀⟩ := exists_notMem_of_finite _ (hV.preimage hginj.injOn)
  simp only [mem_preimage] at hs₀
  -- the vertices off `z = 0` lie above some height `δ₀`
  have hfin : (A.vertices ∩ lineZᶜ).Finite := hV.subset inter_subset_left
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ :=
    IsCompact.exists_height_le hfin.isCompact isOpen_empty fun q hq => hq.1.2 hq.2
  have ev_h : ∀ δ > 0, ∀ᶠ u in 𝓝[>] (0 : ℝ), u ^ 2 * (1 + s ^ 2) < δ := by
    intro δ hδ
    have ht : Tendsto (fun u : ℝ => u ^ 2 * (1 + s ^ 2)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun u : ℝ => u ^ 2 * (1 + s ^ 2) := by fun_prop
      simpa using hc.tendsto 0
    exact (ht.eventually (gt_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds
  have ev_ne : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ≠ 0 :=
    eventually_mem_nhdsWithin.mono fun u hu => ne_of_gt hu
  -- the push-off crosses every pseudoline once
  have ev_cross : ∀ i, ∀ᶠ u in 𝓝[>] (0 : ℝ),
      ∃ p, pushLine s u ∩ A.curve i = {p} ∧ CrossesAt (pushLine s u) (A.curve i) p := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [h0]
      filter_upwards [ev_ne] with u hu
      exact ⟨_, lines_inter (cross_pushLine_lineZ s hu), lines_cross (cross_pushLine_lineZ s hu)⟩
    · obtain ⟨v, hv, hvc⟩ := A.crossing 0 i (Ne.symm hi)
      have hv0 : v ∈ A.curve 0 := (show v ∈ A.curve 0 ∩ A.curve i by rw [hv]; rfl).1
      have hvi : v ∈ A.curve i := (show v ∈ A.curve 0 ∩ A.curve i by rw [hv]; rfl).2
      have hvZ : v ∈ lineZ := h0 ▸ hv0
      obtain ⟨U, hU, hvU, hstr⟩ := hs v hvZ ⟨0, i, Ne.symm hi, hv0, hvi⟩
      obtain ⟨a, ha, hUa⟩ := hstr i hvi
      -- the straight line `a` is not the line `z = 0`
      have hca : cross ![0, 0, 1] a ≠ 0 := by
        intro h
        obtain ⟨c, hc⟩ := cross_eq_zero ha h
        have hc0 : c ≠ 0 := by
          rintro rfl
          have := congrFun hc 2
          simp at this
        have hla : line a = lineZ := by rw [lineZ, hc, line_smul _ hc0]
        obtain ⟨e, he⟩ := hvc
        obtain ⟨r, hr, hrt, hrs⟩ := IsCrossChart.exists_ball he (hU.mem_nhds hvU)
        have hz : ((r / 2 : ℝ), (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) r :=
          mem_ball_zero_iff'.2 ⟨by rw [abs_of_pos (by linarith)]; linarith, by simpa using hr⟩
        have hq : e.symm (r / 2, 0) ∈ e.source := e.map_target (hrt hz)
        have hqe : e (e.symm (r / 2, 0)) = (r / 2, 0) := e.right_inv (hrt hz)
        have hqi : e.symm (r / 2, 0) ∈ A.curve i := by
          rw [IsCrossChart.mem_right_iff he hq, hqe]
        have hq0 : e.symm (r / 2, 0) ∈ A.curve 0 := by
          rw [h0, ← hla]
          exact ((Set.ext_iff.1 hUa _).1 ⟨hqi, hrs ⟨_, hz, rfl⟩⟩).1
        rw [IsCrossChart.mem_left_iff he hq, hqe] at hq0
        simp at hq0
        linarith
      -- away from `U`, the pseudoline `i` stays above some height `δ`
      have hK : A.curve i ∩ lineZ ⊆ U := by
        intro q hq
        have : q ∈ A.curve 0 ∩ A.curve i := ⟨h0 ▸ hq.2, hq.1⟩
        rw [hv, mem_singleton_iff] at this
        rw [this]; exact hvU
      obtain ⟨δ, hδ, hδ'⟩ := IsCompact.exists_height_le (A.isPseudoline i).1.isCompact hU hK
      -- the crossing point of the push-off and the line `a` tends to `v`
      set F : ℝ → Fin 3 → ℝ := fun u => cross ![u, s * u, 1] a with hFdef
      have hF : Continuous F := by
        refine continuous_pi fun k => ?_
        fin_cases k <;> simp [F, cross] <;> fun_prop
      have hF0 : F 0 = cross ![0, 0, 1] a := by simp [F]
      have hF0' : F 0 ≠ 0 := hF0 ▸ hca
      have hva : v ∈ line a := ((Set.ext_iff.1 hUa v).1 ⟨hvi, hvU⟩).1
      have hFv : pt (F 0) hF0' = v := by
        have h1 := lines_inter hca
        have : v ∈ line ![0, 0, 1] ∩ line a := ⟨hvZ, hva⟩
        rw [h1, mem_singleton_iff] at this
        rw [this]
        exact (Represents.of_smul one_ne_zero (by rw [one_smul, hF0])
          (represents_mk (F 0) hF0')).unique (represents_mk _ hca)
      have ev := eventually_pt_mem hF.continuousAt hF0' hU (by rw [hFv]; exact hvU)
      filter_upwards [ev.filter_mono nhdsWithin_le_nhds, ev_h δ hδ] with u hFu hu
      obtain ⟨hFu, hwU⟩ := hFu
      have hint : line ![u, s * u, 1] ∩ line a = {pt (F u) hFu} := lines_inter hFu
      refine ⟨pt (F u) hFu, ?_, ?_⟩
      · ext q
        constructor
        · rintro ⟨hq1, hq2⟩
          have hqU : q ∈ U := by
            by_contra hqU
            have := hδ' q hq2 hqU
            have := height_le_of_mem_pushLine hq1
            linarith
          have hqa : q ∈ line a := ((Set.ext_iff.1 hUa q).1 ⟨hq2, hqU⟩).1
          have : q ∈ line ![u, s * u, 1] ∩ line a := ⟨hq1, hqa⟩
          rwa [hint] at this
        · intro hq
          rw [mem_singleton_iff] at hq
          subst hq
          have hw : pt (F u) hFu ∈ line ![u, s * u, 1] ∩ line a := by rw [hint]; rfl
          exact ⟨hw.1, ((Set.ext_iff.1 hUa _).2 ⟨hw.2, hwU⟩).1⟩
      · obtain ⟨e, he⟩ := lines_cross hFu
        exact ⟨_, IsCrossChart.restr he hU hwU hUa⟩
  -- the push-off misses every vertex
  have ev_vert : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ p ∈ pushLine s u, p ∉ A.vertices := by
    filter_upwards [ev_h δ₀ hδ₀, ev_ne] with u hu hu0 p hp hpV
    by_cases hpZ : p ∈ lineZ
    · have hc := cross_pushLine_lineZ s hu0
      have hmem : p ∈ line ![u, s * u, 1] ∩ line ![0, 0, 1] := ⟨hp, hpZ⟩
      rw [lines_inter hc, mem_singleton_iff] at hmem
      have hcs : cross ![u, s * u, 1] ![0, 0, 1] = u • ![s, -1, 0] := by
        ext k; fin_cases k <;> simp [cross, mul_comm]
      have hps : p = pt _ (hg0 s) := by
        rw [hmem]
        exact (represents_mk _ hc).unique ((represents_mk _ (hg0 s)).of_smul hu0 hcs)
      exact hs₀ (hps ▸ hpV)
    · have := hδ₀' p ⟨hpV, hpZ⟩ (notMem_empty p)
      have := height_le_of_mem_pushLine hp
      linarith
  obtain ⟨u, ⟨hu, hcr⟩, hvt⟩ := ((ev_ne.and (eventually_all.2 ev_cross)).and ev_vert).exists
  exact ⟨pushLine s u, isPseudoline_pushLine s hu, hvt, hcr⟩

/-- Near each vertex on the line `z = 0`, the pseudolines through it can be made straight by a
homeomorphism of the projective plane that keeps the line `z = 0`. `Straighten.lean` reduces this to straightening one more
curve at a time in the plane, proved by `planeOneStep` in `OneStep.lean`. -/
@[expose] def LocalStraightening : Prop :=
  ∀ (n : ℕ) (A : PseudolineArrangement (n + 1)), A.curve 0 = lineZ →
    ∃ Φ : RP2 ≃ₜ RP2, Φ '' lineZ = lineZ ∧
      ∀ v ∈ lineZ, v ∈ (A.map Φ).vertices → (A.map Φ).StraightAt v

theorem standardLineAtInfinity_of_straightening (h : LocalStraightening) :
    StandardLineAtInfinity := by
  intro n A h0
  obtain ⟨Φ, hΦ, hst⟩ := h n A h0
  obtain ⟨L, hL⟩ := exists_lineAtInfinity_of_straight (A.map Φ)
    (by rw [PseudolineArrangement.map_curve, h0, hΦ]) hst
  exact ⟨Φ.symm '' L, by
    simpa [PseudolineArrangement.map_symm_map] using
      PseudolineArrangement.IsLineAtInfinity.image _ hL Φ.symm⟩

/-- **Step 4 from its two remaining inputs.** -/
theorem lineAtInfinity_of_tame_of_straightening (h₁ : PseudolineTame)
    (h₂ : LocalStraightening) : LineAtInfinityTheorem :=
  lineAtInfinity_of_tame h₁ (standardLineAtInfinity_of_straightening h₂)

end PseudolineNOver3LowerBou
