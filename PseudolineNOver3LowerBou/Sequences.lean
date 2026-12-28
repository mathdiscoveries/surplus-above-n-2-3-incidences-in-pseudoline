/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Sides
public import PseudolineNOver3LowerBou.Sweep
public import PseudolineNOver3LowerBou.Transfer

@[expose] public section

/-! # From a line at infinity to the finite data of the sweep

Step 5 of the plan for `WiringIncidence`. Given an arrangement `A` and a line at infinity for
it (`LineAtInfinity A`), this file produces exactly what `wiringIncidence_of_localSequences`
takes: `L : LocalSequences n`, a numbering `σ` of the pseudolines and injective points
`pt : Fin L.m → RP2` with `σ i ∈ L.lines u → pt u ∈ A.curve i`
(`LineAtInfinity.exists_localSequences`). With it, `WiringIncidence` follows from the
existence of lines at infinity alone (`wiringIncidence_of_lineAtInfinity`).

The construction, on the sphere `S2`:

* the line at infinity lifts to a symmetric loop `f` with two sides `H` and `-H`
  (`IsPseudoline.exists_isSides`); every point off the line has one lift `up q` in `H`;
* pseudoline `i` meets the line at infinity at `proj (f (τ i))` with `τ i ∈ [0, 1/2)`; the
  numbering `σ` orders the pseudolines by `τ`;
* the lift of pseudoline `i` has an arc in `H` from `f (τ i)` to `-f (τ i)`, and the position
  `pos i q` of a point `q` of the pseudoline is the parameter of `up q` on that arc;
* the three-line condition comes from the sides of the lifted pseudolines alone
  (`IsHemiArc.lt_iff`, `IsSymLoop.side_iff`): for lines `a < b < c`, the arcs of `b` and `c`
  start on the same side of the lift of `a`, and the arcs of `a` and `b` on the same side of
  the lift of `c`.

The topological facts the combinatorics uses are collected in `ArcData`. -/

open Set Topology Pointwise

namespace PseudolineNOver3LowerBou

/-! ## The line at infinity -/

/-- A line at infinity for `A`: a pseudoline through no vertex of `A` that meets every
pseudoline of `A` in exactly one point and crosses it there. The fields are word for word the
three conjuncts of `IsLineAtInfinity A line` in `Infinity.lean`.
`IsPseudoline L ∧ (∀ p ∈ L, p ∉ A.vertices) ∧ ∀ i, ∃ p, L ∩ A.curve i = {p} ∧
CrossesAt L (A.curve i) p`. The crossing charts are not used below. -/
structure LineAtInfinity {n : ℕ} (A : PseudolineArrangement n) where
  /-- The line at infinity. -/
  line : Set RP2
  /-- It is a pseudoline. -/
  isPseudoline : IsPseudoline line
  /-- It passes through no vertex. -/
  notMem_vertices : ∀ p ∈ line, p ∉ A.vertices
  /-- It meets every pseudoline once and crosses it there. -/
  meet : ∀ i, ∃ p, line ∩ A.curve i = {p} ∧ CrossesAt line (A.curve i) p

/-! ## Vertices -/

namespace PseudolineArrangement

variable {n : ℕ} (A : PseudolineArrangement n)

/-- Two distinct pseudolines have only one common point. -/
theorem eq_of_mem_curve {i j : Fin n} (hij : i ≠ j) {x y : RP2} (hxi : x ∈ A.curve i)
    (hxj : x ∈ A.curve j) (hyi : y ∈ A.curve i) (hyj : y ∈ A.curve j) : x = y := by
  obtain ⟨p, hp, -⟩ := A.crossing i j hij
  have hx : x ∈ A.curve i ∩ A.curve j := ⟨hxi, hxj⟩
  have hy : y ∈ A.curve i ∩ A.curve j := ⟨hyi, hyj⟩
  rw [hp] at hx hy
  exact (mem_singleton_iff.1 hx).trans (mem_singleton_iff.1 hy).symm

/-- The number of vertices. -/
noncomputable def numVerts : ℕ := (vertices_finite A).toFinset.card

/-- The vertices, numbered. -/
noncomputable def vertex (u : Fin A.numVerts) : RP2 :=
  ((vertices_finite A).toFinset.equivFin.symm u : RP2)

theorem vertex_mem (u : Fin A.numVerts) : A.vertex u ∈ A.vertices :=
  (vertices_finite A).mem_toFinset.1 ((vertices_finite A).toFinset.equivFin.symm u).2

theorem vertex_injective : Function.Injective A.vertex := fun _ _ h =>
  (vertices_finite A).toFinset.equivFin.symm.injective (Subtype.ext h)

theorem exists_vertex_eq {p : RP2} (hp : p ∈ A.vertices) : ∃ u, A.vertex u = p :=
  ⟨(vertices_finite A).toFinset.equivFin ⟨p, (vertices_finite A).mem_toFinset.2 hp⟩, by
    simp only [vertex, Equiv.symm_apply_apply]⟩

end PseudolineArrangement

/-! ## The data read off the topology -/

/-- What the combinatorics needs from the topology. `τ` orders the pseudolines along the line
at infinity `L`; `pos i q` is the position of the point `q` along pseudoline `i`, read from
`L`; `sideOf k` is one side of the lift of pseudoline `k`, `start j` is the start of the arc of
pseudoline `j`, and `up q` is the lift of `q`. -/
structure ArcData {n : ℕ} (A : PseudolineArrangement n) (L : Set RP2) where
  /-- The lift of a point to a hemisphere. -/
  up : RP2 → S2
  /-- Where each pseudoline meets the line at infinity. -/
  τ : Fin n → ℝ
  τ_inj : Function.Injective τ
  /-- The position of a point along a pseudoline. -/
  pos : Fin n → RP2 → ℝ
  /-- One side of the lift of each pseudoline. -/
  sideOf : Fin n → Set S2
  /-- The start of the arc of each pseudoline. -/
  start : Fin n → S2
  pos_inj : ∀ i q q', q ∈ A.curve i → q' ∈ A.curve i → q ∉ L → q' ∉ L →
    pos i q = pos i q' → q = q'
  /-- A point of pseudoline `j` off pseudoline `k` comes before their common point exactly
  when it is on the side of `k` where `j` starts. -/
  pos_lt_iff : ∀ j k, j ≠ k → ∀ x, x ∈ A.curve j → x ∈ A.curve k → ∀ q, q ∈ A.curve j →
    q ∉ A.curve k → q ∉ L →
      (pos j q < pos j x ↔ (up q ∈ sideOf k ↔ start j ∈ sideOf k))
  /-- The pseudolines after `k` along `L` start on the same side of `k`. -/
  start_iff_of_lt : ∀ k j j', τ k < τ j → τ k < τ j' →
    (start j ∈ sideOf k ↔ start j' ∈ sideOf k)
  /-- So do the pseudolines before `k`. -/
  start_iff_of_gt : ∀ k j j', τ j < τ k → τ j' < τ k →
    (start j ∈ sideOf k ↔ start j' ∈ sideOf k)

/-- **The topology gives the data.** -/
theorem LineAtInfinity.nonempty_arcData {n : ℕ} {A : PseudolineArrangement n}
    (I : LineAtInfinity A) : Nonempty (ArcData A I.line) := by
  classical
  obtain ⟨f, hf, hfL⟩ := I.isPseudoline.exists_isSymLoop
  obtain ⟨H, hH⟩ := I.isPseudoline.exists_isSides
  choose p hp hcr using I.meet
  choose g hg hgK using fun i => (A.isPseudoline i).exists_isSymLoop
  choose P hP using fun i => (A.isPseudoline i).exists_isSides
  have hpm : ∀ i, p i ∈ I.line ∩ A.curve i := fun i => by rw [hp i]; exact Set.mem_singleton _
  have hvert : ∀ {i j : Fin n} {q : RP2}, i ≠ j → q ∈ A.curve i → q ∈ A.curve j →
      q ∉ I.line := fun hij hi hj hL => I.notMem_vertices _ hL ⟨_, _, hij, hi, hj⟩
  have hpk : ∀ {i k : Fin n}, i ≠ k → p i ∉ A.curve k :=
    fun hik hk => hvert hik (hpm _).2 hk (hpm _).1
  have hfCL : ∀ t ∈ Icc (0 : ℝ) 1, proj (f t) ∈ I.line := fun t ht => by
    have : f t ∈ f '' Icc 0 1 := mem_image_of_mem f ht
    rw [hfL] at this
    exact this
  -- Where the pseudolines meet the line at infinity.
  have hτex : ∀ i, ∃ t ∈ Ico (0 : ℝ) (1 / 2), proj (f t) = p i := by
    intro i
    obtain ⟨v, hv⟩ := proj_surjective (p i)
    have : v ∈ f '' Icc 0 1 := by
      rw [hfL]
      show proj v ∈ I.line
      rw [hv]
      exact (hpm i).1
    obtain ⟨t, ht, htv⟩ := hf.exists_half_param this
    exact ⟨t, ht, htv.trans hv⟩
  choose τ hτ hτp using hτex
  have hτinj : Function.Injective τ := by
    intro i j hij
    by_contra hne
    have : p i = p j := by rw [← hτp i, ← hτp j, hij]
    exact hpk hne (by rw [this]; exact (hpm j).2)
  have haL : ∀ i, f (τ i) ∈ proj ⁻¹' I.line := fun i =>
    show proj (f (τ i)) ∈ I.line by rw [hτp]; exact (hpm i).1
  have hag : ∀ i, f (τ i) ∈ g i '' Icc 0 1 := fun i => by
    rw [hgK]
    show proj (f (τ i)) ∈ A.curve i
    rw [hτp]
    exact (hpm i).2
  have hmeetL : ∀ i, ∀ v ∈ g i '' Icc 0 1, v ∈ proj ⁻¹' I.line →
      v = f (τ i) ∨ v = -f (τ i) := by
    intro i v hv hvL
    rw [hgK] at hv
    have : proj v ∈ I.line ∩ A.curve i := ⟨hvL, hv⟩
    rw [hp i] at this
    exact proj_eq_proj_iff.1 ((hτp i).trans (mem_singleton_iff.1 this).symm)
  -- The arcs of the pseudolines in the hemisphere `H`.
  choose h hh using fun i =>
    (hg i).exists_isHemiArc hH (neg_proj_preimage I.line) (hag i) (haL i) (hmeetL i)
  -- The lift of a point off the line at infinity to `H`.
  have hupex : ∀ q : RP2, ∃ v : S2, q ∉ I.line → v ∈ H ∧ proj v = q := by
    intro q
    obtain ⟨w, rfl⟩ := proj_surjective q
    by_cases hw : w ∈ H
    · exact ⟨w, fun _ => ⟨hw, rfl⟩⟩
    · refine ⟨-w, fun hq => ⟨?_, proj_neg w⟩⟩
      rcases hH.mem_or_neg_mem (show w ∉ proj ⁻¹' I.line from hq) with hw' | hw'
      · exact absurd hw' hw
      · exact Set.mem_neg.1 hw'
  choose up hup using hupex
  -- The position of a point along a pseudoline.
  have hposex : ∀ (i : Fin n) (q : RP2), ∃ s : ℝ, q ∈ A.curve i → q ∉ I.line →
      s ∈ Ioo (0 : ℝ) (1 / 2) ∧ h i s = up q := by
    intro i q
    by_cases hq : q ∈ A.curve i ∧ q ∉ I.line
    · obtain ⟨s, hs, hsq⟩ := (hh i).onto (up q) (by
        rw [hgK]
        show proj (up q) ∈ A.curve i
        rw [(hup q hq.2).2]
        exact hq.1) (hup q hq.2).1
      exact ⟨s, fun _ _ => ⟨hs, hsq⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
  choose pos hpos using hposex
  -- Pseudoline `k` meets the line at infinity only at `± f (τ k)`.
  have hmeetk : ∀ k, ∀ t ∈ Ico (0 : ℝ) 1, f t ∈ proj ⁻¹' A.curve k →
      f t = f (τ k) ∨ f t = -f (τ k) := by
    intro k t ht hk
    have : proj (f t) ∈ I.line ∩ A.curve k := ⟨hfCL t (Ico_subset_Icc_self ht), hk⟩
    rw [hp k] at this
    exact proj_eq_proj_iff.1 ((hτp k).trans (mem_singleton_iff.1 this).symm)
  refine ⟨⟨up, τ, hτinj, pos, P, fun i => f (τ i), ?_, ?_, ?_, ?_⟩⟩
  · intro i q q' hq hq' hqL hq'L he
    have he' : pos i q = pos i q' := he
    have hu : up q = up q' := by
      rw [← (hpos i q hq hqL).2, ← (hpos i q' hq' hq'L).2, he']
    rw [← (hup q hqL).2, ← (hup q' hq'L).2, hu]
  · intro j k hjk x hxj hxk q hqj hqk hqL
    have hxL : x ∉ I.line := hvert hjk hxj hxk
    obtain ⟨hxH, hxp⟩ := hup x hxL
    obtain ⟨hsx, hx⟩ := hpos j x hxj hxL
    obtain ⟨hsq, hq⟩ := hpos j q hqj hqL
    have hmeet : ∀ v ∈ g j '' Icc 0 1, v ∈ proj ⁻¹' A.curve k →
        v = up x ∨ v = -up x := by
      intro v hv hvk
      rw [hgK] at hv
      have : proj v = proj (up x) := by
        rw [hxp]
        exact A.eq_of_mem_curve hjk hv hvk hxj hxk
      exact proj_eq_proj_iff.1 this.symm
    have hlt := (hh j).lt_iff (hP k) (neg_proj_preimage (A.curve k))
      (fun h' => hH.notMem_of_mem h' (haL j))
      (fun h' => hH.notMem_of_mem h' ((neg_mem_iff_of_neg_eq (neg_proj_preimage _)).2 (haL j)))
      hH.disjoint hxH (show proj (up x) ∈ A.curve k by rw [hxp]; exact hxk) hmeet hsx hx
      (Ioo_subset_Icc_self hsq)
      (by rw [hq]; show proj (up q) ∉ A.curve k; rw [(hup q hqL).2]; exact hqk)
    rw [hq] at hlt
    exact hlt
  · intro k j j' hkj hkj'
    exact hf.side_iff (hP k) (hτ k) (hmeetk k) ⟨hkj, by linarith [(hτ j).2, (hτ k).1]⟩
      ⟨hkj', by linarith [(hτ j').2, (hτ k).1]⟩
  · intro k j j' hjk hj'k
    have hs : ∀ i, τ i < τ k → (f (τ i) ∈ P k ↔ f (τ i + 1 / 2) ∉ P k) := by
      intro i hik
      have hmem : τ i + 1 / 2 ∈ Ioo (τ k) (τ k + 1 / 2) :=
        ⟨by linarith [(hτ k).2, (hτ i).1], by linarith⟩
      have hnot := hf.notMem_of_meet (hτ k) (hmeetk k) hmem
      rw [← (hP k).neg_mem_iff hnot, hf.half (τ i) ⟨(hτ i).1, (hτ i).2.le⟩, neg_neg]
    show f (τ j) ∈ P k ↔ f (τ j') ∈ P k
    rw [hs j hjk, hs j' hj'k]
    exact not_congr (hf.side_iff (hP k) (hτ k) (hmeetk k)
      ⟨by linarith [(hτ k).2, (hτ j).1], by linarith⟩
      ⟨by linarith [(hτ k).2, (hτ j').1], by linarith⟩)

/-! ## The combinatorics -/


/-- Counting the points below: an order-preserving map to `ℕ`. -/
theorem card_filter_lt_lt_iff {α : Type*} [Fintype α] (φ : α → ℝ) (u w : α) :
    (Finset.univ.filter fun x => φ x < φ u).card <
        (Finset.univ.filter fun x => φ x < φ w).card ↔ φ u < φ w := by
  constructor
  · intro h
    by_contra h'
    refine absurd h (not_lt.2 (Finset.card_le_card fun x hx => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    linarith [not_lt.1 h']
  · intro h
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      linarith
    · have := hsub (show u ∈ Finset.univ.filter fun x => φ x < φ w by simp [h])
      simp at this

theorem card_filter_lt_lt {n : ℕ} (τ : Fin n → ℝ) (i : Fin n) :
    (Finset.univ.filter fun j => τ j < τ i).card < n := by
  have : (Finset.univ.filter fun j => τ j < τ i) ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _, fun h => ?_⟩
    have := h (Finset.mem_univ i)
    simp at this
  simpa using Finset.card_lt_card this

theorem lt_iff_lt_of_ne {a b c d : ℝ} (h1 : a ≠ b) (h2 : c ≠ d) (h : b < a ↔ d < c) :
    a < b ↔ c < d := by
  constructor
  · intro hab
    rcases lt_or_gt_of_ne h2 with h' | h'
    · exact h'
    · exact absurd (h.2 h') (lt_asymm hab)
  · intro hcd
    rcases lt_or_gt_of_ne h1 with h' | h'
    · exact h'
    · exact absurd (h.1 h') (lt_asymm hcd)

namespace ArcData

variable {n : ℕ} {A : PseudolineArrangement n} {L : Set RP2} (D : ArcData A L)

/-- The label of a pseudoline: the number of pseudolines before it along the line at
infinity. -/
noncomputable def label (i : Fin n) : Fin n :=
  ⟨(Finset.univ.filter fun j => D.τ j < D.τ i).card, card_filter_lt_lt D.τ i⟩

theorem label_lt_iff {i j : Fin n} : D.label i < D.label j ↔ D.τ i < D.τ j := by
  rw [label, label, Fin.mk_lt_mk]
  exact card_filter_lt_lt_iff D.τ i j

theorem label_injective : Function.Injective D.label := by
  intro i j h
  refine D.τ_inj (le_antisymm (not_lt.1 fun h' => ?_) (not_lt.1 fun h' => ?_))
  · have := D.label_lt_iff.2 h'
    rw [h] at this
    exact lt_irrefl _ this
  · have := D.label_lt_iff.2 h'
    rw [h] at this
    exact lt_irrefl _ this

/-- The numbering of the pseudolines in their order along the line at infinity. -/
noncomputable def σ : Equiv.Perm (Fin n) :=
  Equiv.ofBijective D.label (Finite.injective_iff_bijective.1 D.label_injective)

theorem σ_apply (i : Fin n) : D.σ i = D.label i := rfl

theorem lt_iff_τ_lt {a b : Fin n} : a < b ↔ D.τ (D.σ.symm a) < D.τ (D.σ.symm b) := by
  rw [← D.label_lt_iff, ← σ_apply, ← σ_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

open scoped Classical in
/-- The pseudolines through vertex `u`, by their labels. -/
noncomputable def lines (u : Fin A.numVerts) : Finset (Fin n) :=
  (Finset.univ.filter fun i => A.vertex u ∈ A.curve i).map D.σ.toEmbedding

theorem mem_lines {u : Fin A.numVerts} {j : Fin n} :
    j ∈ D.lines u ↔ A.vertex u ∈ A.curve (D.σ.symm j) := by
  classical
  simp only [lines, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The position of vertex `u` along the pseudoline labelled `j`, counted in vertices. -/
noncomputable def rank (j : Fin n) (u : Fin A.numVerts) : ℕ :=
  (Finset.univ.filter fun w =>
    D.pos (D.σ.symm j) (A.vertex w) < D.pos (D.σ.symm j) (A.vertex u)).card

theorem rank_lt_iff {j : Fin n} {u w : Fin A.numVerts} :
    D.rank j u < D.rank j w ↔
      D.pos (D.σ.symm j) (A.vertex u) < D.pos (D.σ.symm j) (A.vertex w) :=
  card_filter_lt_lt_iff (fun w => D.pos (D.σ.symm j) (A.vertex w)) u w

/-- **The data give `LocalSequences`.** -/
noncomputable def localSequences (hL : ∀ p ∈ L, p ∉ A.vertices) : LocalSequences n where
  m := A.numVerts
  lines := D.lines
  two_le_card u := by
    obtain ⟨i, j, hij, hi, hj⟩ := A.vertex_mem u
    refine Nat.succ_le_of_lt (Finset.one_lt_card.2 ⟨D.σ i, ?_, D.σ j, ?_, ?_⟩)
    · rw [D.mem_lines, Equiv.symm_apply_apply]; exact hi
    · rw [D.mem_lines, Equiv.symm_apply_apply]; exact hj
    · exact fun h => hij (D.σ.injective h)
  meet i j hij := by
    have hne : D.σ.symm i ≠ D.σ.symm j := fun h => hij (D.σ.symm.injective h)
    obtain ⟨p, hp, -⟩ := A.crossing _ _ hne
    have hpm : p ∈ A.curve (D.σ.symm i) ∩ A.curve (D.σ.symm j) := by
      rw [hp]; exact Set.mem_singleton _
    obtain ⟨u, hu⟩ := A.exists_vertex_eq ⟨_, _, hne, hpm.1, hpm.2⟩
    exact ⟨u, by rw [D.mem_lines, hu]; exact hpm.1, by rw [D.mem_lines, hu]; exact hpm.2⟩
  meet_unique i j hij u v hiu hju hiv hjv := by
    rw [D.mem_lines] at hiu hju hiv hjv
    exact A.vertex_injective (A.eq_of_mem_curve (fun h => hij (D.σ.symm.injective h)) hiu hju
      hiv hjv)
  rank := D.rank
  rank_inj i u v hu hv h := by
    rw [D.mem_lines] at hu hv
    refine A.vertex_injective (D.pos_inj _ _ _ hu hv (fun h' => hL _ h' (A.vertex_mem u))
      (fun h' => hL _ h' (A.vertex_mem v)) (le_antisymm ?_ ?_))
    · refine not_lt.1 fun h' => ?_
      have := D.rank_lt_iff.2 h'
      rw [h] at this
      exact lt_irrefl _ this
    · refine not_lt.1 fun h' => ?_
      have := D.rank_lt_iff.2 h'
      rw [h] at this
      exact lt_irrefl _ this
  consistent a b c x y z hab hbc hax hbx hay hcy hbz hcz := by
    simp only [D.rank_lt_iff]
    rw [D.mem_lines] at hax hbx hay hcy hbz hcz
    have hAB := D.lt_iff_τ_lt.1 hab
    have hBC := D.lt_iff_τ_lt.1 hbc
    have hAC := hAB.trans hBC
    have nAB : D.σ.symm a ≠ D.σ.symm b := fun h => hAB.ne (by rw [h])
    have nBC : D.σ.symm b ≠ D.σ.symm c := fun h => hBC.ne (by rw [h])
    have nAC : D.σ.symm a ≠ D.σ.symm c := fun h => hAC.ne (by rw [h])
    have hvL : ∀ w, A.vertex w ∉ L := fun w h' => hL _ h' (A.vertex_mem w)
    by_cases hxy : x = y
    · subst hxy
      have hzx := A.vertex_injective (A.eq_of_mem_curve nBC hbz hcz hbx hcy)
      subst hzx
      exact ⟨iff_of_false (lt_irrefl _) (lt_irrefl _), iff_of_false (lt_irrefl _) (lt_irrefl _)⟩
    have hXY : A.vertex x ≠ A.vertex y := fun h => hxy (A.vertex_injective h)
    have hXZ : A.vertex x ≠ A.vertex z := fun h =>
      hXY (A.eq_of_mem_curve nAC hax (by rw [h]; exact hcz) hay hcy)
    have hYZ : A.vertex y ≠ A.vertex z := fun h =>
      hXY (A.eq_of_mem_curve nAB hax hbx hay (by rw [h]; exact hbz))
    have hZA : A.vertex z ∉ A.curve (D.σ.symm a) := fun h =>
      hXZ (A.eq_of_mem_curve nAB hax hbx h hbz)
    have hXC : A.vertex x ∉ A.curve (D.σ.symm c) := fun h =>
      hXY (A.eq_of_mem_curve nAC hax h hay hcy)
    refine ⟨?_, ?_⟩
    · rw [D.pos_lt_iff _ _ nAC _ hay hcy _ hax hXC (hvL x),
        D.pos_lt_iff _ _ nBC _ hbz hcz _ hbx hXC (hvL x), D.start_iff_of_gt _ _ _ hAC hBC]
    · refine lt_iff_lt_of_ne (fun h => hXZ (D.pos_inj _ _ _ hbx hbz (hvL x) (hvL z) h))
        (fun h => hYZ (D.pos_inj _ _ _ hcy hcz (hvL y) (hvL z) h)) ?_
      rw [D.pos_lt_iff _ _ nAB.symm _ hbx hax _ hbz hZA (hvL z),
        D.pos_lt_iff _ _ nAC.symm _ hcy hay _ hcz hZA (hvL z), D.start_iff_of_lt _ _ _ hAB hAC]

theorem localSequences_m (hL : ∀ p ∈ L, p ∉ A.vertices) :
    (D.localSequences hL).m = A.numVerts := rfl

theorem mem_localSequences_lines (hL : ∀ p ∈ L, p ∉ A.vertices) {u : Fin A.numVerts}
    {i : Fin n} :
    D.σ i ∈ (D.localSequences hL).lines u ↔ A.vertex u ∈ A.curve i := by
  show D.σ i ∈ D.lines u ↔ _
  rw [D.mem_lines, Equiv.symm_apply_apply]

end ArcData

/-- **Step 5.** A line at infinity for an arrangement gives the finite data of the sweep:
`LocalSequences`, a numbering of the pseudolines, and injective points, one for each vertex,
lying on the pseudolines through it. -/
theorem LineAtInfinity.exists_localSequences {n : ℕ} {A : PseudolineArrangement n}
    (I : LineAtInfinity A) :
    ∃ (L : LocalSequences n) (σ : Equiv.Perm (Fin n)) (pt : Fin L.m → RP2),
      Function.Injective pt ∧ ∀ u i, σ i ∈ L.lines u → pt u ∈ A.curve i := by
  obtain ⟨D⟩ := I.nonempty_arcData
  exact ⟨D.localSequences I.notMem_vertices, D.σ, A.vertex, A.vertex_injective,
    fun u i h => (D.mem_localSequences_lines I.notMem_vertices).1 h⟩

/-- **`WiringIncidence` from lines at infinity.** If every arrangement of at least one
pseudoline has a line at infinity, then `WiringIncidence` holds. -/
theorem wiringIncidence_of_lineAtInfinity
    (h : ∀ (n : ℕ) (A : PseudolineArrangement n), 0 < n → Nonempty (LineAtInfinity A)) :
    WiringIncidence := by
  intro n A hA
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (show A.IsPencil from ⟨proj (Classical.arbitrary S2), fun i => i.elim0⟩) hA
    · exact hn
  obtain ⟨I⟩ := h n A hn
  obtain ⟨L, σ, pt, hinj, hon⟩ := I.exists_localSequences
  exact wiringIncidence_of_localSequences hn A L σ pt hinj hon

end PseudolineNOver3LowerBou
