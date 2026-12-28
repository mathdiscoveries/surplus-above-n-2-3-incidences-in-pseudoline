/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Order
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Fin

/-! # Consistent orders of the vertices along `n > 0` lines come from a wiring diagram

This file is the combinatorial half of `WiringIncidence` and uses no topology. Its input,
`LocalSequences`, is finite data: vertices, the lines through each vertex, and for each line
the order in which it meets its vertices. Every two lines share exactly one vertex, and the
orders satisfy the three-line consistency condition. For a positive number of lines,
`LocalSequences.exists_wiringDiagram` builds a `WiringDiagram` whose crossings are the
vertices, one crossing per vertex, with the same lines through each. The proof is a greedy
sweep: repeatedly take a vertex that comes
first on every one of its lines among the vertices not yet swept, check that its lines run
at consecutive heights, and reverse that block.

`wiringIncidence_of_localSequences` then gives the statement inside `WiringIncidence` for a
nonempty arrangement, as soon as the arrangement's vertices and curves are described by such
data. -/

public section

namespace PseudolineNOver3LowerBou

open Finset

/-- Finite data of an arrangement of `n` lines seen from one side, in the form a sweep reads.

* The lines are `Fin n`, numbered in the order in which they leave the left side: line `0`
  is the lowest there.
* The vertices are `Fin m`, and `lines v` is the set of lines through vertex `v`, with at
  least two lines each.
* Every two lines pass through exactly one common vertex.
* `rank i v` is the position of vertex `v` along line `i`, counted from the left; only its
  order matters, and it is injective on the vertices of line `i`.
* Consistency: for lines `a < b < c` let `x`, `y`, `z` be the vertices of `a, b`, of `a, c`
  and of `b, c`. Then `x` comes before `y` on `a` exactly when `x` comes before `z` on `b`,
  exactly when `y` comes before `z` on `c`. When the three lines share a vertex,
  `x = y = z` and all three comparisons are false.

Why steps 1-5 of the plan can produce it for an arrangement that is not a pencil: the
vertices are finite (`vertices_finite`), so they can be numbered by `Fin m`; a vertex lies on
at least two curves by definition; two curves meet in exactly one point (`crossing`). A
curve that meets every pseudoline once and avoids every vertex (the line at infinity)
cuts each pseudoline into an arc, and the order of the vertices along that arc, read from
the end where the pseudolines are numbered, gives `rank`. Numbering the pseudolines by
the order in which they leave that end gives the labels. The three-line consistency
condition follows in `Sequences.lean` from separation by the lifted curves, using
`IsHemiArc.lt_iff` and `IsSymLoop.side_iff`. Nothing else is asked: no global order of the
vertices, and no planarity of the data itself. -/
structure LocalSequences (n : ℕ) where
  /-- The number of vertices. -/
  m : ℕ
  /-- The lines through each vertex. -/
  lines : Fin m → Finset (Fin n)
  /-- At least two lines pass through each vertex. -/
  two_le_card : ∀ v, 2 ≤ (lines v).card
  /-- Every two lines pass through a common vertex. -/
  meet : ∀ i j, i ≠ j → ∃ v, i ∈ lines v ∧ j ∈ lines v
  /-- Two lines have only one common vertex. -/
  meet_unique : ∀ i j, i ≠ j → ∀ u v, i ∈ lines u → j ∈ lines u → i ∈ lines v → j ∈ lines v →
    u = v
  /-- The position of a vertex along a line. -/
  rank : Fin n → Fin m → ℕ
  /-- Different vertices of a line have different positions on it. -/
  rank_inj : ∀ i u v, i ∈ lines u → i ∈ lines v → rank i u = rank i v → u = v
  /-- The three-line consistency condition. -/
  consistent : ∀ a b c x y z, a < b → b < c → a ∈ lines x → b ∈ lines x → a ∈ lines y →
    c ∈ lines y → b ∈ lines z → c ∈ lines z →
    (rank a x < rank a y ↔ rank b x < rank b z) ∧ (rank b x < rank b z ↔ rank c y < rank c z)

namespace LocalSequences

open scoped Classical

variable {n : ℕ} (L : LocalSequences n)

/-! ## Sweep states

A state is a threshold `c i` for each line: line `i` has been swept past its vertices of rank
below `c i`. -/

/-- Every vertex has been swept along all of its lines or along none of them. -/
def Valid (c : Fin n → ℕ) : Prop :=
  ∀ u i j, i ∈ L.lines u → j ∈ L.lines u → (L.rank i u < c i ↔ L.rank j u < c j)

/-- In state `c`, line `i` runs below line `j`: their common vertex is not swept yet and
`i < j`, or it is swept and `j < i`. -/
def Below (c : Fin n → ℕ) (i j : Fin n) : Prop :=
  ∃ u, i ∈ L.lines u ∧ j ∈ L.lines u ∧
    ((i < j ∧ c i ≤ L.rank i u) ∨ (j < i ∧ L.rank i u < c i))

/-- `w` is the first vertex of line `i` that is not swept yet. -/
def IsNext (c : Fin n → ℕ) (i : Fin n) (w : Fin L.m) : Prop :=
  i ∈ L.lines w ∧ c i ≤ L.rank i w ∧
    ∀ u, i ∈ L.lines u → c i ≤ L.rank i u → L.rank i w ≤ L.rank i u

/-- Line `i` still has a vertex that is not swept. -/
def IsOpen (c : Fin n → ℕ) (i : Fin n) : Prop := ∃ u, i ∈ L.lines u ∧ c i ≤ L.rank i u

/-- The first vertex of line `p` that is not swept also lies on a line above `p`. -/
def IsUp (c : Fin n → ℕ) (p : Fin n) : Prop :=
  ∃ w r, L.IsNext c p w ∧ r ∈ L.lines w ∧ L.Below c p r

variable {L} {c : Fin n → ℕ}

private theorem below_iff {i j : Fin n} {x : Fin L.m} (hi : i ∈ L.lines x)
    (hj : j ∈ L.lines x) :
    L.Below c i j ↔ ((i < j ∧ c i ≤ L.rank i x) ∨ (j < i ∧ L.rank i x < c i)) := by
  refine ⟨fun ⟨u, hui, huj, h⟩ => ?_, fun h => ⟨x, hi, hj, h⟩⟩
  have hij : i ≠ j := by
    rintro rfl
    rcases h with h | h <;> exact lt_irrefl _ h.1
  obtain rfl := L.meet_unique i j hij u x hui huj hi hj
  exact h

private theorem below_ne {i j : Fin n} (h : L.Below c i j) : i ≠ j := by
  rintro rfl
  obtain ⟨_, _, _, h | h⟩ := h <;> exact lt_irrefl _ h.1

private theorem below_total (hc : L.Valid c) {i j : Fin n} (hij : i ≠ j) :
    L.Below c i j ∨ L.Below c j i := by
  obtain ⟨x, hi, hj⟩ := L.meet i j hij
  rw [below_iff hi hj, below_iff hj hi]
  have := hc x i j hi hj
  rcases lt_or_gt_of_ne hij with h | h <;> omega

private theorem below_asymm (hc : L.Valid c) {i j : Fin n} (h : L.Below c i j) :
    ¬ L.Below c j i := by
  obtain ⟨x, hi, hj, h⟩ := h
  rw [below_iff hj hi]
  have := hc x i j hi hj
  omega

private theorem below_trans (hc : L.Valid c) {i j k : Fin n} (h1 : L.Below c i j)
    (h2 : L.Below c j k) : L.Below c i k := by
  have hij := below_ne h1
  have hjk := below_ne h2
  have hik : i ≠ k := by
    rintro rfl
    exact below_asymm hc h1 h2
  obtain ⟨x, hxi, hxj, h1⟩ := h1
  obtain ⟨z, hzj, hzk, h2⟩ := h2
  obtain ⟨y, hyi, hyk⟩ := L.meet i k hik
  rw [below_iff hyi hyk]
  have v1 := hc x i j hxi hxj
  have v2 := hc y i k hyi hyk
  have v3 := hc z j k hzj hzk
  by_cases hxz : x = z
  · subst hxz
    obtain rfl := L.meet_unique i k hik y x hyi hyk hxi hzk
    omega
  have hxy : x ≠ y := by
    rintro rfl
    exact hxz (L.meet_unique j k hjk _ _ hxj hyk hzj hzk)
  have hyz : y ≠ z := by
    rintro rfl
    exact hxz (L.meet_unique i j hij _ _ hxi hxj hyi hzj)
  have r1 : L.rank i x ≠ L.rank i y := fun h => hxy (L.rank_inj i x y hxi hyi h)
  have r2 : L.rank j x ≠ L.rank j z := fun h => hxz (L.rank_inj j x z hxj hzj h)
  have r3 : L.rank k y ≠ L.rank k z := fun h => hyz (L.rank_inj k y z hyk hzk h)
  rcases lt_or_gt_of_ne hij with a1 | a1 <;> rcases lt_or_gt_of_ne hjk with a2 | a2 <;>
    rcases lt_or_gt_of_ne hik with a3 | a3 <;>
    first
    | (have := LocalSequences.consistent _ i j k x y z (by omega) (by omega)
        hxi hxj hyi hyk hzj hzk; omega)
    | (have := LocalSequences.consistent _ i k j y x z (by omega) (by omega)
        hyi hyk hxi hxj hzk hzj; omega)
    | (have := LocalSequences.consistent _ j i k x z y (by omega) (by omega)
        hxj hxi hzj hzk hyi hyk; omega)
    | (have := LocalSequences.consistent _ j k i z x y (by omega) (by omega)
        hzj hzk hxj hxi hyk hyi; omega)
    | (have := LocalSequences.consistent _ k i j y z x (by omega) (by omega)
        hyk hyi hzk hzj hxi hxj; omega)
    | (have := LocalSequences.consistent _ k j i z y x (by omega) (by omega)
        hzk hzj hyk hyi hxj hxi; omega)
    | omega

/-! ## Heights -/

/-- The height of line `i` in state `c`: the number of lines below it. -/
noncomputable def ht (c : Fin n → ℕ) (i : Fin n) : Fin n :=
  ⟨(univ.filter fun j => L.Below c j i).card, by
    have : (univ.filter fun j => L.Below c j i) ⊂ univ :=
      filter_ssubset.2 ⟨i, mem_univ _, fun h : L.Below c i i => below_ne h rfl⟩
    have := card_lt_card this
    rwa [card_univ, Fintype.card_fin] at this⟩

private theorem ht_val (i : Fin n) :
    (L.ht c i : ℕ) = (univ.filter fun j => L.Below c j i).card := rfl

private theorem below_iff_ht (hc : L.Valid c) {i j : Fin n} :
    L.Below c i j ↔ L.ht c i < L.ht c j := by
  have key : ∀ {i j}, L.Below c i j → L.ht c i < L.ht c j := by
    intro i j h
    rw [Fin.lt_def, ht_val, ht_val]
    refine card_lt_card ((ssubset_iff_of_subset fun k hk => ?_).2 ⟨i, ?_, ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact below_trans hc hk h
    · simpa using h
    · simpa using fun h' => below_ne h' rfl
  refine ⟨key, fun h => ?_⟩
  by_contra hn
  have hij : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ h
  rcases below_total hc hij with h' | h'
  · exact hn h'
  · exact lt_asymm h (key h')

private theorem ht_injective (hc : L.Valid c) : Function.Injective (L.ht c) := by
  intro i j h
  by_contra hij
  rcases below_total hc hij with h' | h'
  · exact (below_iff_ht hc).1 h' |>.ne h
  · exact (below_iff_ht hc).1 h' |>.ne h.symm

private theorem ht_surj (hc : L.Valid c) (k : Fin n) : ∃ p, L.ht c p = k :=
  Finite.injective_iff_surjective.1 (ht_injective hc) k

/-- The heights as a permutation (the identity for a state that is not valid). -/
noncomputable def perm (c : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  if hc : L.Valid c then
    Equiv.ofBijective (L.ht c) (Finite.injective_iff_bijective.1 (ht_injective hc))
  else 1

private theorem perm_apply (hc : L.Valid c) (i : Fin n) : L.perm c i = L.ht c i := by
  simp [perm, hc]

/-- Counting lines by their heights. -/
private theorem card_filter_ht (hc : L.Valid c) (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter fun j => P (L.ht c j)).card = (univ.filter P).card := by
  refine card_bij (fun j _ => L.ht c j) (by simp) (fun a _ b _ h => ht_injective hc h) ?_
  intro k hk
  obtain ⟨j, rfl⟩ := ht_surj hc k
  exact ⟨j, by simpa using hk, rfl⟩

/-! ## The first unswept vertex of a line -/

private theorem exists_next {i : Fin n} (h : L.IsOpen c i) : ∃ w, L.IsNext c i w := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨w, hw, hmin⟩ := (univ.filter fun u => i ∈ L.lines u ∧ c i ≤ L.rank i u).exists_min_image
    (L.rank i) ⟨u, by simpa using hu⟩
  simp only [mem_filter, mem_univ, true_and] at hw
  exact ⟨w, hw.1, hw.2, fun v hv1 hv2 => hmin v (by simp [hv1, hv2])⟩

private theorem IsNext.unique {i : Fin n} {w w' : Fin L.m} (h : L.IsNext c i w)
    (h' : L.IsNext c i w') : w = w' :=
  L.rank_inj i w w' h.1 h'.1 (le_antisymm (h.2.2 w' h'.1 h'.2.1) (h'.2.2 w h.1 h.2.1))

/-- A line strictly between two lines with a common unswept vertex is open. -/
private theorem open_of_between (hc : L.Valid c) {a p b : Fin n} {w : Fin L.m}
    (hap : L.Below c a p) (hpb : L.Below c p b) (ha : a ∈ L.lines w) (hb : b ∈ L.lines w)
    (hw : c a ≤ L.rank a w) : L.IsOpen c p := by
  have hab := below_trans hc hap hpb
  rw [below_iff ha hb] at hab
  obtain ⟨x, hxa, hxp, h1⟩ := hap
  obtain ⟨z, hzp, hzb, h2⟩ := hpb
  have v1 := hc x a p hxa hxp
  by_cases hx : c p ≤ L.rank p x
  · exact ⟨x, hxp, hx⟩
  by_cases hz : c p ≤ L.rank p z
  · exact ⟨z, hzp, hz⟩
  exfalso
  omega

/-- If the first unswept vertex `w` of `p` lies on a line `r` above `p`, and a line `m` between
them misses `w`, then `m` and `r` meet at an unswept vertex before `w` on `r`. -/
private theorem up_step (hc : L.Valid c) {p m r : Fin n} {w : Fin L.m}
    (hpm : L.Below c p m) (hmr : L.Below c m r) (hw : L.IsNext c p w) (hr : r ∈ L.lines w)
    (hm : m ∉ L.lines w) :
    ∃ z, m ∈ L.lines z ∧ r ∈ L.lines z ∧ c r ≤ L.rank r z ∧ L.rank r z < L.rank r w := by
  have hpr := below_trans hc hpm hmr
  have hpr' := below_ne hpr
  have hpm' := below_ne hpm
  have hmr' := below_ne hmr
  obtain ⟨x, hxp, hxm, h1⟩ := hpm
  obtain ⟨z, hzm, hzr, h2⟩ := hmr
  obtain ⟨hwp, hw1, hw2⟩ := hw
  rw [below_iff hwp hr] at hpr
  have hxw : x ≠ w := by
    rintro rfl
    exact hm hxm
  have hzw : z ≠ w := by
    rintro rfl
    exact hm hzm
  have hxz : x ≠ z := by
    rintro rfl
    exact hxw (L.meet_unique p r hpr' _ _ hxp hzr hwp hr)
  have r1 : L.rank p x ≠ L.rank p w := fun h => hxw (L.rank_inj p x w hxp hwp h)
  have r2 : L.rank m x ≠ L.rank m z := fun h => hxz (L.rank_inj m x z hxm hzm h)
  have r3 : L.rank r w ≠ L.rank r z := fun h => hzw (L.rank_inj r w z hr hzr h).symm
  have v1 := hc x p m hxp hxm
  have v2 := hc w p r hwp hr
  have v3 := hc z m r hzm hzr
  have n1 := hw2 x hxp
  refine ⟨z, hzm, hzr, ?_⟩
  rcases lt_or_gt_of_ne hpm' with a1 | a1 <;> rcases lt_or_gt_of_ne hmr' with a2 | a2 <;>
    rcases lt_or_gt_of_ne hpr' with a3 | a3 <;>
    first
    | (have := LocalSequences.consistent _ p m r x w z (by omega) (by omega)
        hxp hxm hwp hr hzm hzr; omega)
    | (have := LocalSequences.consistent _ p r m w x z (by omega) (by omega)
        hwp hr hxp hxm hzr hzm; omega)
    | (have := LocalSequences.consistent _ m p r x z w (by omega) (by omega)
        hxm hxp hzm hzr hwp hr; omega)
    | (have := LocalSequences.consistent _ m r p z x w (by omega) (by omega)
        hzm hzr hxm hxp hr hwp; omega)
    | (have := LocalSequences.consistent _ r p m w z x (by omega) (by omega)
        hr hwp hzr hzm hxp hxm; omega)
    | (have := LocalSequences.consistent _ r m p z w x (by omega) (by omega)
        hzr hzm hr hwp hxm hxp; omega)
    | omega

/-- The mirror image of `up_step`. -/
private theorem down_step (hc : L.Valid c) {s m q : Fin n} {w : Fin L.m}
    (hsm : L.Below c s m) (hmq : L.Below c m q) (hw : L.IsNext c q w) (hs : s ∈ L.lines w)
    (hm : m ∉ L.lines w) :
    ∃ x, s ∈ L.lines x ∧ m ∈ L.lines x ∧ c s ≤ L.rank s x ∧ L.rank s x < L.rank s w := by
  have hsq := below_trans hc hsm hmq
  have hsq' := below_ne hsq
  have hsm' := below_ne hsm
  have hmq' := below_ne hmq
  obtain ⟨x, hxs, hxm, h1⟩ := hsm
  obtain ⟨z, hzm, hzq, h2⟩ := hmq
  obtain ⟨hwq, hw1, hw2⟩ := hw
  rw [below_iff hs hwq] at hsq
  have hxw : x ≠ w := by
    rintro rfl
    exact hm hxm
  have hzw : z ≠ w := by
    rintro rfl
    exact hm hzm
  have hxz : x ≠ z := by
    rintro rfl
    exact hxw (L.meet_unique s q hsq' _ _ hxs hzq hs hwq)
  have r1 : L.rank q z ≠ L.rank q w := fun h => hzw (L.rank_inj q z w hzq hwq h)
  have r2 : L.rank m x ≠ L.rank m z := fun h => hxz (L.rank_inj m x z hxm hzm h)
  have r3 : L.rank s w ≠ L.rank s x := fun h => hxw (L.rank_inj s w x hs hxs h).symm
  have v1 := hc x s m hxs hxm
  have v2 := hc w s q hs hwq
  have v3 := hc z m q hzm hzq
  have n1 := hw2 z hzq
  refine ⟨x, hxs, hxm, ?_⟩
  rcases lt_or_gt_of_ne hsm' with a1 | a1 <;> rcases lt_or_gt_of_ne hmq' with a2 | a2 <;>
    rcases lt_or_gt_of_ne hsq' with a3 | a3 <;>
    first
    | (have := LocalSequences.consistent _ s m q x w z (by omega) (by omega)
        hxs hxm hs hwq hzm hzq; omega)
    | (have := LocalSequences.consistent _ s q m w x z (by omega) (by omega)
        hs hwq hxs hxm hzq hzm; omega)
    | (have := LocalSequences.consistent _ m s q x z w (by omega) (by omega)
        hxm hxs hzm hzq hs hwq; omega)
    | (have := LocalSequences.consistent _ m q s z x w (by omega) (by omega)
        hzm hzq hxm hxs hwq hs; omega)
    | (have := LocalSequences.consistent _ q s m w z x (by omega) (by omega)
        hwq hs hzq hzm hxs hxm; omega)
    | (have := LocalSequences.consistent _ q m s z w x (by omega) (by omega)
        hzq hzm hwq hs hxm hxs; omega)
    | omega

/-- Two adjacent lines, the lower pointing up and the upper pointing down, have the same
first unswept vertex. -/
private theorem next_eq_of_adjacent (hc : L.Valid c) {p q r s : Fin n} {wp wq : Fin L.m}
    (hpq : L.Below c p q) (hadj : ∀ k, ¬ (L.Below c p k ∧ L.Below c k q))
    (hwp : L.IsNext c p wp) (hr : r ∈ L.lines wp) (hpr : L.Below c p r)
    (hwq : L.IsNext c q wq) (hs : s ∈ L.lines wq) (hsq : L.Below c s q) : wp = wq := by
  by_contra hne
  have hpq' := below_ne hpq
  have hsp_or : s = p ∨ L.Below c s p := by
    by_cases h : s = p
    · exact Or.inl h
    rcases below_total hc h with h' | h'
    · exact Or.inr h'
    · exact absurd ⟨h', hsq⟩ (hadj s)
  have hqr_or : r = q ∨ L.Below c q r := by
    by_cases h : r = q
    · exact Or.inl h
    rcases below_total hc (Ne.symm h) with h' | h'
    · exact Or.inr h'
    · exact absurd ⟨hpr, h'⟩ (hadj r)
  have unsw : ∀ {i j : Fin n} {u : Fin L.m}, i ∈ L.lines u → j ∈ L.lines u →
      c i ≤ L.rank i u → c j ≤ L.rank j u := fun hi hj h => by
    have := hc _ _ _ hi hj
    omega
  obtain ⟨hwp1, hwp2, hwp3⟩ := hwp
  obtain ⟨hwq1, hwq2, hwq3⟩ := hwq
  by_cases hqp : q ∈ L.lines wp
  · -- `wp` is the vertex of `p` and `q`.
    have hpwq : p ∉ L.lines wq := fun h => hne (L.meet_unique p q hpq' _ _ hwp1 hqp h hwq1)
    have hsp : L.Below c s p := hsp_or.resolve_left (by rintro rfl; exact hpwq hs)
    obtain ⟨x, hxs, hxp, hx1, hx2⟩ := down_step hc hsp hpq ⟨hwq1, hwq2, hwq3⟩ hs hpwq
    have hswp : s ∉ L.lines wp := fun h =>
      hne (L.meet_unique s q (below_ne hsq) _ _ h hqp hs hwq1)
    have hxwp : x ≠ wp := by
      rintro rfl
      exact hswp hxs
    have r1 : L.rank p x ≠ L.rank p wp := fun h => hxwp (L.rank_inj p x wp hxp hwp1 h)
    rw [below_iff hxs hxp] at hsp
    rw [below_iff hwp1 hqp] at hpq
    have hl1 : s < p := by omega
    have hl2 : p < q := by omega
    have := L.consistent s p q x wq wp hl1 hl2 hxs hxp hs hwq1 hwp1 hqp
    have := hwp3 x hxp (unsw hxs hxp hx1)
    omega
  by_cases hpwq : p ∈ L.lines wq
  · -- `wq` is the vertex of `p` and `q`.
    have hqr : L.Below c q r := hqr_or.resolve_left (by rintro rfl; exact hqp hr)
    obtain ⟨z, hzq, hzr, hz1, hz2⟩ := up_step hc hpq hqr ⟨hwp1, hwp2, hwp3⟩ hr hqp
    have hrwq : r ∉ L.lines wq := fun h =>
      hne (L.meet_unique p r (below_ne hpr) _ _ hwp1 hr hpwq h)
    have hzwq : z ≠ wq := by
      rintro rfl
      exact hrwq hzr
    have r1 : L.rank q z ≠ L.rank q wq := fun h => hzwq (L.rank_inj q z wq hzq hwq1 h)
    rw [below_iff hpwq hwq1] at hpq
    rw [below_iff hzq hzr] at hqr
    have hl1 : p < q := by
      have := unsw hwq1 hpwq hwq2
      omega
    have hl2 : q < r := by
      have := unsw hzr hzq hz1
      omega
    have := L.consistent p q r wq wp z hl1 hl2 hpwq hwq1 hwp1 hr hzq hzr
    have := hwq3 z hzq (unsw hzr hzq hz1)
    omega
  -- Neither vertex holds both lines.
  have hsp : L.Below c s p := hsp_or.resolve_left (by rintro rfl; exact hpwq hs)
  have hqr : L.Below c q r := hqr_or.resolve_left (by rintro rfl; exact hqp hr)
  obtain ⟨z, hzq, hzr, hz1, hz2⟩ := up_step hc hpq hqr ⟨hwp1, hwp2, hwp3⟩ hr hqp
  obtain ⟨x, hxs, hxp, hx1, hx2⟩ := down_step hc hsp hpq ⟨hwq1, hwq2, hwq3⟩ hs hpwq
  have hsr := below_trans hc (below_trans hc hsp hpq) hqr
  have hsq' := below_ne hsq
  have hzwq : r ∉ L.lines wq → z ≠ wq := by
    rintro h rfl
    exact h hzr
  have hl1 : s < q := by
    rw [below_iff hs hwq1] at hsq
    have := unsw hwq1 hs hwq2
    omega
  have hl2 : q < r := by
    rw [below_iff hzq hzr] at hqr
    have := unsw hzr hzq hz1
    omega
  have hl3 : s < p := by
    rw [below_iff hxs hxp] at hsp
    omega
  have hl4 : p < r := by
    rw [below_iff hwp1 hr] at hpr
    omega
  by_cases hswp : s ∈ L.lines wp
  · have hxe : x = wp := L.meet_unique s p (below_ne hsp) _ _ hxs hxp hswp hwp1
    subst hxe
    have hrwq : r ∉ L.lines wq := fun h =>
      hne (L.meet_unique s r (below_ne hsr) _ _ hswp hr hs h)
    have r1 : L.rank q z ≠ L.rank q wq := fun h => hzwq hrwq (L.rank_inj q z wq hzq hwq1 h)
    have := L.consistent s q r wq x z hl1 hl2 hs hwq1 hswp hr hzq hzr
    have := hwq3 z hzq (unsw hzr hzq hz1)
    omega
  by_cases hrwq : r ∈ L.lines wq
  · have hze : z = wq := L.meet_unique q r (below_ne hqr) _ _ hzq hzr hwq1 hrwq
    subst hze
    have hxwp : x ≠ wp := by
      rintro rfl
      exact hswp hxs
    have r1 : L.rank p x ≠ L.rank p wp := fun h => hxwp (L.rank_inj p x wp hxp hwp1 h)
    have := L.consistent s p r x z wp hl3 hl4 hxs hxp hs hrwq hwp1 hr
    have := hwp3 x hxp (unsw hxs hxp hx1)
    omega
  -- The generic case: four different lines and their six vertices.
  obtain ⟨t, hts, htr⟩ := L.meet s r (below_ne hsr)
  have hxwp : x ≠ wp := by
    rintro rfl
    exact hswp hxs
  have htx : t ≠ x := by
    rintro rfl
    exact hswp (L.meet_unique p r (below_ne hpr) _ _ hxp htr hwp1 hr ▸ hts)
  have htwq : t ≠ wq := by
    rintro rfl
    exact hrwq htr
  have r1 : L.rank p x ≠ L.rank p wp := fun h => hxwp (L.rank_inj p x wp hxp hwp1 h)
  have r2 : L.rank q z ≠ L.rank q wq := fun h => hzwq hrwq (L.rank_inj q z wq hzq hwq1 h)
  have r3 : L.rank s t ≠ L.rank s x := fun h => htx (L.rank_inj s t x hts hxs h)
  have r4 : L.rank s t ≠ L.rank s wq := fun h => htwq (L.rank_inj s t wq hts hs h)
  have c1 := L.consistent s p r x t wp hl3 hl4 hxs hxp hts htr hwp1 hr
  have c2 := L.consistent s q r wq t z hl1 hl2 hs hwq1 hts htr hzq hzr
  have := hwp3 x hxp (unsw hxs hxp hx1)
  have := hwq3 z hzq (unsw hzr hzq hz1)
  omega

/-! ## A vertex that can be swept next -/

/-- `w` can be swept next: it is the first unswept vertex of each of its lines, and its lines
are exactly the lines at the heights from the lowest to the highest of them. -/
def Ready (c : Fin n → ℕ) (w : Fin L.m) : Prop :=
  (∀ i ∈ L.lines w, L.IsNext c i w) ∧
    ∀ j a b, a ∈ L.lines w → b ∈ L.lines w → L.ht c a ≤ L.ht c j → L.ht c j ≤ L.ht c b →
      j ∈ L.lines w

/-- In every valid state with an unswept vertex some vertex can be swept next. Take the lowest
open line `q` whose first unswept vertex `w` lies on no line above it. Going down from `q`,
each next line points up, and adjacent lines pointing at each other share their first
unswept vertex, so every line from the lowest line of `w` up to `q` has `w` as its first
unswept vertex. -/
theorem exists_ready (hc : L.Valid c) (h : ∃ u, ∀ i ∈ L.lines u, c i ≤ L.rank i u) :
    ∃ w, L.Ready c w := by
  obtain ⟨u, hu⟩ := h
  have hne : ∀ v, (L.lines v).Nonempty := fun v =>
    card_pos.1 (by have := L.two_le_card v; omega)
  obtain ⟨i0, hi0⟩ := hne u
  obtain ⟨q0, hq0, hq0max⟩ := (univ.filter fun i => L.IsOpen c i).exists_max_image (L.ht c)
    ⟨i0, by simpa using ⟨u, hi0, hu i0 hi0⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hq0 hq0max
  have hq0up : ¬ L.IsUp c q0 := by
    rintro ⟨w, r, hw, hr, hqr⟩
    have hro : L.IsOpen c r := ⟨w, hr, by have := hc w q0 r hw.1 hr; have := hw.2.1; omega⟩
    exact absurd ((below_iff_ht hc).1 hqr) (not_lt.2 (hq0max r hro))
  obtain ⟨q, hq, hqmin⟩ := (univ.filter fun i => L.IsOpen c i ∧ ¬ L.IsUp c i).exists_min_image
    (L.ht c) ⟨q0, by simp [hq0, hq0up]⟩
  simp only [mem_filter, mem_univ, true_and] at hq hqmin
  obtain ⟨w, hw⟩ := exists_next hq.1
  have hunsw : ∀ i ∈ L.lines w, c i ≤ L.rank i w := fun i hi => by
    have := hc w q i hw.1 hi
    have := hw.2.1
    omega
  have hle : ∀ r ∈ L.lines w, L.ht c r ≤ L.ht c q := by
    intro r hr
    by_cases hrq : r = q
    · rw [hrq]
    rcases below_total hc hrq with h | h
    · exact ((below_iff_ht hc).1 h).le
    · exact absurd ⟨w, r, hw, hr, h⟩ hq.2
  obtain ⟨a, ha, hamin⟩ := (L.lines w).exists_min_image (L.ht c) (hne w)
  have key : ∀ d : ℕ, (L.ht c a : ℕ) + d ≤ L.ht c q → ∀ p, (L.ht c p : ℕ) + d = L.ht c q →
      L.IsNext c p w := by
    intro d
    induction d with
    | zero =>
      intro _ p hp
      obtain rfl : p = q := ht_injective hc (Fin.ext (by omega))
      exact hw
    | succ d ih =>
      intro hd p hp
      have hqlt := (L.ht c q).isLt
      obtain ⟨p', hp'⟩ := ht_surj hc ⟨(L.ht c p : ℕ) + 1, by omega⟩
      have hp'v : (L.ht c p' : ℕ) = L.ht c p + 1 := by rw [hp']
      have hp'w : L.IsNext c p' w := ih (by omega) p' (by omega)
      have hpp' : L.Below c p p' := (below_iff_ht hc).2 (by rw [Fin.lt_def]; omega)
      have hadj : ∀ k, ¬ (L.Below c p k ∧ L.Below c k p') := by
        rintro k ⟨h1, h2⟩
        have h1 := (below_iff_ht hc).1 h1
        have h2 := (below_iff_ht hc).1 h2
        rw [Fin.lt_def] at h1 h2
        omega
      have hap' : L.Below c a p' := (below_iff_ht hc).2 (by rw [Fin.lt_def]; omega)
      have hpo : L.IsOpen c p := by
        by_cases hpa : p = a
        · subst hpa
          exact ⟨w, ha, hunsw p ha⟩
        · have hap : L.Below c a p := (below_iff_ht hc).2
            (lt_of_le_of_ne (by rw [Fin.le_def]; omega) fun h => hpa (ht_injective hc h).symm)
          exact open_of_between hc hap hpp' ha hp'w.1 (hunsw a ha)
      have hpup : L.IsUp c p := by
        by_contra hnu
        have := hqmin p ⟨hpo, hnu⟩
        rw [Fin.le_def] at this
        omega
      obtain ⟨wp, r, hwp, hr, hpr⟩ := hpup
      exact next_eq_of_adjacent hc hpp' hadj hwp hr hpr hp'w ha hap' ▸ hwp
  have hnext : ∀ j, L.ht c a ≤ L.ht c j → L.ht c j ≤ L.ht c q → L.IsNext c j w := by
    intro j h1 h2
    rw [Fin.le_def] at h1 h2
    exact key ((L.ht c q : ℕ) - L.ht c j) (by omega) j (by omega)
  exact ⟨w, fun i hi => hnext i (hamin i hi) (hle i hi), fun j a' b' ha' hb' h1 h2 =>
    (hnext j ((hamin a' ha').trans h1) (h2.trans (hle b' hb'))).1⟩

/-! ## Sweeping one vertex -/

/-- Sweep the vertex `w`: each of its lines moves just past it. -/
def sweep (c : Fin n → ℕ) (w : Fin L.m) : Fin n → ℕ :=
  fun i => if i ∈ L.lines w then L.rank i w + 1 else c i

variable {w : Fin L.m}

private theorem sweep_status (hw : ∀ i ∈ L.lines w, L.IsNext c i w) {u : Fin L.m} (hu : u ≠ w)
    {i : Fin n} (hi : i ∈ L.lines u) : L.rank i u < L.sweep c w i ↔ L.rank i u < c i := by
  unfold sweep
  split_ifs with h
  · have r : L.rank i u ≠ L.rank i w := fun e => hu (L.rank_inj i u w hi h e)
    have n1 := (hw i h).2.1
    have n2 := (hw i h).2.2 u hi
    omega
  · rfl

private theorem sweep_mem {i : Fin n} (hi : i ∈ L.lines w) : L.rank i w < L.sweep c w i := by
  simp [sweep, hi]

private theorem valid_sweep (hc : L.Valid c) (hw : ∀ i ∈ L.lines w, L.IsNext c i w) :
    L.Valid (L.sweep c w) := by
  intro u i j hi hj
  by_cases hu : u = w
  · subst hu
    exact iff_of_true (sweep_mem hi) (sweep_mem hj)
  · rw [sweep_status hw hu hi, sweep_status hw hu hj]
    exact hc u i j hi hj

private theorem below_sweep_iff (hw : ∀ i ∈ L.lines w, L.IsNext c i w) {i j : Fin n}
    (hij : ¬ (i ∈ L.lines w ∧ j ∈ L.lines w)) :
    L.Below (L.sweep c w) i j ↔ L.Below c i j := by
  by_cases h : i = j
  · subst h
    exact iff_of_false (fun h => below_ne h rfl) (fun h => below_ne h rfl)
  obtain ⟨x, hi, hj⟩ := L.meet i j h
  have hx : x ≠ w := by
    rintro rfl
    exact hij ⟨hi, hj⟩
  rw [below_iff hi hj, below_iff hi hj]
  have := sweep_status hw hx hi
  omega

private theorem below_sweep_mem {i j : Fin n} (hi : i ∈ L.lines w) (hj : j ∈ L.lines w) :
    L.Below (L.sweep c w) i j ↔ j < i := by
  rw [below_iff hi hj]
  have := sweep_mem (c := c) hi
  omega

private theorem below_mem (hw : ∀ i ∈ L.lines w, L.IsNext c i w) {i j : Fin n}
    (hi : i ∈ L.lines w) (hj : j ∈ L.lines w) : L.Below c i j ↔ i < j := by
  rw [below_iff hi hj]
  have := (hw i hi).2.1
  omega

private theorem lines_nonempty (w : Fin L.m) : (L.lines w).Nonempty :=
  card_pos.1 (by have := L.two_le_card w; omega)

/-- The lowest height of a line of `w`. -/
noncomputable def lo' (c : Fin n → ℕ) (w : Fin L.m) : Fin n :=
  ((L.lines w).image (L.ht c)).min' ((lines_nonempty w).image _)

/-- The highest height of a line of `w`. -/
noncomputable def hi' (c : Fin n → ℕ) (w : Fin L.m) : Fin n :=
  ((L.lines w).image (L.ht c)).max' ((lines_nonempty w).image _)

private theorem lo'_le {i : Fin n} (hi : i ∈ L.lines w) : L.lo' c w ≤ L.ht c i :=
  min'_le _ _ (mem_image_of_mem _ hi)

private theorem le_hi' {i : Fin n} (hi : i ∈ L.lines w) : L.ht c i ≤ L.hi' c w :=
  le_max' _ _ (mem_image_of_mem _ hi)

private theorem mem_iff_of_ready (hr : L.Ready c w) {j : Fin n} :
    j ∈ L.lines w ↔ L.lo' c w ≤ L.ht c j ∧ L.ht c j ≤ L.hi' c w := by
  refine ⟨fun h => ⟨lo'_le h, le_hi' h⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨a, ha, hae⟩ := mem_image.1 (min'_mem ((L.lines w).image (L.ht c))
    ((lines_nonempty w).image _))
  obtain ⟨b, hb, hbe⟩ := mem_image.1 (max'_mem ((L.lines w).image (L.ht c))
    ((lines_nonempty w).image _))
  exact hr.2 j a b ha hb (by rw [hae]; exact h1) (by rw [hbe]; exact h2)

private theorem lo'_lt_hi' (hc : L.Valid c) : L.lo' c w < L.hi' c w := by
  refine min'_lt_max'_of_card _ ?_
  rw [card_image_of_injective _ (ht_injective hc)]
  have := L.two_le_card w
  omega

private theorem ht_sweep_not_mem (hw : ∀ i ∈ L.lines w, L.IsNext c i w) {i : Fin n}
    (hi : i ∉ L.lines w) : L.ht (L.sweep c w) i = L.ht c i := by
  apply Fin.ext
  rw [ht_val, ht_val]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  exact below_sweep_iff hw fun h => hi h.2

private theorem ht_sweep_mem (hc : L.Valid c) (hr : L.Ready c w) {i : Fin n}
    (hi : i ∈ L.lines w) :
    (L.ht (L.sweep c w) i : ℕ) + L.ht c i = L.lo' c w + L.hi' c w := by
  have h1 := lo'_le (c := c) hi
  have h2 := le_hi' (c := c) hi
  have hset : (univ.filter fun j => L.Below (L.sweep c w) j i) =
      univ.filter fun j => L.ht c j < L.lo' c w ∨ (L.ht c i < L.ht c j ∧ L.ht c j ≤ L.hi' c w) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    by_cases hj : j ∈ L.lines w
    · rw [below_sweep_mem hj hi, ← below_mem hr.1 hi hj, below_iff_ht hc]
      have h3 := lo'_le (c := c) hj
      have h4 := le_hi' (c := c) hj
      constructor
      · exact fun h => Or.inr ⟨h, h4⟩
      · rintro (h | h)
        · exact absurd h (not_lt.2 h3)
        · exact h.1
    · rw [below_sweep_iff hr.1 fun h => hj h.1, below_iff_ht hc]
      have h3 : ¬ (L.lo' c w ≤ L.ht c j ∧ L.ht c j ≤ L.hi' c w) := fun h =>
        hj ((mem_iff_of_ready hr).2 h)
      simp only [Fin.lt_def, Fin.le_def] at h1 h2 h3 ⊢
      omega
  have e1 : (univ.filter fun j => L.ht c j < L.lo' c w ∨
      (L.ht c i < L.ht c j ∧ L.ht c j ≤ L.hi' c w)).card =
      (Iio (L.lo' c w) ∪ Ioc (L.ht c i) (L.hi' c w)).card := by
    refine (card_filter_ht hc
      (fun k => k < L.lo' c w ∨ (L.ht c i < k ∧ k ≤ L.hi' c w))).trans ?_
    congr 1
    ext k
    simp
  rw [ht_val, hset, e1, card_union_of_disjoint, Fin.card_Iio, Fin.card_Ioc]
  · omega
  · rw [disjoint_left]
    intro k hk1 hk2
    simp only [mem_Iio, mem_Ioc] at hk1 hk2
    exact absurd (hk1.trans_le h1) (not_lt.2 hk2.1.le)

/-! ## The swept vertices -/

/-- The vertices swept in state `c`. -/
noncomputable def sweptSet (c : Fin n → ℕ) : Finset (Fin L.m) :=
  univ.filter fun u => ∃ i ∈ L.lines u, L.rank i u < c i

private theorem sweptSet_sweep (hr : L.Ready c w) :
    L.sweptSet (L.sweep c w) = insert w (L.sweptSet c) := by
  ext u
  simp only [sweptSet, mem_filter, mem_univ, true_and, mem_insert]
  by_cases hu : u = w
  · subst hu
    obtain ⟨i, hi⟩ := lines_nonempty u
    simp only [true_or, iff_true]
    exact ⟨i, hi, sweep_mem hi⟩
  · simp only [hu, false_or]
    constructor <;> rintro ⟨i, hi, h⟩ <;> refine ⟨i, hi, ?_⟩
    · exact (sweep_status hr.1 hu hi).1 h
    · exact (sweep_status hr.1 hu hi).2 h

private theorem not_mem_sweptSet (hr : L.Ready c w) : w ∉ L.sweptSet c := by
  simp only [sweptSet, mem_filter, mem_univ, true_and, not_exists, not_and, not_lt]
  exact fun i hi => (hr.1 i hi).2.1

/-! ## The sweep -/

/-- A vertex that can be swept next, if there is one. -/
noncomputable def pick (c : Fin n → ℕ) : Option (Fin L.m) :=
  if h : ∃ w, L.Ready c w then some (Classical.choose h) else none

/-- One step of the sweep. -/
noncomputable def advance (c : Fin n → ℕ) : Fin n → ℕ :=
  match L.pick c with
  | some w => L.sweep c w
  | none => c

/-- The state after `s` steps. -/
noncomputable def state : ℕ → Fin n → ℕ
  | 0 => 0
  | s + 1 => L.advance (state s)

private theorem exists_pick (hc : L.Valid c) (hcard : (L.sweptSet c).card < L.m) :
    ∃ w, L.pick c = some w ∧ L.Ready c w := by
  have hu : ∃ u, ∀ i ∈ L.lines u, c i ≤ L.rank i u := by
    by_contra hn
    push Not at hn
    have : L.sweptSet c = univ := eq_univ_of_forall fun u => by
      obtain ⟨i, hi, h⟩ := hn u
      simpa [sweptSet] using ⟨i, hi, h⟩
    rw [this, card_univ, Fintype.card_fin] at hcard
    exact lt_irrefl _ hcard
  have h := exists_ready hc hu
  exact ⟨Classical.choose h, by simp [pick, h], Classical.choose_spec h⟩

private theorem state_inv : ∀ s ≤ L.m, L.Valid (L.state s) ∧ (L.sweptSet (L.state s)).card = s
  | 0, _ => ⟨fun u i j _ _ => by simp [state], by simp [state, sweptSet]⟩
  | s + 1, hs => by
    obtain ⟨hc, hcard⟩ := state_inv s (by omega)
    obtain ⟨w, hp, hr⟩ := exists_pick hc (by omega)
    have he : L.state (s + 1) = L.sweep (L.state s) w := by
      simp only [state, advance, hp]
    rw [he, sweptSet_sweep hr, card_insert_of_notMem (not_mem_sweptSet hr), hcard]
    exact ⟨valid_sweep hc hr.1, rfl⟩

private theorem step_spec {s : ℕ} (hs : s < L.m) :
    L.Valid (L.state s) ∧ ∃ w, L.pick (L.state s) = some w ∧ L.Ready (L.state s) w ∧
      L.state (s + 1) = L.sweep (L.state s) w := by
  obtain ⟨hc, hcard⟩ := state_inv s hs.le
  obtain ⟨w, hp, hr⟩ := exists_pick hc (by omega)
  exact ⟨hc, w, hp, hr, by simp only [state, advance, hp]⟩

private theorem state_zero_below {i j : Fin n} : L.Below (L.state 0) j i ↔ j < i := by
  by_cases h : j = i
  · subst h
    exact iff_of_false (fun h => below_ne h rfl) (lt_irrefl _)
  obtain ⟨x, hj, hi⟩ := L.meet j i h
  rw [below_iff hj hi]
  simp only [state, Pi.zero_apply, zero_le, and_true, not_lt_zero, and_false, or_false]

private theorem state_m_below {i j : Fin n} : L.Below (L.state L.m) j i ↔ i < j := by
  obtain ⟨hc, hcard⟩ := state_inv L.m le_rfl
  have hall : L.sweptSet (L.state L.m) = univ := eq_univ_of_card _ (by simpa using hcard)
  by_cases h : j = i
  · subst h
    exact iff_of_false (fun h => below_ne h rfl) (lt_irrefl _)
  obtain ⟨x, hj, hi⟩ := L.meet j i h
  have hx : x ∈ L.sweptSet (L.state L.m) := hall ▸ mem_univ x
  simp only [sweptSet, mem_filter, mem_univ, true_and] at hx
  obtain ⟨k, hk, hkx⟩ := hx
  have := hc x k j hk hj
  rw [below_iff hj hi]
  omega

private theorem sweptSet_mono {s t : ℕ} (hst : s ≤ t) (ht : t ≤ L.m) :
    L.sweptSet (L.state s) ⊆ L.sweptSet (L.state t) := by
  induction t, hst using Nat.le_induction with
  | base => exact Subset.rfl
  | succ t hst ih =>
    obtain ⟨-, w, -, hr, he⟩ := step_spec (show t < L.m by omega)
    rw [he, sweptSet_sweep hr]
    exact (ih (by omega)).trans (subset_insert _ _)

/-! ## The wiring diagram -/

/-- The lowest height of the vertex swept at step `s`. -/
noncomputable def loW (hn : 0 < n) (s : ℕ) : Fin n :=
  match L.pick (L.state s) with
  | some w => L.lo' (L.state s) w
  | none => ⟨0, hn⟩

/-- The highest height of the vertex swept at step `s`. -/
noncomputable def hiW (hn : 0 < n) (s : ℕ) : Fin n :=
  match L.pick (L.state s) with
  | some w => L.hi' (L.state s) w
  | none => ⟨0, hn⟩

private theorem loW_eq (hn : 0 < n) {s : ℕ} (h : L.pick (L.state s) = some w) :
    L.loW hn s = L.lo' (L.state s) w := by
  simp only [loW, h]

private theorem hiW_eq (hn : 0 < n) {s : ℕ} (h : L.pick (L.state s) = some w) :
    L.hiW hn s = L.hi' (L.state s) w := by
  simp only [hiW, h]

/-- The wiring diagram of the sweep: crossing `s` reverses the lines of the vertex swept at
step `s`. -/
noncomputable def toWiring (hn : 0 < n) : WiringDiagram n where
  len := L.m
  pos s := L.perm (L.state s)
  lo := L.loW hn
  hi := L.hiW hn
  lo_lt_hi s hs := by
    obtain ⟨hc, w, hp, -, -⟩ := step_spec hs
    rw [loW_eq hn hp, hiW_eq hn hp]
    exact lo'_lt_hi' hc
  start i := by
    obtain ⟨hc, -⟩ := state_inv 0 (Nat.zero_le _)
    rw [perm_apply hc]
    apply Fin.ext
    rw [ht_val]
    simp only [state_zero_below]
    rw [← Fin.card_Iio i]
    congr 1
    ext j
    simp
  finish i := by
    obtain ⟨hc, -⟩ := state_inv L.m le_rfl
    rw [perm_apply hc]
    apply Fin.ext
    rw [ht_val, Fin.val_rev]
    simp only [state_m_below]
    have : (univ.filter fun j => i < j) = Ioi i := by
      ext j
      simp
    rw [this, Fin.card_Ioi]
    omega
  move s hs i h1 h2 := by
    obtain ⟨hc, w, hp, hr, he⟩ := step_spec hs
    rw [loW_eq hn hp, perm_apply hc] at h1
    rw [hiW_eq hn hp, perm_apply hc] at h2
    rw [loW_eq hn hp, hiW_eq hn hp, he, perm_apply (valid_sweep hc hr.1), perm_apply hc]
    exact ht_sweep_mem hc hr ((mem_iff_of_ready hr).2 ⟨h1, h2⟩)
  stay s hs i h := by
    obtain ⟨hc, w, hp, hr, he⟩ := step_spec hs
    rw [loW_eq hn hp, hiW_eq hn hp, perm_apply hc] at h
    rw [he, perm_apply (valid_sweep hc hr.1), perm_apply hc]
    refine ht_sweep_not_mem hr.1 fun hi => ?_
    have := (mem_iff_of_ready hr).1 hi
    rcases h with h | h
    · exact absurd this.1 (not_le.2 h)
    · exact absurd this.2 (not_le.2 h)
  increasing s hs i j h1 h2 h3 := by
    obtain ⟨hc, w, hp, hr, -⟩ := step_spec hs
    rw [loW_eq hn hp, perm_apply hc] at h1
    rw [perm_apply hc, perm_apply hc] at h2
    rw [hiW_eq hn hp, perm_apply hc] at h3
    have hi := (mem_iff_of_ready hr).2 ⟨h1, h2.le.trans h3⟩
    have hj := (mem_iff_of_ready hr).2 ⟨h1.trans h2.le, h3⟩
    exact (below_mem hr.1 hi hj).1 ((below_iff_ht hc).2 h2)

private theorem pick_isSome (s : Fin L.m) : (L.pick (L.state s)).isSome := by
  obtain ⟨-, w, hp, -⟩ := step_spec s.2
  simp [hp]

/-- The vertex swept at step `s`. -/
noncomputable def vtx (s : Fin L.m) : Fin L.m := (L.pick (L.state s)).get (pick_isSome s)

private theorem pick_vtx (s : Fin L.m) : L.pick (L.state s) = some (L.vtx s) :=
  (Option.some_get _).symm

private theorem block_iff (hn : 0 < n) (s : Fin L.m) (i : Fin n) :
    i ∈ (L.toWiring hn).block s ↔ i ∈ L.lines (L.vtx s) := by
  obtain ⟨hc, w, hp, hr, -⟩ := step_spec s.2
  obtain rfl : w = L.vtx s := Option.some_injective _ (hp.symm.trans (pick_vtx s))
  simp only [WiringDiagram.block, mem_filter, mem_univ, true_and]
  show L.loW hn s ≤ L.perm (L.state s) i ∧ L.perm (L.state s) i ≤ L.hiW hn s ↔ _
  rw [loW_eq hn hp, hiW_eq hn hp, perm_apply hc, mem_iff_of_ready hr]

private theorem vtx_injective : Function.Injective L.vtx := by
  have hsw : ∀ s : Fin L.m, L.vtx s ∉ L.sweptSet (L.state s) ∧
      L.vtx s ∈ L.sweptSet (L.state (s + 1)) := fun s => by
    obtain ⟨-, w, hp, hr, he⟩ := step_spec s.2
    obtain rfl : w = L.vtx s := Option.some_injective _ (hp.symm.trans (pick_vtx s))
    rw [he, sweptSet_sweep hr]
    exact ⟨not_mem_sweptSet hr, mem_insert_self _ _⟩
  have key : ∀ s t : Fin L.m, s < t → L.vtx s ≠ L.vtx t := by
    intro s t hst h
    have h1 := sweptSet_mono (show (s : ℕ) + 1 ≤ t from hst) t.2.le (hsw s).2
    rw [h] at h1
    exact (hsw t).1 h1
  intro s t h
  rcases lt_trichotomy s t with hst | hst | hst
  · exact absurd h (key s t hst)
  · exact hst
  · exact absurd h.symm (key t s hst)

/-- For `0 < n`, consistent orders of the vertices along the lines come from a wiring diagram:
there is a wiring diagram whose crossings correspond one to one to the vertices, each crossing
taking the wires numbered by the lines of its vertex. -/
theorem exists_wiringDiagram (hn : 0 < n) :
    ∃ (W : WiringDiagram n) (f : Fin W.len ≃ Fin L.m),
      ∀ (s : Fin W.len) (i : Fin n), i ∈ W.block s ↔ i ∈ L.lines (f s) :=
  ⟨L.toWiring hn, Equiv.ofBijective L.vtx (Finite.injective_iff_bijective.1 vtx_injective),
    fun s i => block_iff hn s i⟩

end LocalSequences

/-- The combinatorial side of `WiringIncidence` for one arrangement: if `0 < n` and the
curves of `A` and some injectively placed points are described by consistent orders `L`, with
pseudoline `i` numbered `σ i` in `L`, then `A` satisfies the statement inside
`WiringIncidence`. -/
theorem wiringIncidence_of_localSequences {n : ℕ} (hn : 0 < n) (A : PseudolineArrangement n)
    (L : LocalSequences n) (σ : Equiv.Perm (Fin n)) (pt : Fin L.m → RP2)
    (hpt : Function.Injective pt) (hon : ∀ u i, σ i ∈ L.lines u → pt u ∈ A.curve i) :
    ∃ (W : WiringDiagram n) (σ : Equiv.Perm (Fin n)) (v : ℕ → RP2),
      (∀ s < W.len, ∀ i, σ i ∈ W.block s → v s ∈ A.curve i) ∧
        ∀ s < W.len, ∀ t < W.len, v s = v t → s = t := by
  obtain ⟨W, f, hf⟩ := L.exists_wiringDiagram hn
  let p0 : RP2 :=
    Projectivization.mk ℝ (fun _ : Fin 3 => (1 : ℝ)) fun h => one_ne_zero (congrFun h 0)
  refine ⟨W, σ, fun s => if h : s < W.len then pt (f ⟨s, h⟩) else p0, ?_, ?_⟩
  · intro s hs i hi
    simp only [hs, ↓reduceDIte]
    exact hon _ i ((hf ⟨s, hs⟩ (σ i)).1 hi)
  · intro s hs t ht h
    simp only [hs, ht, ↓reduceDIte] at h
    exact congrArg Fin.val (f.injective (hpt h))

end PseudolineNOver3LowerBou
