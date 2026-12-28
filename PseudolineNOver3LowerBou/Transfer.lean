/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Order
public import PseudolineNOver3LowerBou.Counting
import PseudolineNOver3LowerBou.Surplus
import PseudolineNOver3LowerBou.Wires
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Incidence numbers of an arrangement and of its wiring diagram agree -/

public section

namespace PseudolineNOver3LowerBou

open Finset WiringDiagram

private theorem height_mid {n : ℕ} (W : WiringDiagram n) {s : ℕ} (hs : s < W.len) {i : Fin n}
    (hi : i ∈ W.block s) :
    W.height i ((2 * s + 1) / W.len - 1) = ((W.lo s : ℝ) + W.hi s + 1) / n - 1 := by
  have hl : (0 : ℝ) < W.len := by exact_mod_cast (by omega : 0 < W.len)
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have ht : ((2 * s + 1) / W.len - 1 + 1) * W.len / 2 = (s : ℝ) + 1 / 2 := by field_simp; ring
  have h1 : (W.pos (s + 1) i : ℝ) + W.pos s i = W.lo s + W.hi s := by
    rcases W.step hs i with h | h
    · exact_mod_cast h.2.2.2
    · exact absurd hi h.1
  rw [W.height_eq, ht, polyline_eq _ (s := s) (by linarith) (by linarith), level, level]
  have h2 : (W.pos (s + 1) i : ℝ) = W.lo s + W.hi s - W.pos s i := by linarith
  rw [h2]
  field_simp
  ring

private theorem exists_nodes {n : ℕ} (W : WiringDiagram n) : ∃ v : ℕ → RP2,
    (∀ s < W.len, ∀ i ∈ W.block s, v s ∈ W.wire i) ∧
      ∀ s < W.len, ∀ t < W.len, v s = v t → s = t := by
  let x : ℕ → ℝ := fun s => (2 * s + 1) / W.len - 1
  let y : ℕ → ℝ := fun s => ((W.lo s : ℝ) + W.hi s + 1) / n - 1
  have hx : ∀ s < W.len, |x s| < 1 := by
    intro s hs
    have hl : (0 : ℝ) < W.len := by exact_mod_cast (by omega : 0 < W.len)
    have h1 : (s : ℝ) + 1 ≤ W.len := by exact_mod_cast hs
    have h2 : 0 < (2 * (s : ℝ) + 1) / W.len := by positivity
    have h3 : (2 * (s : ℝ) + 1) / W.len < 2 := (div_lt_iff₀ hl).2 (by linarith)
    rw [abs_lt]
    constructor <;> simp only [x] <;> linarith
  have hy : ∀ s < W.len, |y s| < 1 := by
    intro s hs
    obtain ⟨i, hi⟩ : (W.block s).Nonempty := by
      rw [← card_pos, W.card_block]; have := W.two_le_mult hs; omega
    have := height_mid W hs hi
    simp only [y]
    rw [← this]
    exact W.abs_height_lt i (abs_lt.1 (hx s hs)).1.le
  refine ⟨fun s => pt _ (square_ne (x s) (y s)), fun s hs i hi => ?_, fun s hs t ht h => ?_⟩
  · refine ⟨x s, ⟨(abs_lt.1 (hx s hs)).1.le, (abs_lt.1 (hx s hs)).2.le⟩, ?_⟩
    have : W.height i (x s) = y s := height_mid W hs hi
    rw [this]
    exact represents_mk _ _
  · have h1 := max_lt (hx s hs) (hy s hs)
    have h2 := max_lt (hx t ht) (hy t ht)
    have h3 := represents_mk _ (square_ne (x t) (y t))
    have h : pt _ (square_ne (x s) (y s)) = pt _ (square_ne (x t) (y t)) := h
    rw [← h] at h3
    rcases square_eq h1.le h2.le (represents_mk _ (square_ne (x s) (y s))) h3 with h4 | h4
    · have hl : (W.len : ℝ) ≠ 0 := by exact_mod_cast (by omega : W.len ≠ 0)
      have h5 : (2 * (s : ℝ) + 1) / W.len = (2 * (t : ℝ) + 1) / W.len := by
        have := h4.1; simp only [x] at this; linarith
      have h6 := (div_left_inj' hl).1 h5
      exact_mod_cast (by linarith : (s : ℝ) = t)
    · exact absurd h4.2.2 h1.ne

/-- The part of `WiringTheorem` that the incidence counts use. Every arrangement that is not a
pencil has a wiring diagram `W`, a numbering `σ` of the pseudolines in the order of the wires and
distinct points `v s`, one for each crossing `s` of `W`, such that every pseudoline whose wire takes
part in crossing `s` passes through `v s`. No homeomorphism is asked for. -/
@[expose] def WiringIncidence : Prop :=
  ∀ (n : ℕ) (A : PseudolineArrangement n), ¬ A.IsPencil →
    ∃ (W : WiringDiagram n) (σ : Equiv.Perm (Fin n)) (v : ℕ → RP2),
      (∀ s < W.len, ∀ i, σ i ∈ W.block s → v s ∈ A.curve i) ∧
        ∀ s < W.len, ∀ t < W.len, v s = v t → s = t

/-- `WiringTheorem` gives `WiringIncidence`: the homeomorphism carries the middle points of the
crossings of the wires back to the arrangement. -/
theorem wiringIncidence_of_wiringTheorem (h : WiringTheorem) : WiringIncidence := by
  intro n A hA
  obtain ⟨W, σ, e, he⟩ := h n A hA
  obtain ⟨u, hu, huinj⟩ := exists_nodes W
  refine ⟨W, σ, fun s => e.symm (u s), fun s hs i hi => ?_,
    fun s hs t ht hst => huinj s hs t ht (e.symm.injective hst)⟩
  have : e (e.symm (u s)) ∈ W.wire (σ i) := by simpa using hu s hs _ hi
  rw [← he i] at this
  exact (e.injective.mem_set_image).1 this

/-- Assuming `WiringIncidence`, every arrangement that is not a pencil has the same total and
per-curve incidence counts as a suitably labelled wiring diagram, and no crossing of the diagram has
more wires than the largest multiplicity of the arrangement. -/
theorem exists_wiring_of_incidence (h : WiringIncidence) {n : ℕ} (A : PseudolineArrangement n)
    (hA : ¬ A.IsPencil) : ∃ (W : WiringDiagram n) (σ : Equiv.Perm (Fin n)),
      A.incidences = W.incidences ∧ (∀ l, A.vertsOn l = W.crossingsOn (σ l)) ∧
        ∀ s < W.len, W.mult s ≤ A.maxMult := by
  classical
  obtain ⟨W, σ, v, hv, hvinj'⟩ := h n A hA
  have hvinj : Set.InjOn v (range W.len : Finset ℕ) := by
    intro s hs t ht hst
    exact hvinj' s (mem_range.1 hs) t (mem_range.1 ht) hst
  have uniq : ∀ i j, i ≠ j → ∀ p ∈ A.curve i, p ∈ A.curve j →
      ∃ s < W.len, σ i ∈ W.block s ∧ σ j ∈ W.block s ∧ p = v s := by
    intro i j hij p hi hj
    obtain ⟨s, hs, h1, h2⟩ := W.exists_block (σ.injective.ne hij)
    obtain ⟨q, hq, -⟩ := A.crossing i j hij
    have e1 : p ∈ ({q} : Set RP2) := hq ▸ ⟨hi, hj⟩
    have e2 : v s ∈ ({q} : Set RP2) := hq ▸ ⟨hv s hs i h1, hv s hs j h2⟩
    exact ⟨s, hs, h1, h2, e1.trans e2.symm⟩
  have two : ∀ s < W.len, ∀ a, ∃ j, σ j ∈ W.block s ∧ j ≠ a := by
    intro s hs a
    have h1 : 1 < (W.block s).card := by rw [W.card_block]; exact W.two_le_mult hs
    obtain ⟨j, hj, hja⟩ := exists_mem_ne h1 (σ a)
    refine ⟨σ.symm j, by simpa using hj, fun h => hja ?_⟩
    rw [← h]; simp
  have hon : ∀ s < W.len, ∀ i, v s ∈ A.curve i ↔ σ i ∈ W.block s := by
    refine fun s hs i => ⟨fun hi => ?_, hv s hs i⟩
    obtain ⟨j, hj, hji⟩ := two s hs i
    obtain ⟨t, ht, h1, -, h3⟩ := uniq i j hji.symm _ hi (hv s hs j hj)
    have := hvinj (mem_coe.2 (mem_range.2 hs)) (mem_coe.2 (mem_range.2 ht)) h3
    rwa [this]
  have hvert : A.vertices = v '' (range W.len : Finset ℕ) := by
    ext p
    constructor
    · rintro ⟨i, j, hij, hi, hj⟩
      obtain ⟨s, hs, -, -, h3⟩ := uniq i j hij p hi hj
      exact ⟨s, mem_coe.2 (mem_range.2 hs), h3.symm⟩
    · rintro ⟨s, hs, rfl⟩
      have hs := mem_range.1 (mem_coe.1 hs)
      obtain ⟨a, -⟩ := two s hs (σ.symm (W.lo s))
      obtain ⟨i, hi, -⟩ := two s hs a
      obtain ⟨j, hj, hji⟩ := two s hs i
      exact ⟨i, j, hji.symm, hv s hs i hi, hv s hs j hj⟩
  have hmult : ∀ s < W.len, A.mult (v s) = W.mult s := by
    intro s hs
    rw [mult_eq_card, ← W.card_block, ← card_map σ.toEmbedding]
    congr 1
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, hon s hs]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · exact fun hi => ⟨σ.symm i, by simpa using hi, by simp⟩
  refine ⟨W, σ, ?_, fun l => ?_, fun s hs => ?_⟩
  · rw [PseudolineArrangement.incidences, hvert, finsum_mem_image hvinj,
      finsum_mem_coe_finset, WiringDiagram.incidences]
    exact sum_congr rfl fun s hs => hmult s (mem_range.1 hs)
  · have h1 : A.vertices ∩ A.curve l
        = v '' (((range W.len).filter fun s => σ l ∈ W.block s : Finset ℕ) : Set ℕ) := by
      rw [hvert]
      ext p
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hp⟩
        have hs' := mem_range.1 (mem_coe.1 hs)
        exact ⟨s, mem_coe.2 (mem_filter.2 ⟨mem_range.2 hs', (hon s hs' l).1 hp⟩), rfl⟩
      · rintro ⟨s, hs, rfl⟩
        have hs := mem_filter.1 (mem_coe.1 hs)
        exact ⟨⟨s, mem_coe.2 hs.1, rfl⟩, (hon s (mem_range.1 hs.1) l).2 hs.2⟩
    rw [PseudolineArrangement.vertsOn, h1, Set.InjOn.ncard_image, Set.ncard_coe_finset,
      WiringDiagram.crossingsOn]
    · congr 1
      ext s
      simp [WiringDiagram.block]
    · exact hvinj.mono (coe_subset.2 (filter_subset _ _))
  · rw [← hmult s hs]
    refine le_csSup ((vertices_finite A).image _).bddAbove ⟨v s, ?_, rfl⟩
    rw [hvert]
    exact ⟨s, mem_coe.2 (mem_range.2 hs), rfl⟩

/-- Assuming `WiringTheorem`, every arrangement that is not a pencil has the same total and
per-curve incidence counts as a suitably labelled wiring diagram, and no crossing of the diagram has
more wires than the largest multiplicity of the arrangement. -/
theorem exists_wiring (h : WiringTheorem) {n : ℕ} (A : PseudolineArrangement n)
    (hA : ¬ A.IsPencil) : ∃ (W : WiringDiagram n) (σ : Equiv.Perm (Fin n)),
      A.incidences = W.incidences ∧ (∀ l, A.vertsOn l = W.crossingsOn (σ l)) ∧
        ∀ s < W.len, W.mult s ≤ A.maxMult :=
  exists_wiring_of_incidence (wiringIncidence_of_wiringTheorem h) A hA

/-- The surplus above `n ^ 2 / 3` for pseudoline arrangements of small multiplicity, assuming only
`WiringIncidence`. -/
theorem small_mult_of_incidence (h : WiringIncidence) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (n : ℕ) (A : PseudolineArrangement n),
      3 ≤ n → ¬ A.IsPencil → (A.maxMult : ℝ) ≤ δ * n →
        (1 / 3 + δ) * (n : ℝ) ^ 2 < A.incidences ∧
        ∃ l, (1 / 3 + δ) * (n : ℝ) < A.vertsOn l ∧ ⌈(n : ℚ) / 3⌉₊ + 1 ≤ A.vertsOn l := by
  obtain ⟨δ, h0, h1, hδ⟩ := small_mult_wiring
  refine ⟨δ, h0, h1, fun n A hn hA hm => ?_⟩
  obtain ⟨W, σ, hI, hl, hM⟩ := exists_wiring_of_incidence h A hA
  obtain ⟨k1, i, k2, k3⟩ := hδ n W hn fun s hs =>
    le_trans (by exact_mod_cast hM s hs) hm
  refine ⟨by rw [hI]; exact k1, σ.symm i, ?_⟩
  rw [hl, Equiv.apply_symm_apply]
  exact ⟨k2, k3⟩

/-- The surplus above `n ^ 2 / 3` for pseudoline arrangements of small multiplicity, assuming the
published `WiringTheorem`. The compared `small_mult` is proved in `PseudolineNOver3LowerBou/Main.lean`. -/
theorem small_mult_of_wiringTheorem (h : WiringTheorem) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (n : ℕ) (A : PseudolineArrangement n),
      3 ≤ n → ¬ A.IsPencil → (A.maxMult : ℝ) ≤ δ * n →
        (1 / 3 + δ) * (n : ℝ) ^ 2 < A.incidences ∧
        ∃ l, (1 / 3 + δ) * (n : ℝ) < A.vertsOn l ∧ ⌈(n : ℚ) / 3⌉₊ + 1 ≤ A.vertsOn l :=
  small_mult_of_incidence (wiringIncidence_of_wiringTheorem h)

end PseudolineNOver3LowerBou
