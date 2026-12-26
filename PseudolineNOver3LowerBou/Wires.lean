/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Lines
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-! # Basic facts about wiring diagrams and their drawings -/

public section

namespace PseudolineNOver3LowerBou

open Set Topology

/-! ## Heights -/

theorem level_rev {n : ℕ} (k : Fin n) : level n (Fin.rev k) = -level n k := by
  have hn : (n : ℝ) ≠ 0 := by
    have := k.pos
    exact_mod_cast this.ne'
  have h : ((Fin.rev k : Fin n) : ℝ) + k + 1 = n := by
    have h1 := Fin.val_rev k
    have h2 := k.isLt
    have h3 : ((Fin.rev k : Fin n) : ℕ) + k + 1 = n := by omega
    exact_mod_cast h3
  have e : ((Fin.rev k : Fin n) : ℝ) = n - k - 1 := by linarith
  rw [level, level, e]
  field_simp
  ring

theorem abs_level_lt {n : ℕ} (k : Fin n) : |level n k| < 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast k.pos
  have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : 0 < (2 * (k : ℝ) + 1) / n := by positivity
  have h2 : (2 * (k : ℝ) + 1) / n < 2 := (div_lt_iff₀ hn).2 (by linarith)
  rw [level, abs_lt]
  constructor <;> linarith

theorem level_injective (n : ℕ) : Function.Injective (level n) := by
  intro j k h
  have hn : (n : ℝ) ≠ 0 := by
    have := j.pos
    exact_mod_cast this.ne'
  have h1 : (2 * (j : ℝ) + 1) / n = (2 * (k : ℝ) + 1) / n := by
    simp only [level] at h; linarith
  have h2 := (div_left_inj' hn).1 h1
  exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))

/-- The piecewise linear function with value `a s` at every natural number `s`. -/
@[expose] noncomputable def polyline (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  a ⌊t⌋₊ + (t - ⌊t⌋₊) * (a (⌊t⌋₊ + 1) - a ⌊t⌋₊)

theorem polyline_nat (a : ℕ → ℝ) (s : ℕ) : polyline a s = a s := by
  simp [polyline]

theorem polyline_eq (a : ℕ → ℝ) {s : ℕ} {t : ℝ} (h1 : s ≤ t) (h2 : t ≤ s + 1) :
    polyline a t = a s + (t - s) * (a (s + 1) - a s) := by
  rcases h2.eq_or_lt with rfl | h2
  · have := polyline_nat a (s + 1)
    push_cast at this
    rw [this]
    ring
  · have : ⌊t⌋₊ = s := (Nat.floor_eq_iff ((Nat.cast_nonneg s).trans h1)).2 ⟨h1, h2⟩
    rw [polyline, this]

theorem continuousOn_polyline (a : ℕ → ℝ) (N : ℕ) : ContinuousOn (polyline a) (Icc 0 N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ) = Icc 0 (N : ℝ) ∪ Icc (N : ℝ) (N + 1) := by
      rw [Icc_union_Icc_eq_Icc (Nat.cast_nonneg N) (by linarith)]
      push_cast
      rfl
    rw [h]
    refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    refine ContinuousOn.congr (f := fun t => a N + (t - N) * (a (N + 1) - a N)) (by fun_prop) ?_
    exact fun t ht => polyline_eq a ht.1 ht.2

theorem abs_polyline_lt (a : ℕ → ℝ) (h : ∀ s, |a s| < 1) {t : ℝ} (ht : 0 ≤ t) :
    |polyline a t| < 1 := by
  have h1 := Nat.floor_le ht
  have h2 := Nat.lt_floor_add_one t
  have h3 := abs_lt.1 (h ⌊t⌋₊)
  have h4 := abs_lt.1 (h (⌊t⌋₊ + 1))
  rw [polyline]
  generalize a ⌊t⌋₊ = p at *
  generalize a (⌊t⌋₊ + 1) = q at *
  generalize hu : t - (⌊t⌋₊ : ℝ) = u
  have u0 : 0 ≤ u := by linarith
  have u1 : u < 1 := by linarith
  rw [abs_lt]
  constructor <;> nlinarith

namespace WiringDiagram

variable {n : ℕ} (W : WiringDiagram n)

theorem height_eq (i : Fin n) (x : ℝ) :
    W.height i x = polyline (fun s => level n (W.pos s i)) ((x + 1) * W.len / 2) := rfl

theorem height_neg_one (i : Fin n) : W.height i (-1) = level n i := by
  have h : ((-1 : ℝ) + 1) * W.len / 2 = (0 : ℕ) := by simp
  rw [height_eq, h, polyline_nat, W.start]

theorem height_one (i : Fin n) : W.height i 1 = -level n i := by
  have h : ((1 : ℝ) + 1) * W.len / 2 = W.len := by ring
  rw [height_eq, h, polyline_nat, W.finish, level_rev]

theorem abs_height_lt (i : Fin n) {x : ℝ} (hx : -1 ≤ x) : |W.height i x| < 1 := by
  rw [height_eq]
  refine abs_polyline_lt _ (fun s => abs_level_lt _) ?_
  have : 0 ≤ x + 1 := by linarith
  positivity

theorem continuousOn_height (i : Fin n) : ContinuousOn (W.height i) (Icc (-1) 1) := by
  have h : ContinuousOn (polyline fun s => level n (W.pos s i)) (Icc 0 W.len) :=
    continuousOn_polyline _ _
  refine h.comp (f := fun x : ℝ => (x + 1) * W.len / 2) (by fun_prop) fun x hx => ?_
  have h0 : (0 : ℝ) ≤ W.len := Nat.cast_nonneg _
  constructor
  · have : 0 ≤ x + 1 := by linarith [hx.1]
    positivity
  · nlinarith [hx.2]

/-! ## The wires are simple closed curves -/

theorem square_ne (x y : ℝ) : (![x, y, 1 - max |x| |y|] : Fin 3 → ℝ) ≠ 0 := by
  intro h
  have h0 : x = 0 := congrFun h 0
  have h1 : y = 0 := congrFun h 1
  have h2 : 1 - max |x| |y| = 0 := congrFun h 2
  rw [h0, h1] at h2
  norm_num at h2

/-- Two points of the square give the same point of the projective plane only if they
are equal or opposite points of the boundary. -/
theorem square_eq {x y x' y' : ℝ} (h1 : max |x| |y| ≤ 1) (h2 : max |x'| |y'| ≤ 1) {p : RP2}
    (hp : Represents ![x, y, 1 - max |x| |y|] p)
    (hp' : Represents ![x', y', 1 - max |x'| |y'|] p) :
    (x = x' ∧ y = y') ∨ (x = -x' ∧ y = -y' ∧ max |x| |y| = 1) := by
  obtain ⟨c, -, hc⟩ := hp.exists_smul hp'
  have e0 : x = c * x' := congrFun hc 0
  have e1 : y = c * y' := congrFun hc 1
  have e2 : 1 - max |x| |y| = c * (1 - max |x'| |y'|) := congrFun hc 2
  have e3 : max |x| |y| = |c| * max |x'| |y'| := by
    rw [e0, e1, abs_mul, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]
  have e4 : abs (1 - max |x| |y|) = |c| * abs (1 - max |x'| |y'|) := by rw [e2, abs_mul]
  rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 h2)] at e4
  have hc1 : |c| = 1 := by linarith
  rcases (abs_eq zero_le_one).1 hc1 with rfl | rfl
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith, by linarith⟩

theorem isSimpleClosedCurve_wire (i : Fin n) : IsSimpleClosedCurve (W.wire i) := by
  have hle : ∀ x ∈ Icc (-1 : ℝ) 1, max |x| |W.height i x| ≤ 1 := fun x hx =>
    max_le (abs_le.2 hx) (W.abs_height_lt i hx.1).le
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, 2 * u - 1 ∈ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨fun u => pt _ (square_ne (2 * u - 1) (W.height i (2 * u - 1))), ?_, ?_, ?_, ?_⟩
  · have hh : ContinuousOn (fun u : ℝ => W.height i (2 * u - 1)) (Icc 0 1) :=
      (W.continuousOn_height i).comp (by fun_prop) hmem
    rw [continuousOn_iff_continuous_domRestrict] at hh ⊢
    refine continuous_point (f := fun u : Icc (0 : ℝ) 1 =>
      ![2 * (u : ℝ) - 1, W.height i (2 * u - 1), 1 - max |2 * (u : ℝ) - 1| |W.height i (2 * u - 1)|])
      ?_ fun u => square_ne _ _
    have hh' : Continuous fun u : Icc (0 : ℝ) 1 => W.height i (2 * u - 1) := hh
    refine continuous_pi fun k => ?_
    fin_cases k
    · change Continuous fun u : Icc (0 : ℝ) 1 => 2 * (u : ℝ) - 1
      fun_prop
    · exact hh'
    · change Continuous fun u : Icc (0 : ℝ) 1 =>
        1 - max |2 * (u : ℝ) - 1| |W.height i (2 * u - 1)|
      exact continuous_const.sub ((by fun_prop : Continuous fun u : Icc (0 : ℝ) 1 =>
        |2 * (u : ℝ) - 1|).max hh'.abs)
  · refine (represents_mk _ (square_ne _ _)).unique
      ((represents_mk _ (square_ne _ _)).of_smul (c := -1) (by norm_num) ?_)
    have a0 : (2 : ℝ) * 0 - 1 = -1 := by norm_num
    have a1 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [a0, a1, W.height_neg_one, W.height_one]
    have hl := (abs_level_lt i).le
    ext k
    fin_cases k <;> simp [hl]
  · intro u hu v hv h
    have h1 := represents_mk _ (square_ne (2 * u - 1) (W.height i (2 * u - 1)))
    have h2 : Represents _ (pt _ (square_ne (2 * u - 1) (W.height i (2 * u - 1)))) :=
      ⟨square_ne (2 * v - 1) (W.height i (2 * v - 1)), h.symm⟩
    have mu := hmem u ⟨hu.1, hu.2.le⟩
    have mv := hmem v ⟨hv.1, hv.2.le⟩
    rcases square_eq (hle _ mu) (hle _ mv) h1 h2 with ⟨h, -⟩ | ⟨h, -, hb⟩
    · linarith
    · exfalso
      have hx : |2 * u - 1| = 1 := by
        rcases max_choice |2 * u - 1| |W.height i (2 * u - 1)| with h' | h'
        · rw [← h', hb]
        · exact absurd (h' ▸ hb) (W.abs_height_lt i mu.1).ne
      rcases (abs_eq zero_le_one).1 hx with h' | h'
      · linarith [hu.2]
      · linarith [hv.2]
  · ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, hmem u hu, represents_mk _ _⟩
    · rintro ⟨x, hx, hp⟩
      refine ⟨(x + 1) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      have e : 2 * ((x + 1) / 2) - 1 = x := by ring
      simp only [e]
      exact (represents_mk _ _).unique hp

theorem top_not_mem_wire (i : Fin n) {p : RP2} (hp : Represents ![0, 1, 0] p) : p ∉ W.wire i := by
  rintro ⟨x, hx, h⟩
  have hp' : Represents ![0, 1, 1 - max |(0 : ℝ)| |1|] p := by simpa using hp
  have hle := max_le (abs_le.2 hx) (W.abs_height_lt i hx.1).le
  have ha := abs_lt.1 (W.abs_height_lt i hx.1)
  rcases square_eq hle (by simp) h hp' with ⟨-, h⟩ | ⟨-, h, -⟩ <;> linarith

theorem centre_mem_wire (h : W.len = 1) (i : Fin n) {p : RP2} (hp : Represents ![0, 0, 1] p) :
    p ∈ W.wire i := by
  refine ⟨0, by simp, ?_⟩
  have h0 : W.height i 0 = 0 := by
    have e : (((0 : ℕ) : ℝ)) ≤ (0 + 1) * W.len / 2 ∧ (0 + 1) * W.len / 2 ≤ ((0 : ℕ) : ℝ) + 1 := by
      rw [h]; norm_num
    rw [height_eq, polyline_eq _ e.1 e.2, zero_add 1, W.start]
    have hf := W.finish i
    rw [h] at hf
    rw [hf, level_rev, h]
    push_cast
    ring
  rw [h0]
  simpa using hp

/-! ## Combinatorics -/

theorem two_le_mult {s : ℕ} (hs : s < W.len) : 2 ≤ W.mult s := by
  have h := W.lo_lt_hi s hs
  refine Finset.one_lt_card.2 ⟨(W.pos s).symm (W.lo s), ?_, (W.pos s).symm (W.hi s), ?_, ?_⟩
  · simpa using h.le
  · simpa using h.le
  · exact fun e => h.ne ((W.pos s).symm.injective e)

theorem crossingsOn_ne_zero {i : Fin n} (hi : i ≠ Fin.rev i) : W.crossingsOn i ≠ 0 := by
  intro h
  rw [crossingsOn, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  have key : ∀ s ≤ W.len, W.pos s i = i := by
    intro s
    induction s with
    | zero => exact fun _ => W.start i
    | succ s ih =>
      intro hs
      have h1 := h (Finset.mem_range.2 hs)
      rw [not_and_or, not_le, not_le] at h1
      rw [W.stay s hs i h1, ih (Nat.le_of_succ_le hs)]
  exact hi ((key _ le_rfl).symm.trans (W.finish i))

theorem len_ne_zero (hn : 2 ≤ n) : W.len ≠ 0 := by
  intro h
  have h1 := W.finish ⟨0, by omega⟩
  rw [h, W.start] at h1
  have h2 := congrArg Fin.val h1
  rw [Fin.val_rev] at h2
  simp only at h2
  omega

theorem incidences_ne_zero (hn : 2 ≤ n) : W.incidences ≠ 0 := by
  have h0 := Nat.pos_of_ne_zero (W.len_ne_zero hn)
  have h1 : W.mult 0 ≤ W.incidences :=
    Finset.single_le_sum (f := W.mult) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h0)
  have := W.two_le_mult h0
  omega

end WiringDiagram

/-! ## Examples -/

/-- Three wires crossing two at a time. -/
@[expose] def threeWires : WiringDiagram 3 where
  len := 3
  pos
    | 0 => 1
    | 1 => Equiv.swap 0 1
    | 2 => (finRotate 3).symm
    | _ => Fin.revPerm
  lo s := if s = 1 then 1 else 0
  hi s := if s = 1 then 2 else 1
  lo_lt_hi := by intro s hs; interval_cases s <;> decide
  start := by decide
  finish := by decide
  move := by intro s hs; interval_cases s <;> decide
  stay := by intro s hs; interval_cases s <;> decide
  increasing := by intro s hs; interval_cases s <;> decide

/-- All the wires crossing at once. -/
@[expose] def oneCrossing (n : ℕ) : WiringDiagram (n + 2) where
  len := 1
  pos s := if s = 0 then 1 else Fin.revPerm
  lo _ := 0
  hi _ := Fin.last (n + 1)
  lo_lt_hi _ _ := Fin.last_pos
  start _ := rfl
  finish _ := rfl
  move := by
    intro s hs i _ _
    obtain rfl : s = 0 := by omega
    have := i.isLt
    simp [Fin.val_rev]
    omega
  stay := by
    intro s _ i h
    rcases h with h | h
    · exact absurd h (Fin.not_lt_zero _)
    · exact absurd h (Fin.le_last _).not_gt
  increasing := by
    intro s hs i j _ h _
    obtain rfl : s = 0 := by omega
    exact h

theorem oneCrossing_mult (n : ℕ) : (oneCrossing n).mult 0 = n + 2 := by
  have h : ∀ i, (oneCrossing n).lo 0 ≤ (oneCrossing n).pos 0 i ∧
      (oneCrossing n).pos 0 i ≤ (oneCrossing n).hi 0 := fun i => ⟨Fin.zero_le _, Fin.le_last _⟩
  rw [WiringDiagram.mult, Finset.filter_true_of_mem fun i _ => h i, Finset.card_univ,
    Fintype.card_fin]

/-! ## Diagrams in which only two wires cross at a time -/

/-- The pairs of wires that have not crossed yet. -/
private def uncrossed {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun x => x.1 < x.2 ∧ p x.1 < p x.2

private theorem exists_adjacent {n : ℕ} (p : Equiv.Perm (Fin n)) (h : ∃ i, p i ≠ Fin.rev i) :
    ∃ a b, a < b ∧ (p b : ℕ) = p a + 1 := by
  by_contra hcon
  push Not at hcon
  -- otherwise `p⁻¹` reverses the order
  have step : ∀ k (hk : k + 1 < n), p.symm ⟨k + 1, hk⟩ < p.symm ⟨k, by omega⟩ := by
    intro k hk
    refine lt_of_le_of_ne (not_lt.1 fun h => hcon _ _ h (by simp)) fun e => ?_
    simpa using congrArg Fin.val (p.symm.injective e)
  have bound : ∀ k (hk : k < n), (p.symm ⟨k, hk⟩ : ℕ) + k + 1 ≤ n := by
    intro k
    induction k with
    | zero => intro hk; have := (p.symm ⟨0, hk⟩).isLt; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : (p.symm ⟨k + 1, hk⟩ : ℕ) < p.symm ⟨k, by omega⟩ := step k hk
      omega
  have bound' : ∀ m k (hk : k < n), k + m + 1 = n → m ≤ (p.symm ⟨k, hk⟩ : ℕ) := by
    intro m
    induction m with
    | zero => intros; omega
    | succ m ih =>
      intro k hk hm
      have h1 := ih (k + 1) (by omega) (by omega)
      have h2 : (p.symm ⟨k + 1, by omega⟩ : ℕ) < p.symm ⟨k, hk⟩ := step k (by omega)
      omega
  obtain ⟨i, hi⟩ := h
  apply hi
  have h1 := bound (p i) (p i).isLt
  have h2 := bound' (n - 1 - p i) (p i) (p i).isLt (by have := (p i).isLt; omega)
  simp only [Fin.eta, Equiv.symm_apply_apply] at h1 h2
  apply Fin.ext
  rw [Fin.val_rev]
  omega

/-- A sequence of crossings of two wires at a time that leads from `p` to the reversal. -/
private theorem exists_sorting {n : ℕ} (hn : 0 < n) : ∀ (N : ℕ) (p : Equiv.Perm (Fin n)),
    (uncrossed p).card ≤ N → ∃ (len : ℕ) (pos : ℕ → Equiv.Perm (Fin n)) (lo hi : ℕ → Fin n),
      pos 0 = p ∧ (∀ i, pos len i = Fin.rev i) ∧ ∀ s < len, (hi s : ℕ) = lo s + 1 ∧
        (∀ i, lo s ≤ pos s i → pos s i ≤ hi s → (pos (s + 1) i : ℕ) + pos s i = lo s + hi s) ∧
        (∀ i, pos s i < lo s ∨ hi s < pos s i → pos (s + 1) i = pos s i) ∧
        ∀ i j, lo s ≤ pos s i → pos s i < pos s j → pos s j ≤ hi s → i < j := by
  intro N
  induction N with
  | zero =>
    intro p hp
    by_cases h : ∃ i, p i ≠ Fin.rev i
    · obtain ⟨a, b, hab, h⟩ := exists_adjacent p h
      have : (a, b) ∈ uncrossed p := by
        simp only [uncrossed, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hab, Fin.lt_def.2 (by omega)⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hp)] at this
      simp at this
    · push Not at h
      exact ⟨0, fun _ => p, fun _ => ⟨0, hn⟩, fun _ => ⟨0, hn⟩, rfl, h, by simp⟩
  | succ N ih =>
    intro p hp
    by_cases h : ∃ i, p i ≠ Fin.rev i
    · obtain ⟨a, b, hab, h⟩ := exists_adjacent p h
      have hval : ∀ i, (p.trans (Equiv.swap (p a) (p b))) i =
          if p i = p a then p b else if p i = p b then p a else p i := fun i => by
        rw [Equiv.trans_apply, Equiv.swap_apply_def]
      have hinj : ∀ i j, (p i : ℕ) = p j → i = j := fun i j e => p.injective (Fin.ext e)
      have hlt : uncrossed (p.trans (Equiv.swap (p a) (p b))) ⊂ uncrossed p := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
        · rintro ⟨i, j⟩ hx
          simp only [uncrossed, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          refine ⟨hx.1, ?_⟩
          have h2 := hx.2
          rw [hval, hval, Fin.lt_def] at h2
          rw [Fin.lt_def]
          have hne : (p i : ℕ) ≠ p j := fun e => hx.1.ne (hinj _ _ e)
          by_contra hc
          split_ifs at h2 with h3 h4 h5 h6 h7 h8 <;> simp only [Fin.ext_iff] at * <;> try omega
          have e1 := hinj _ _ ‹(p i : ℕ) = p b›
          have e2 := hinj _ _ ‹(p j : ℕ) = p a›
          have := Fin.lt_def.1 hab
          have := Fin.lt_def.1 hx.1
          omega
        · intro e
          have h1 : (a, b) ∈ uncrossed p := by
            simp only [uncrossed, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hab, Fin.lt_def.2 (by omega)⟩
          rw [← e] at h1
          simp only [uncrossed, Finset.mem_filter, Finset.mem_univ, true_and, hval, ite_true] at h1
          have h2 := h1.2
          rw [ite_eq_right (fun e => hab.ne' (p.injective e)), Fin.lt_def] at h2
          omega
      obtain ⟨len, pos, lo, hi, h0, h1, h2⟩ := ih _ (Nat.le_of_lt_succ
        ((Finset.card_lt_card hlt).trans_le hp))
      refine ⟨len + 1, fun s => Nat.casesOn s p pos, fun s => Nat.casesOn s (p a) lo,
        fun s => Nat.casesOn s (p b) hi, rfl, h1, ?_⟩
      intro s hs
      cases s with
      | succ s => exact h2 s (by omega)
      | zero =>
        refine ⟨h, fun i hi1 hi2 => ?_, fun i hi => ?_, fun i j hi1 hi2 hi3 => ?_⟩
        · change (pos 0 i : ℕ) + p i = p a + p b
          have hi1 : (p a : ℕ) ≤ p i := hi1
          have hi2 : (p i : ℕ) ≤ p b := hi2
          rw [h0, hval]
          split_ifs with h3 h4 <;> simp only [Fin.ext_iff] at * <;> omega
        · change pos 0 i = p i
          have hi : (p i : ℕ) < p a ∨ (p b : ℕ) < p i := hi
          rw [h0, hval]
          split_ifs with h3 h4 <;> simp only [Fin.ext_iff] at * <;> omega
        · have hi1 : (p a : ℕ) ≤ p i := hi1
          have hi2 : (p i : ℕ) < p j := hi2
          have hi3 : (p j : ℕ) ≤ p b := hi3
          rw [hinj i a (by omega), hinj j b (by omega)]
          exact hab
    · push Not at h
      exact ⟨0, fun _ => p, fun _ => ⟨0, hn⟩, fun _ => ⟨0, hn⟩, rfl, h, by simp⟩

/-- For every positive `n` some wiring diagram has two wires at every crossing. -/
theorem exists_simple_wiring {n : ℕ} (hn : 0 < n) :
    ∃ W : WiringDiagram n, ∀ s < W.len, W.mult s = 2 := by
  obtain ⟨len, pos, lo, hi, h0, h1, h2⟩ := exists_sorting hn _ 1 le_rfl
  let W : WiringDiagram n :=
    { len := len
      pos := pos
      lo := lo
      hi := hi
      lo_lt_hi := fun s hs => Fin.lt_def.2 (by have := (h2 s hs).1; omega)
      start := fun i => by rw [h0]; rfl
      finish := h1
      move := fun s hs => (h2 s hs).2.1
      stay := fun s hs => (h2 s hs).2.2.1
      increasing := fun s hs => (h2 s hs).2.2.2 }
  refine ⟨W, fun s hs => le_antisymm ?_ (W.two_le_mult hs)⟩
  have h3 : (hi s : ℕ) = lo s + 1 := (h2 s hs).1
  have h4 : (Finset.univ.filter fun i => lo s ≤ pos s i ∧ pos s i ≤ hi s) ⊆
      {(pos s).symm (lo s), (pos s).symm (hi s)} := by
    intro i hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi'
    simp only [Finset.mem_insert, Finset.mem_singleton, Equiv.eq_symm_apply, Fin.ext_iff]
    omega
  exact (Finset.card_le_card h4).trans Finset.card_le_two

end PseudolineNOver3LowerBou
