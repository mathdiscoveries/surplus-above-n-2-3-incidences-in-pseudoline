/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Defs
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The order of the wires, and sums of weights below a given height

Two wires change order exactly once. For weights `φ` on the wires, `W.below φ c s` is the sum of
the weights of the wires in the lowest `c` positions at time `s`. -/

public section

namespace PseudolineNOver3LowerBou.WiringDiagram

variable {n : ℕ} (W : WiringDiagram n)

/-- The wires that take part in crossing `s`. -/
@[expose] def block (s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => W.lo s ≤ W.pos s i ∧ W.pos s i ≤ W.hi s

theorem card_block (s : ℕ) : (W.block s).card = W.mult s := rfl

theorem step {s : ℕ} (hs : s < W.len) (i : Fin n) :
    (i ∈ W.block s ∧ (W.lo s : ℕ) ≤ W.pos s i ∧ (W.pos s i : ℕ) ≤ W.hi s ∧
      (W.pos (s + 1) i : ℕ) + W.pos s i = W.lo s + W.hi s) ∨
    (i ∉ W.block s ∧ ((W.pos s i : ℕ) < W.lo s ∨ (W.hi s : ℕ) < W.pos s i) ∧
      (W.pos (s + 1) i : ℕ) = W.pos s i) := by
  by_cases h : W.lo s ≤ W.pos s i ∧ W.pos s i ≤ W.hi s
  · exact Or.inl ⟨by simp [block, h], h.1, h.2, W.move s hs i h.1 h.2⟩
  · have h' : W.pos s i < W.lo s ∨ W.hi s < W.pos s i := by
      rcases not_and_or.1 h with h | h
      · exact Or.inl (not_le.1 h)
      · exact Or.inr (not_le.1 h)
    exact Or.inr ⟨by simp only [block, Finset.mem_filter]; exact fun g => h g.2, h',
      congrArg Fin.val (W.stay s hs i h')⟩

theorem hi_eq {s : ℕ} (hs : s < W.len) : (W.hi s : ℕ) + 1 = W.lo s + W.mult s := by
  have h : W.block s = (Finset.Icc (W.lo s) (W.hi s)).map (W.pos s).symm.toEmbedding := by
    ext i
    simp [block]
  have h2 := congrArg Finset.card h
  rw [Finset.card_map, Fin.card_Icc, card_block] at h2
  have h3 : (W.lo s : ℕ) < W.hi s := W.lo_lt_hi s hs
  omega

theorem pos_ne (s : ℕ) {i l : Fin n} (h : i ≠ l) : (W.pos s i : ℕ) ≠ W.pos s l :=
  fun e => h ((W.pos s).injective (Fin.ext e))

theorem pos_lt_of_mem {s : ℕ} (hs : s < W.len) {i l : Fin n} (hi : i ∈ W.block s)
    (hl : l ∈ W.block s) (h : i < l) : (W.pos s i : ℕ) < W.pos s l := by
  have hi := (Finset.mem_filter.1 hi).2
  have hl := (Finset.mem_filter.1 hl).2
  by_contra hc
  have h1 := W.pos_ne s h.ne
  have h2 : W.pos s l < W.pos s i := by
    rw [Fin.lt_def]; omega
  exact absurd (W.increasing s hs l i hl.1 h2 hi.2) (not_lt.2 h.le)

theorem lt_of_pos_lt {s : ℕ} (hs : s < W.len) {i l : Fin n} (hi : i ∈ W.block s)
    (hl : l ∈ W.block s) (h : (W.pos s i : ℕ) < W.pos s l) : i < l := by
  rcases lt_trichotomy i l with h1 | h1 | h1
  · exact h1
  · subst h1; omega
  · have := W.pos_lt_of_mem hs hl hi h1; omega

/-- A pair of wires is reversed by crossing `s` exactly when both take part in it. -/
theorem order_step {s : ℕ} (hs : s < W.len) {i l : Fin n} (h : i < l) :
    ((if (W.pos s i : ℕ) < W.pos s l then 1 else 0 : ℝ)
      - if (W.pos (s + 1) i : ℕ) < W.pos (s + 1) l then 1 else 0)
      = if i ∈ W.block s ∧ l ∈ W.block s then 1 else 0 := by
  have hne := W.pos_ne s h.ne
  rcases W.step hs i with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ <;>
  rcases W.step hs l with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3⟩
  · have h1 := W.pos_lt_of_mem hs a1 b1 h
    have h2 : ¬ (W.pos (s + 1) i : ℕ) < W.pos (s + 1) l := by omega
    simp [a1, b1, h1, h2]
  all_goals
    have h2 : (W.pos (s + 1) i : ℕ) < W.pos (s + 1) l ↔ (W.pos s i : ℕ) < W.pos s l := by omega
    simp [a1, b1, h2]

theorem sum_ite_block_of_lt {i l : Fin n} (h : i < l) :
    ∑ s ∈ Finset.range W.len, (if i ∈ W.block s ∧ l ∈ W.block s then 1 else 0 : ℝ) = 1 := by
  rw [← Finset.sum_congr rfl fun s hs => W.order_step (Finset.mem_range.1 hs) h,
    Finset.sum_range_sub' (fun s => (if (W.pos s i : ℕ) < W.pos s l then 1 else 0 : ℝ)),
    W.start, W.start, W.finish, W.finish]
  have h1 : (i : ℕ) < l := h
  have h2 : ¬ ((Fin.rev i : Fin n) : ℕ) < (Fin.rev l : Fin n) := by
    simp only [Fin.val_rev]; omega
  rw [ite_eq_left h1, ite_eq_right h2, sub_zero]

/-- Two wires take part in exactly one common crossing. -/
theorem sum_ite_block {i l : Fin n} (h : i ≠ l) :
    ∑ s ∈ Finset.range W.len, (if i ∈ W.block s ∧ l ∈ W.block s then 1 else 0 : ℝ) = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact W.sum_ite_block_of_lt h
  · exact (Finset.sum_congr rfl fun s _ => by simp only [and_comm]).trans
      (W.sum_ite_block_of_lt h)

theorem exists_block {i l : Fin n} (h : i ≠ l) :
    ∃ s < W.len, i ∈ W.block s ∧ l ∈ W.block s := by
  by_contra hc
  push Not at hc
  have h1 := W.sum_ite_block h
  rw [Finset.sum_eq_zero fun s hs => ite_eq_right fun g =>
    hc s (Finset.mem_range.1 hs) g.1 g.2] at h1
  exact zero_ne_one h1

theorem block_unique {i l : Fin n} (h : i ≠ l) {s t : ℕ} (hs : s < W.len) (ht : t < W.len)
    (h1 : i ∈ W.block s) (h2 : l ∈ W.block s) (h3 : i ∈ W.block t) (h4 : l ∈ W.block t) :
    s = t := by
  by_contra hst
  have h5 := W.sum_ite_block h
  have h6 := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun s => (if i ∈ W.block s ∧ l ∈ W.block s then 1 else 0 : ℝ))
    (show ({s, t} : Finset ℕ) ⊆ Finset.range W.len by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.2 ‹_›)
    (fun x _ _ => by split_ifs <;> norm_num)
  rw [Finset.sum_pair hst, h5] at h6
  simp only [h1, h2, h3, h4, and_self, ite_true] at h6
  norm_num at h6

/-- Summing over ordered pairs of distinct wires at each crossing counts every ordered pair of
distinct wires once. -/
theorem sum_offDiag_block (f : Fin n × Fin n → ℝ) :
    ∑ s ∈ Finset.range W.len, ∑ x ∈ (W.block s).offDiag, f x
      = ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, f x := by
  have h1 : ∀ s, ∑ x ∈ (W.block s).offDiag, f x = ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (if x.1 ∈ W.block s ∧ x.2 ∈ W.block s then 1 else 0) * f x := by
    intro s
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_mul, W.sum_ite_block (Finset.mem_offDiag.1 hx).2.2, one_mul]

theorem sum_mult_mul_pred :
    ∑ s ∈ Finset.range W.len, ((W.mult s : ℝ) * (W.mult s - 1)) = n * (n - 1) := by
  have h : ∀ B : Finset (Fin n), ∑ _x ∈ B.offDiag, (1 : ℝ) = (B.card : ℝ) * (B.card - 1) := by
    intro B
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.offDiag_card,
      Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  have h1 := W.sum_offDiag_block fun _ => 1
  simp only [h, card_block, Finset.card_univ, Fintype.card_fin] at h1
  exact h1

theorem sum_crossingsOn : ∑ i, W.crossingsOn i = W.incidences := by
  simp only [crossingsOn, incidences, mult, Finset.card_filter]
  exact Finset.sum_comm

/-! ## Sums of weights below a given height -/

/-- The sum of the weights `φ` of the wires in the lowest `c` positions at time `s`. -/
@[expose] noncomputable def below (φ : Fin n → ℝ) (c s : ℕ) : ℝ :=
  ∑ i, if (W.pos s i : ℕ) < c then φ i else 0

theorem below_zero (φ : Fin n → ℝ) (s : ℕ) : W.below φ 0 s = 0 := by simp [below]

theorem below_top (φ : Fin n → ℝ) (s : ℕ) : W.below φ n s = ∑ i, φ i := by simp [below]

theorem below_succ (φ : Fin n → ℝ) (c s : ℕ) :
    W.below φ (c + 1) s - W.below φ c s = ∑ i, if (W.pos s i : ℕ) = c then φ i else 0 := by
  rw [below, below, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (W.pos s i : ℕ) c with h | h | h
  · simp [h, h.ne, h.trans (Nat.lt_succ_self c)]
  · simp [h]
  · simp [h.ne', not_lt.2 h.le, show ¬ (W.pos s i : ℕ) < c + 1 by omega]

theorem below_lin (a b : ℝ) (φ ψ : Fin n → ℝ) (c s : ℕ) :
    W.below (fun i => a * φ i + b * ψ i) c s = a * W.below φ c s + b * W.below ψ c s := by
  simp only [below, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem below_one {c : ℕ} (hc : c ≤ n) (s : ℕ) : W.below (fun _ => 1) c s = c := by
  induction c with
  | zero => simp [below_zero]
  | succ c ih =>
    have h := W.below_succ (fun _ => 1) c s
    have e : ∑ i, (if (W.pos s i : ℕ) = c then 1 else 0 : ℝ) = 1 := by
      rw [Finset.sum_eq_single ((W.pos s).symm ⟨c, hc⟩)]
      · simp
      · intro b _ hb
        refine ite_eq_right fun g => hb ?_
        rw [Equiv.eq_symm_apply]
        exact Fin.ext g
      · simp
    rw [e, ih (by omega)] at h
    push_cast
    linarith

theorem below_succ_eq (φ : Fin n → ℝ) {c : ℕ} (hc : c < n) (s : ℕ) :
    W.below φ (c + 1) s - W.below φ c s = φ ((W.pos s).symm ⟨c, hc⟩) := by
  rw [below_succ, Finset.sum_eq_single ((W.pos s).symm ⟨c, hc⟩)]
  · simp
  · intro b _ hb
    refine ite_eq_right fun g => hb ?_
    rw [Equiv.eq_symm_apply]
    exact Fin.ext g
  · simp

theorem below_step_eq_zero (φ : Fin n → ℝ) {c s : ℕ} (hs : s < W.len)
    (h : c ≤ W.lo s ∨ (W.hi s : ℕ) < c) : W.below φ c (s + 1) = W.below φ c s := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ((W.pos (s + 1) i : ℕ) < c) ↔ (W.pos s i : ℕ) < c := by
    rcases W.step hs i with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ <;> omega
  simp only [e]

theorem abs_below_step_le {φ : Fin n → ℝ} (hφ : ∀ i, |φ i| ≤ 1) {c s : ℕ} (hs : s < W.len) :
    |W.below φ c (s + 1) - W.below φ c s| ≤ W.mult s := by
  rw [below, below, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i, |(if (W.pos (s + 1) i : ℕ) < c then φ i else 0)
      - (if (W.pos s i : ℕ) < c then φ i else 0)| ≤ if i ∈ W.block s then 1 else 0 := by
    intro i
    rcases W.step hs i with ⟨a1, -⟩ | ⟨a1, -, a3⟩
    · rw [ite_eq_left a1]
      have := hφ i
      split_ifs <;> simp [this]
    · simp [a1, a3]
  refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
  rw [← card_block, Finset.sum_ite_mem, Finset.univ_inter]
  simp

/-- For weights that increase with the label, the sum below a height grows with time. -/
theorem below_mono_step {φ : Fin n → ℝ} (hφ : Monotone φ) (c : ℕ) {s : ℕ} (hs : s < W.len) :
    W.below φ c s ≤ W.below φ c (s + 1) := by
  let ρ : Equiv.Perm (Fin n) := (W.pos (s + 1)).trans (W.pos s).symm
  have h1 : ∀ i, W.pos s (ρ i) = W.pos (s + 1) i := fun i => by simp [ρ]
  have h2 : ∀ i, W.pos (s + 1) (ρ i) = W.pos s i := by
    intro i
    have g := congrArg Fin.val (h1 i)
    apply Fin.ext
    rcases W.step hs i with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ <;>
    rcases W.step hs (ρ i) with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3⟩ <;> omega
  let a : Fin n → ℝ := fun i => if (W.pos s i : ℕ) < c then 1 else 0
  let b : Fin n → ℝ := fun i => if (W.pos (s + 1) i : ℕ) < c then 1 else 0
  have ha : W.below φ c s = ∑ i, φ i * a i := by simp [below, a]
  have hb : W.below φ c (s + 1) = ∑ i, φ i * b i := by simp [below, b]
  have ha' : W.below φ c s = ∑ i, φ (ρ i) * b i := by
    rw [ha, ← Equiv.sum_comp ρ]; simp only [a, b, h1]
  have hb' : W.below φ c (s + 1) = ∑ i, φ (ρ i) * a i := by
    rw [hb, ← Equiv.sum_comp ρ]; simp only [a, b, h2]
  have key : 0 ≤ ∑ i, (φ (ρ i) - φ i) * (a i - b i) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have g := congrArg Fin.val (h1 i)
    rcases W.step hs i with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩
    · rcases W.step hs (ρ i) with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3⟩
      · rcases lt_trichotomy (W.pos s i : ℕ) (W.pos (s + 1) i) with h | h | h
        · have h3 := hφ (W.lt_of_pos_lt hs a1 b1 (by omega)).le
          refine mul_nonneg (by linarith) ?_
          simp only [a, b]
          split_ifs <;> first | (exfalso; omega) | norm_num
        · simp [a, b, h]
        · have h3 := hφ (W.lt_of_pos_lt hs b1 a1 (by omega)).le
          refine mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_
          simp only [a, b]
          split_ifs <;> first | (exfalso; omega) | norm_num
      · omega
    · simp [a, b, a3]
  have e : ∑ i, (φ (ρ i) - φ i) * (a i - b i)
      = 2 * (W.below φ c (s + 1) - W.below φ c s) := by
    have e1 : ∀ i, (φ (ρ i) - φ i) * (a i - b i)
        = φ (ρ i) * a i - φ (ρ i) * b i - φ i * a i + φ i * b i := fun i => by ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← ha, ← hb, ← ha', ← hb']
    ring
  linarith

/-- The label of a wire, scaled to the unit interval. -/
@[expose] noncomputable def slope (i : Fin n) : ℝ := (i : ℝ) / n

theorem slope_nonneg (i : Fin n) : 0 ≤ slope i := by unfold slope; positivity

theorem slope_le_one (i : Fin n) : slope i ≤ 1 := by
  have h : (i : ℝ) ≤ n := by exact_mod_cast i.isLt.le
  exact div_le_one_of_le₀ h (Nat.cast_nonneg n)

theorem slope_mono : Monotone (slope : Fin n → ℝ) := by
  intro i l h
  have h : (i : ℝ) ≤ l := by exact_mod_cast h
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

theorem abs_below_step_le_slope {φ : Fin n → ℝ} {L : ℝ}
    (hφ : ∀ i l, |φ i - φ l| ≤ L * |slope i - slope l|) (c : ℕ) {s : ℕ} (hs : s < W.len) :
    |W.below φ c (s + 1) - W.below φ c s|
      ≤ L * (W.below slope c (s + 1) - W.below slope c s) := by
  have key : ∀ e : ℝ, |e| = 1 → 0 ≤ L * (W.below slope c (s + 1) - W.below slope c s)
      + e * (W.below φ c (s + 1) - W.below φ c s) := by
    intro e he
    have h := W.below_mono_step (φ := fun i => L * slope i + e * φ i) (fun i l hil => by
      have h1 := hφ i l
      rw [abs_sub_comm (slope i), abs_of_nonneg (sub_nonneg.2 (slope_mono hil))] at h1
      have h2 : e * (φ i - φ l) ≤ |φ i - φ l| := by
        have := le_abs_self (e * (φ i - φ l))
        rwa [abs_mul, he, one_mul] at this
      change L * slope i + e * φ i ≤ L * slope l + e * φ l
      linarith) c hs
    rw [below_lin, below_lin] at h
    linarith
  rw [abs_le]
  constructor
  · linarith [key 1 (by norm_num)]
  · linarith [key (-1) (by norm_num)]

end PseudolineNOver3LowerBou.WiringDiagram
