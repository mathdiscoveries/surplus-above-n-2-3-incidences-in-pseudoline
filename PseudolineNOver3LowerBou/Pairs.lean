/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Green
public import PseudolineNOver3LowerBou.Hats
import PseudolineNOver3LowerBou.Cells
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairs of wires with nearby labels -/

public section

namespace PseudolineNOver3LowerBou.WiringDiagram

open Finset

variable {n : ℕ} (W : WiringDiagram n)

/-- Few ordered pairs of distinct wires have nearby labels. -/
theorem sum_near_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ x ∈ (univ : Finset (Fin n)).offDiag, (if |slope x.1 - slope x.2| < ρ then 1 else 0 : ℝ)
      ≤ 2 * ρ * (n : ℝ) ^ 2 := by
  have hB : (univ : Finset (Fin n)).offDiag = ((univ : Finset (Fin n)) ×ˢ univ).filter
      fun x => x.1 ≠ x.2 := by
    ext x; simp [mem_offDiag]
  rw [hB, sum_filter, sum_product]
  have key : ∀ i ∈ (univ : Finset (Fin n)), ∑ l, (if i ≠ l then
      (if |slope i - slope l| < ρ then 1 else 0 : ℝ) else 0) ≤ 2 * ρ * n := by
    intro i _
    have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    let S : Finset ℕ := (range n).filter fun c : ℕ => |(c : ℝ) - i| < ρ * n
    have hi : (i : ℕ) ∈ S := mem_filter.2 ⟨mem_range.2 i.isLt, by simp; positivity⟩
    have h1 := card_near S (x := i) (r := ρ * n) (by positivity) fun c hc => (mem_filter.1 hc).2
    have h2 : ∑ l, (if i ≠ l then (if |slope i - slope l| < ρ then 1 else 0 : ℝ) else 0)
        ≤ (S.erase i).card := by
      simp only [← ite_and]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      refine card_le_card_of_injOn (fun l : Fin n => (l : ℕ)) ?_
        (fun a _ b _ h => Fin.ext h)
      intro l hl
      have hl := (mem_filter.1 (mem_coe.1 hl)).2
      refine mem_coe.2 (mem_erase.2 ⟨fun h => hl.1 (Fin.ext h.symm), mem_filter.2
        ⟨mem_range.2 l.isLt, ?_⟩⟩)
      have h3 := hl.2
      rw [slope, slope, ← sub_div, abs_div, abs_of_pos hn, div_lt_iff₀ hn] at h3
      rw [abs_sub_comm]; exact h3
    rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.2 ⟨_, hi⟩)] at h2
    push_cast at h2
    linarith
  refine (sum_le_sum key).trans (le_of_eq ?_)
  simp; ring

theorem pairing_slope (s : ℕ) :
    2 * W.pairing (fun _ => 1) slope s
      = ∑ x ∈ (W.block s).offDiag, |slope x.1 - slope x.2| := by
  have e : W.pairing (fun _ => 1) slope s = ∑ x ∈ (W.block s).offDiag,
      if x.2 < x.1 then 1 * slope x.1 else -(1 * slope x.1) := by
    rw [pairing]
    refine sum_equiv (Equiv.prodComm _ _) (fun x => ?_) (fun x _ => rfl)
    simp only [mem_offDiag, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, ne_eq]
    tauto
  rw [two_mul]
  nth_rewrite 2 [e]
  rw [pairing, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hne := (mem_offDiag.1 hx).2.2
  rcases lt_or_gt_of_ne hne with h | h
  · have := slope_mono h.le
    rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 this)]
    ring
  · have := slope_mono h.le
    rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), abs_of_nonneg (sub_nonneg.2 this)]
    ring

theorem pairing_slope_nonneg (s : ℕ) : 0 ≤ W.pairing (fun _ => 1) slope s := by
  have h := W.pairing_slope s
  have h1 : 0 ≤ ∑ x ∈ (W.block s).offDiag, |slope x.1 - slope x.2| :=
    sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem sum_one_le {ρ : ℝ} (hρ : 0 < ρ) (s : ℕ) :
    ∑ _x ∈ (W.block s).offDiag, (1 : ℝ)
      ≤ ∑ x ∈ (W.block s).offDiag, (if |slope x.1 - slope x.2| < ρ then 1 else 0 : ℝ)
        + 2 / ρ * W.pairing (fun _ => 1) slope s := by
  have e : 2 / ρ * W.pairing (fun _ => 1) slope s
      = ∑ x ∈ (W.block s).offDiag, |slope x.1 - slope x.2| / ρ := by
    rw [← sum_div, ← W.pairing_slope]; ring
  rw [e, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  split_ifs with h
  · have : 0 ≤ |slope x.1 - slope x.2| / ρ := by positivity
    linarith
  · rw [zero_add, le_div_iff₀ hρ, one_mul]; exact not_lt.1 h

/-- The hat weights of the wires. -/
@[expose] noncomputable def hatWeight (n k : ℕ) (p : Fin (k + 1)) (i : Fin n) : ℝ :=
  hat p (k * slope i)

theorem hatWeight_nonneg (k : ℕ) (p : Fin (k + 1)) (i : Fin n) : 0 ≤ hatWeight n k p i :=
  hat_nonneg _ _

theorem abs_hatWeight_le (k : ℕ) (p : Fin (k + 1)) (i : Fin n) : |hatWeight n k p i| ≤ 1 := by
  rw [abs_of_nonneg (hatWeight_nonneg k p i)]; exact hat_le_one _ _

theorem sum_hatWeight (k : ℕ) (i : Fin n) : ∑ p, hatWeight n k p i = 1 := by
  have h := sum_hat (k := k) (x := k * slope i) (mul_nonneg (Nat.cast_nonneg k) (slope_nonneg i))
    (mul_le_of_le_one_right (Nat.cast_nonneg k) (slope_le_one i))
  rw [← h, ← Fin.sum_univ_eq_sum_range (fun p => hat p (k * slope i))]
  rfl

theorem abs_hatWeight_sub_le (k : ℕ) (p : Fin (k + 1)) (i l : Fin n) :
    |hatWeight n k p i - hatWeight n k p l| ≤ 2 * k * |slope i - slope l| := by
  refine (abs_hat_sub_le _ _ _).trans (le_of_eq ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]; ring

private theorem slope_lt_of_hatWeight {k : ℕ} (hk : 0 < k) {p q : Fin (k + 1)} (hpq : p ≤ q)
    {i l : Fin n} (hi : hatWeight n k p i ≠ 0) (hl : hatWeight n k q l ≠ 0) (h : l < i) :
    |slope i - slope l| < 2 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := abs_lt.1 (abs_sub_lt_one_of_hat_ne_zero hi)
  have h2 := abs_lt.1 (abs_sub_lt_one_of_hat_ne_zero hl)
  have h3 : ((p : ℕ) : ℝ) ≤ (q : ℕ) := by exact_mod_cast hpq
  rw [abs_of_nonneg (sub_nonneg.2 (slope_mono h.le)), lt_div_iff₀ hk']
  linarith

/-- The pair sums of hat weights are, up to sign, the full pair sums, except for pairs of wires
with nearby labels. -/
theorem sum_defect_le {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s) (m : ℕ) :
    ∑ p, ∑ q, (∑ s ∈ range m, w s * ∑ x ∈ (W.block s).offDiag,
          hatWeight n k p x.1 * hatWeight n k q x.2
        - |∑ s ∈ range m, w s * W.pairing (hatWeight n k p) (hatWeight n k q) s|)
      ≤ 2 * ∑ s ∈ range m, w s * ∑ x ∈ (W.block s).offDiag,
          (if |slope x.1 - slope x.2| < 2 / k then 1 else 0 : ℝ) := by
  have key : ∀ p q, ∑ s ∈ range m, w s * ∑ x ∈ (W.block s).offDiag,
          hatWeight n k p x.1 * hatWeight n k q x.2
        - |∑ s ∈ range m, w s * W.pairing (hatWeight n k p) (hatWeight n k q) s|
      ≤ ∑ s ∈ range m, w s * ∑ x ∈ (W.block s).offDiag,
          2 * (hatWeight n k p x.1 * hatWeight n k q x.2) *
            (if |slope x.1 - slope x.2| < 2 / k then 1 else 0) := by
    intro p q
    have gen : ∀ e : ℝ, |e| = 1 → (∀ x : Fin n × Fin n, x.1 ≠ x.2 →
        hatWeight n k p x.1 * hatWeight n k q x.2 - e * (if x.1 < x.2 then
          hatWeight n k p x.1 * hatWeight n k q x.2 else
          -(hatWeight n k p x.1 * hatWeight n k q x.2))
        ≤ 2 * (hatWeight n k p x.1 * hatWeight n k q x.2) *
            (if |slope x.1 - slope x.2| < 2 / k then 1 else 0)) →
        ∑ s ∈ range m, w s * ∑ x ∈ (W.block s).offDiag,
          hatWeight n k p x.1 * hatWeight n k q x.2
        - |∑ s ∈ range m, w s * W.pairing (hatWeight n k p) (hatWeight n k q) s|
      ≤ ∑ s ∈ range m, w s * ∑ x ∈ (W.block s).offDiag,
          2 * (hatWeight n k p x.1 * hatWeight n k q x.2) *
            (if |slope x.1 - slope x.2| < 2 / k then 1 else 0) := by
      intro e he hx
      have h1 : e * ∑ s ∈ range m, w s * W.pairing (hatWeight n k p) (hatWeight n k q) s
          ≤ |∑ s ∈ range m, w s * W.pairing (hatWeight n k p) (hatWeight n k q) s| := by
        refine (le_abs_self _).trans (le_of_eq ?_)
        rw [abs_mul, he, one_mul]
      refine (sub_le_sub_left h1 _).trans ?_
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun s _ => ?_
      have e1 : w s * ∑ x ∈ (W.block s).offDiag, hatWeight n k p x.1 * hatWeight n k q x.2
          - e * (w s * W.pairing (hatWeight n k p) (hatWeight n k q) s)
          = w s * ∑ x ∈ (W.block s).offDiag, (hatWeight n k p x.1 * hatWeight n k q x.2
            - e * (if x.1 < x.2 then hatWeight n k p x.1 * hatWeight n k q x.2 else
              -(hatWeight n k p x.1 * hatWeight n k q x.2))) := by
        rw [sum_sub_distrib, ← mul_sum, ← pairing]; ring
      rw [e1]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun x hx' =>
        hx x (mem_offDiag.1 hx').2.2) (hw s)
    have pos : ∀ x : Fin n × Fin n, 0 ≤ hatWeight n k p x.1 * hatWeight n k q x.2 := fun x =>
      mul_nonneg (hatWeight_nonneg _ _ _) (hatWeight_nonneg _ _ _)
    rcases le_total p q with hpq | hpq
    · refine gen 1 (by norm_num) fun x hne => ?_
      rcases lt_or_gt_of_ne hne with h | h
      · rw [ite_eq_left h, one_mul, sub_self]
        exact mul_nonneg (mul_nonneg (by norm_num) (pos x)) (by split_ifs <;> norm_num)
      · rw [ite_eq_right (not_lt.2 h.le)]
        by_cases h1 : hatWeight n k p x.1 = 0
        · simp [h1]
        by_cases h2 : hatWeight n k q x.2 = 0
        · simp [h2]
        rw [ite_eq_left (slope_lt_of_hatWeight hk hpq h1 h2 h)]
        linarith
    · refine gen (-1) (by norm_num) fun x hne => ?_
      rcases lt_or_gt_of_ne hne with h | h
      · rw [ite_eq_left h]
        by_cases h1 : hatWeight n k p x.1 = 0
        · simp [h1]
        by_cases h2 : hatWeight n k q x.2 = 0
        · simp [h2]
        rw [ite_eq_left (by rw [abs_sub_comm]; exact slope_lt_of_hatWeight hk hpq h2 h1 h)]
        linarith
      · rw [ite_eq_right (not_lt.2 h.le)]
        have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pos x))
          (by split_ifs <;> norm_num :
            (0 : ℝ) ≤ if |slope x.1 - slope x.2| < 2 / k then 1 else 0)
        linarith
  refine (sum_le_sum fun p _ => sum_le_sum fun q _ => key p q).trans (le_of_eq ?_)
  have e : ∀ x : Fin n × Fin n, ∑ p, ∑ q, 2 * (hatWeight n k p x.1 * hatWeight n k q x.2) *
        (if |slope x.1 - slope x.2| < 2 / k then 1 else 0 : ℝ)
      = 2 * (if |slope x.1 - slope x.2| < 2 / k then 1 else 0) := by
    intro x
    rw [← sum_congr rfl fun p _ => sum_mul _ _ _, ← sum_mul]
    simp only [← mul_sum, sum_hatWeight, mul_one]
  rw [sum_congr rfl fun p _ => sum_comm, sum_comm, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [← mul_sum]
  rw [sum_congr rfl fun p _ => sum_comm, sum_comm, sum_congr rfl fun x _ => e x, ← mul_sum]
  ring

end PseudolineNOver3LowerBou.WiringDiagram
