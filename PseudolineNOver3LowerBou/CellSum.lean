/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Pairs
public import Mathlib.Analysis.Complex.Trigonometric
import PseudolineNOver3LowerBou.Isotropic
import PseudolineNOver3LowerBou.Wires
import PseudolineNOver3LowerBou.Kernel
import PseudolineNOver3LowerBou.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The kernel summed over one cell -/

public section

namespace PseudolineNOver3LowerBou.WiringDiagram

open Finset Real

variable {n : ℕ} (W : WiringDiagram n)

/-- The weighted number of ordered pairs of wires in common crossings, with the hat weights `p`
and `q`. -/
@[expose] noncomputable def pairSum (k : ℕ) (w : ℕ → ℝ) (p q : Fin (k + 1)) : ℝ :=
  ∑ s ∈ range W.len, w s * ∑ x ∈ (W.block s).offDiag, hatWeight n k p x.1 * hatWeight n k q x.2

theorem sum_pairSum_mul (k : ℕ) (w : ℕ → ℝ) (g : Fin (k + 1) → Fin (k + 1) → ℝ) :
    ∑ p, ∑ q, W.pairSum k w p q * g p q = ∑ s ∈ range W.len, w s *
      ∑ x ∈ (W.block s).offDiag, ∑ p, ∑ q, hatWeight n k p x.1 * hatWeight n k q x.2 * g p q := by
  simp only [pairSum, sum_mul, mul_sum]
  rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem sum_pairSum (k : ℕ) (w : ℕ → ℝ) :
    ∑ p, ∑ q, W.pairSum k w p q
      = ∑ s ∈ range W.len, w s * ∑ _x ∈ (W.block s).offDiag, (1 : ℝ) := by
  have h := W.sum_pairSum_mul k w fun _ _ => 1
  simp only [mul_one] at h
  rw [h]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [← mul_sum, sum_hatWeight, mul_one]

theorem pairSum_nonneg {k : ℕ} {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s) (p q : Fin (k + 1)) :
    0 ≤ W.pairSum k w p q :=
  sum_nonneg fun s _ => mul_nonneg (hw s) (sum_nonneg fun _ _ =>
    mul_nonneg (hatWeight_nonneg _ _ _) (hatWeight_nonneg _ _ _))

theorem abs_sum_pairing_le {k : ℕ} {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s) (p q : Fin (k + 1)) :
    |∑ s ∈ range W.len, w s * W.pairing (hatWeight n k p) (hatWeight n k q) s|
      ≤ W.pairSum k w p q := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw s)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_))
    (hw s)
  have := mul_nonneg (hatWeight_nonneg k p x.1) (hatWeight_nonneg k q x.2)
  split_ifs
  · rw [abs_of_nonneg this]
  · rw [abs_neg, abs_of_nonneg this]

/-- On a cell with nearly affine sums the kernel sum is small for well chosen angles. -/
theorem exists_angles {k : ℕ} (hk : 0 < k) {κ : ℝ → ℝ} (hκ : ∀ x, -1 ≤ x → x ≤ 1 → |κ x| ≤ 4)
    (hneg : ∀ (K : ℕ) (w θ : Fin K → ℝ), ∑ p, w p * cos (θ p) = 0 → ∑ p, w p * sin (θ p) = 0 →
      ∑ p, ∑ q, w p * w q * |sin ((θ p - θ q) / 2)| * κ (cos (θ p - θ q)) ≤ 0)
    {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s) {A e : ℝ} (hA : 0 ≤ A) (α β : Fin (k + 1) → ℝ)
    (h : ∀ p q, |∑ s ∈ range W.len, w s * W.pairing (hatWeight n k p) (hatWeight n k q) s
      - (α p * β q - β p * α q) * A| ≤ e) :
    ∃ θ : Fin (k + 1) → ℝ, ∑ p, ∑ q, W.pairSum k w p q * κ (cos (θ p - θ q))
      ≤ 8 * ∑ s ∈ range W.len, w s * ∑ x ∈ (W.block s).offDiag,
          (if |slope x.1 - slope x.2| < 2 / k then 1 else 0 : ℝ) + 4 * ((k : ℝ) + 1) ^ 2 * e := by
  obtain ⟨u, θ, -, hdet, hc, hs⟩ := exists_isotropic α β
  refine ⟨θ, ?_⟩
  have h1 := hneg _ u θ hc hs
  have h2 := W.sum_defect_le hk hw W.len
  have term : ∀ p q, W.pairSum k w p q * κ (cos (θ p - θ q))
      ≤ 4 * (W.pairSum k w p q
          - |∑ s ∈ range W.len, w s * W.pairing (hatWeight n k p) (hatWeight n k q) s|)
        + 4 * e + A * (u p * u q * |sin ((θ p - θ q) / 2)| * κ (cos (θ p - θ q))) := by
    intro p q
    have a1 := W.abs_sum_pairing_le hw p q
    have a2 := h p q
    have a3 := abs_le.1 (hκ _ (neg_one_le_cos (θ p - θ q)) (cos_le_one _))
    have a4 := abs_abs_sub_abs_le (∑ s ∈ range W.len, w s *
      W.pairing (hatWeight n k p) (hatWeight n k q) s) ((α p * β q - β p * α q) * A)
    rw [abs_mul _ A, abs_of_nonneg hA, show α p * β q - β p * α q = α p * β q - α q * β p by ring,
      hdet] at a4
    rw [show α p * β q - β p * α q = α p * β q - α q * β p by ring] at a2
    have a5 := abs_le.1 (a4.trans a2)
    set c := κ (cos (θ p - θ q))
    set j := |∑ s ∈ range W.len, w s * W.pairing (hatWeight n k p) (hatWeight n k q) s|
    set d := u p * u q * |sin ((θ p - θ q) / 2)|
    have b1 : (W.pairSum k w p q - j) * c ≤ (W.pairSum k w p q - j) * 4 :=
      mul_le_mul_of_nonneg_left a3.2 (sub_nonneg.2 a1)
    have b2 : (j - d * A) * c ≤ 4 * e := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul (abs_le.2 a3) (abs_le.2 a5) (abs_nonneg _) (by norm_num)
    linarith
  refine (sum_le_sum fun p _ => sum_le_sum fun q _ => term p q).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have h3 : A * ∑ p, ∑ q, u p * u q * |sin ((θ p - θ q) / 2)| * κ (cos (θ p - θ q)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hA h1
  have h4 : ∑ _p : Fin (k + 1), ∑ _q : Fin (k + 1), e = ((k : ℝ) + 1) ^ 2 * e := by
    simp; ring
  simp only [pairSum] at h2 ⊢
  rw [h4]
  linarith

/-- On every cell the kernel sum is at most four times the weighted number of pairs. -/
theorem kernel_sum_le {k : ℕ} {κ : ℝ → ℝ} (hκ : ∀ x, -1 ≤ x → x ≤ 1 → |κ x| ≤ 4)
    {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s) (θ : Fin (k + 1) → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ p, ∑ q, W.pairSum k w p q * κ (cos (θ p - θ q))
      ≤ 4 * ∑ s ∈ range W.len, w s * ∑ x ∈ (W.block s).offDiag,
          (if |slope x.1 - slope x.2| < ρ then 1 else 0 : ℝ)
        + 8 / ρ * ∑ s ∈ range W.len, w s * W.pairing (fun _ => 1) slope s := by
  have h1 : ∑ p, ∑ q, W.pairSum k w p q * κ (cos (θ p - θ q))
      ≤ ∑ p, ∑ q, 4 * W.pairSum k w p q := by
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    have a3 := abs_le.1 (hκ _ (neg_one_le_cos (θ p - θ q)) (cos_le_one _))
    have := mul_le_mul_of_nonneg_left a3.2 (W.pairSum_nonneg hw p q)
    linarith
  refine h1.trans ?_
  simp only [← mul_sum]
  rw [W.sum_pairSum k w]
  have h2 : ∑ s ∈ range W.len, w s * ∑ _x ∈ (W.block s).offDiag, (1 : ℝ)
      ≤ ∑ s ∈ range W.len, (w s * ∑ x ∈ (W.block s).offDiag,
          (if |slope x.1 - slope x.2| < ρ then 1 else 0 : ℝ)
        + 2 / ρ * (w s * W.pairing (fun _ => 1) slope s)) := by
    refine sum_le_sum fun s _ => ?_
    have := mul_le_mul_of_nonneg_left (W.sum_one_le hρ s) (hw s)
    refine this.trans (le_of_eq ?_)
    ring
  rw [sum_add_distrib, ← mul_sum] at h2
  have e : 8 / ρ * ∑ s ∈ range W.len, w s * W.pairing (fun _ => 1) slope s
      = 4 * (2 / ρ * ∑ s ∈ range W.len, w s * W.pairing (fun _ => 1) slope s) := by ring
  rw [e]
  linarith

private theorem block_bound {β b : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 2 ≤ m)
    (h : (if m ≤ 4 then β / 8 * m else 0) - m + (1 / 3 - β / 1000) * ((m : ℝ) * (m - 1)) ≤ b) :
    (1 / 3 - β / 1000 - β / 32) * ((m : ℝ) * (m - 1)) - (1 - β / 8) * m ≤ b := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : 0 ≤ (m : ℝ) * (m - 1) := mul_nonneg (by linarith) (by linarith)
  split_ifs at h with h4
  · have := mul_nonneg hβ.le h0
    linarith
  · have h5 : (5 : ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
    have : 0 ≤ β * ((m : ℝ) * (m - 5)) :=
      mul_nonneg hβ.le (mul_nonneg (by linarith) (by linarith))
    linarith

/-- The kernel sums over all cells add up to at least
`(1/3 - β/1000 - β/32) n (n - 1) - (1 - β/8) I`, where `I` is the number of incidences. -/
theorem le_sum_kernel {β : ℝ} {κ : ℝ → ℝ} (hβ : 0 < β)
    (hlow : ∀ (n : ℕ) (B : Finset (Fin n)) (θ : Fin n → ℝ), 2 ≤ B.card →
      (if B.card ≤ 4 then β / 8 * B.card else 0) - B.card
          + (1 / 3 - β / 1000) * (B.card * (B.card - 1))
        ≤ ∑ x ∈ B.offDiag, κ (cos (θ x.1 - θ x.2)))
    {ι : Type*} (T : Finset ι) (w : ι → ℕ → ℝ) (hw : ∀ Q s, 0 ≤ w Q s)
    (hw1 : ∀ s, ∑ Q ∈ T, w Q s = 1) {k : ℕ} (θ : ι → Fin (k + 1) → ℝ) :
    (1 / 3 - β / 1000 - β / 32) * ((n : ℝ) * (n - 1)) - (1 - β / 8) * W.incidences
      ≤ ∑ Q ∈ T, ∑ p, ∑ q, W.pairSum k (w Q) p q * κ (cos (θ Q p - θ Q q)) := by
  rw [sum_congr rfl fun Q _ => W.sum_pairSum_mul k (w Q) _, sum_comm]
  have h1 : (1 / 3 - β / 1000 - β / 32) * ((n : ℝ) * (n - 1)) - (1 - β / 8) * W.incidences
      = ∑ s ∈ range W.len, ((1 / 3 - β / 1000 - β / 32) * ((W.mult s : ℝ) * (W.mult s - 1))
        - (1 - β / 8) * W.mult s) := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, W.sum_mult_mul_pred, incidences]
    push_cast; rfl
  rw [h1]
  refine sum_le_sum fun s hs => ?_
  have h2 := W.two_le_mult (mem_range.1 hs)
  set b := (1 / 3 - β / 1000 - β / 32) * ((W.mult s : ℝ) * (W.mult s - 1))
        - (1 - β / 8) * W.mult s with hb
  have h3 : ∀ Q, b ≤ ∑ x ∈ (W.block s).offDiag, ∑ p, ∑ q,
      hatWeight n k p x.1 * hatWeight n k q x.2 * κ (cos (θ Q p - θ Q q)) := by
    intro Q
    refine le_average (μ := fun i p => hatWeight n k p i) (fun i p => hatWeight_nonneg k p i)
      (fun i => sum_hatWeight k i) (fun p q => κ (cos (θ Q p - θ Q q))) (W.block s) fun P => ?_
    refine block_bound hβ h2 ?_
    have := hlow n (W.block s) (fun i => θ Q (P i)) (by rw [W.card_block]; exact h2)
    rwa [W.card_block] at this
  calc b = ∑ Q ∈ T, w Q s * b := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left (h3 Q) (hw Q s)

end PseudolineNOver3LowerBou.WiringDiagram
