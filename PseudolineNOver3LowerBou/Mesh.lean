/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Order
import PseudolineNOver3LowerBou.Cells
import PseudolineNOver3LowerBou.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sums of weights below a given height are nearly affine at a bounded scale -/

public section

namespace PseudolineNOver3LowerBou.WiringDiagram

open Finset
open scoped NNReal

variable {n : ℕ} (W : WiringDiagram n)

private theorem abs_below_time_le {φ : Fin n → ℝ} {L : ℝ}
    (hφ : ∀ i l, |φ i - φ l| ≤ L * |slope i - slope l|) (c : ℕ) {s t : ℕ} (hst : s ≤ t)
    (ht : t ≤ W.len) :
    |W.below φ c t - W.below φ c s| ≤ L * (W.below slope c t - W.below slope c s) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    have h1 := ih (by omega)
    have h2 := W.abs_below_step_le_slope hφ c (s := t) (by omega)
    have e : W.below φ c (t + 1) - W.below φ c s
        = (W.below φ c (t + 1) - W.below φ c t) + (W.below φ c t - W.below φ c s) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
    ring

private theorem abs_below_node_le {φ : Fin n → ℝ} {L : ℝ} (hL : 0 ≤ L) (h1 : ∀ i, |φ i| ≤ 1)
    (hφ : ∀ i l, |φ i - φ l| ≤ L * |slope i - slope l|) {c d s t : ℕ} (hc : c ≤ n) (hd : d ≤ n)
    (hs : s ≤ W.len) (ht : t ≤ W.len) :
    |W.below φ c s - W.below φ d t| ≤ |(c : ℝ) - d|
      + L * (|W.below slope c s - W.below slope d t| + |(c : ℝ) - d|) := by
  have space : ∀ ψ : Fin n → ℝ, (∀ i, |ψ i| ≤ 1) → |W.below ψ c s - W.below ψ d s|
      ≤ |(c : ℝ) - d| := by
    intro ψ hψ
    rcases le_total c d with h | h
    · have := W.abs_below_sub_le hψ h hd s
      have h' : (c : ℝ) ≤ d := by exact_mod_cast h
      rw [abs_sub_comm, abs_sub_comm (c : ℝ), abs_of_nonneg (sub_nonneg.2 h')]; linarith
    · have := W.abs_below_sub_le hψ h hc s
      have h' : (d : ℝ) ≤ c := by exact_mod_cast h
      rw [abs_of_nonneg (sub_nonneg.2 h')]; linarith
  have time : |W.below φ d s - W.below φ d t| ≤ L * |W.below slope d s - W.below slope d t| := by
    rcases le_total s t with h | h
    · rw [abs_sub_comm, abs_sub_comm (W.below slope d s)]
      exact (W.abs_below_time_le hφ d h ht).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hL)
    · exact (W.abs_below_time_le hφ d h hs).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hL)
  have a1 := space φ h1
  have a2 := space slope abs_slope_le
  have a3 : |W.below slope d s - W.below slope d t|
      ≤ |W.below slope c s - W.below slope d t| + |(c : ℝ) - d| := by
    have := abs_sub_le (W.below slope d s) (W.below slope c s) (W.below slope d t)
    rw [abs_sub_comm (W.below slope d s) (W.below slope c s)] at this
    linarith
  have a4 := mul_le_mul_of_nonneg_left a3 hL
  have a5 := abs_sub_le (W.below φ c s) (W.below φ d s) (W.below φ d t)
  linarith

/-- For Lipschitz weights there is a bound `N₀`, the same for all wiring diagrams, such that at
some scale `1 / N` with `N ≤ N₀` the sums below a given height are nearly affine in the height and
in the sum of the slopes, away from few cells. -/
theorem exists_affine_cells (K : ℕ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (W : WiringDiagram n) (φ : Fin K → Fin n → ℝ), 0 < n →
      (∀ p i, |φ p i| ≤ 1) → (∀ p i l, |φ p i - φ p l| ≤ L * |slope i - slope l|) →
      ∃ N ≤ N₀, 0 < N ∧ ∃ bad ⊆ range (N + 1) ×ˢ range (N + 1),
        (bad.card : ℝ) ≤ ε * (N : ℝ) ^ 2 ∧
        ∀ Q ∈ range (N + 1) ×ˢ range (N + 1), Q ∉ bad → ∃ γ α β : Fin K → ℝ,
          (∀ p, |α p| ≤ 2 * L + 1) ∧ (∀ p, |β p| ≤ 2 * L + 1) ∧
          ∀ c ≤ n, ∀ s ≤ W.len, |(c : ℝ) / n - Q.1 / N| ≤ 3 / N →
            |W.below slope c s / n - Q.2 / N| ≤ 3 / N →
            ∀ p, |W.below (φ p) c s - (γ p + α p * c + β p * W.below slope c s)|
              ≤ ε * n / N := by
  classical
  let C : ℝ≥0 := ⟨2 * L + 1, by linarith⟩
  have hC : (C : ℝ) = 2 * L + 1 := rfl
  obtain ⟨N₀, h⟩ := exists_affine_scale K C hε
  refine ⟨N₀, fun {n} W φ hn h1 hφ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let z : ℕ × ℕ → ℝ × ℝ := fun a => ((a.1 : ℝ) / n, W.below slope a.1 a.2 / n)
  let S : Set (ℕ × ℕ) := {a | a.1 ≤ n ∧ a.2 ≤ W.len}
  let v : ℕ × ℕ → Fin K → ℝ := fun a p => W.below (φ p) a.1 a.2 / n
  have hv : ∀ a ∈ S, ∀ b ∈ S, dist (v a) (v b) ≤ C * dist (z a) (z b) := by
    intro a ha b hb
    refine (dist_pi_le_iff (by positivity)).2 fun p => ?_
    have k1 : |(a.1 : ℝ) - b.1| / n ≤ dist (z a) (z b) := by
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn']
    have k2 : |W.below slope a.1 a.2 - W.below slope b.1 b.2| / n ≤ dist (z a) (z b) := by
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn']
    have k3 := div_le_div_of_nonneg_right
      (W.abs_below_node_le hL (h1 p) (hφ p) ha.1 hb.1 ha.2 hb.2) hn'.le
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn', hC]
    refine k3.trans ?_
    rw [add_div, mul_div_assoc, add_div]
    have := mul_le_mul_of_nonneg_left (add_le_add k2 k1) hL
    linarith
  let f : ℝ × ℝ → Fin K → ℝ := fun x => if g : ∃ a ∈ S, z a = x then v g.choose else 0
  have hf : ∀ a ∈ S, f (z a) = v a := by
    intro a ha
    have g : ∃ b ∈ S, z b = z a := ⟨a, ha, rfl⟩
    have e : f (z a) = v g.choose := dite_eq_left g
    rw [e]
    have h2 := hv _ g.choose_spec.1 a ha
    rw [g.choose_spec.2, dist_self, mul_zero] at h2
    exact dist_le_zero.1 h2
  have hfL : LipschitzOnWith C f (z '' S) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hf a ha, hf b hb]
    exact hv a ha b hb
  obtain ⟨F, hF, hFf⟩ := hfL.extend_pi
  obtain ⟨N, hN, hN0, bad, hb, hcard, hgood⟩ := h F hF
  refine ⟨N, hN, hN0, bad, hb, hcard, fun Q hQ hQb => ?_⟩
  obtain ⟨γ, α, β, hα, hβ, happ⟩ := hgood Q hQ hQb
  refine ⟨fun p => n * γ p, α, β, hα, hβ, fun c hc s hs hx hy p => ?_⟩
  have ha : (c, s) ∈ S := ⟨hc, hs⟩
  have h2 := happ _ _ hx hy p
  have h3 : F ((c : ℝ) / n, W.below slope c s / n) = v (c, s) :=
    (hFf ⟨(c, s), ha, rfl⟩).symm.trans (hf (c, s) ha)
  rw [h3] at h2
  have e : W.below (φ p) c s - (n * γ p + α p * c + β p * W.below slope c s)
      = n * (v (c, s) p - (γ p + α p * (c / n) + β p * (W.below slope c s / n))) := by
    simp only [v]; field_simp
  rw [e, abs_mul, abs_of_pos hn']
  refine (mul_le_mul_of_nonneg_left h2 hn'.le).trans (le_of_eq (by ring))

end PseudolineNOver3LowerBou.WiringDiagram
