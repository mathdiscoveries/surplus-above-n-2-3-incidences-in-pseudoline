/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Order
import PseudolineNOver3LowerBou.CellSum
import PseudolineNOver3LowerBou.Cells
import PseudolineNOver3LowerBou.Kernel
import PseudolineNOver3LowerBou.Mesh
import PseudolineNOver3LowerBou.Wires
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The surplus for wiring diagrams -/

public section

namespace PseudolineNOver3LowerBou

open Finset Real WiringDiagram

private theorem sum_cells_near {n : ℕ} (W : WiringDiagram n) {ι : Type*} (T : Finset ι)
    (w : ι → ℕ → ℝ) (hw1 : ∀ s, ∑ Q ∈ T, w Q s = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ Q ∈ T, ∑ s ∈ range W.len, w Q s * ∑ x ∈ (W.block s).offDiag,
      (if |slope x.1 - slope x.2| < ρ then 1 else 0 : ℝ) ≤ 2 * ρ * (n : ℝ) ^ 2 := by
  rw [sum_comm]
  simp only [← sum_mul, hw1, one_mul]
  rw [W.sum_offDiag_block]
  exact sum_near_le hρ

private theorem sum_kernel_le {n : ℕ} (W : WiringDiagram n) {k N M : ℕ} (hk : 0 < k)
    {κ : ℝ → ℝ} (hκ : ∀ x, -1 ≤ x → x ≤ 1 → |κ x| ≤ 4)
    (hneg : ∀ (K : ℕ) (w θ : Fin K → ℝ), ∑ p, w p * cos (θ p) = 0 → ∑ p, w p * sin (θ p) = 0 →
      ∑ p, ∑ q, w p * w q * |sin ((θ p - θ q) / 2)| * κ (cos (θ p - θ q)) ≤ 0)
    (hN : 0 < N) (hNn : N ≤ n) (hM : ∀ s < W.len, W.mult s ≤ M) (hMN : M * N ≤ n)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) {bad : Finset (ℕ × ℕ)}
    (hbad : bad ⊆ range (N + 1) ×ˢ range (N + 1)) (hcard : (bad.card : ℝ) ≤ ε * (N : ℝ) ^ 2)
    (hgood : ∀ Q ∈ range (N + 1) ×ˢ range (N + 1), Q ∉ bad → ∃ γ α β : Fin (k + 1) → ℝ,
      (∀ p, |α p| ≤ 2 * (2 * k) + 1) ∧ (∀ p, |β p| ≤ 2 * (2 * k) + 1) ∧
      ∀ c ≤ n, ∀ s ≤ W.len, |(c : ℝ) / n - Q.1 / N| ≤ 3 / N →
        |W.below slope c s / n - Q.2 / N| ≤ 3 / N →
        ∀ p, |W.below (hatWeight n k p) c s - (γ p + α p * c + β p * W.below slope c s)|
          ≤ ε * n / N) :
    ∃ (w : ℕ × ℕ → ℕ → ℝ) (θ : ℕ × ℕ → Fin (k + 1) → ℝ), (∀ Q s, 0 ≤ w Q s) ∧
      (∀ s, ∑ Q ∈ range (N + 1) ×ˢ range (N + 1), w Q s = 1) ∧
      ∑ Q ∈ range (N + 1) ×ˢ range (N + 1),
        ∑ p, ∑ q, W.pairSum k (w Q) p q * κ (cos (θ Q p - θ Q q))
      ≤ 32 / k * (n : ℝ) ^ 2 + 8 * ρ * (n : ℝ) ^ 2 + 240 * ε / ρ * (n : ℝ) ^ 2
        + 4 * ((k : ℝ) + 1) ^ 2 * (24 * (2 * (2 * k) + 1) ^ 2 * (N * M * n)
          + 32 * (2 * (2 * k) + 1) * ε * (n : ℝ) ^ 2) := by
  classical
  obtain ⟨w, D, R, hw, hw1, hD, hR, hDs, hRs, hA, hcell⟩ := W.exists_cells hN hNn hM hMN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hN.trans_le hNn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set T := range (N + 1) ×ˢ range (N + 1) with hT
  set C : ℝ := 2 * (2 * k) + 1 with hC
  have hC1 : 1 ≤ C := by rw [hC]; linarith
  set η : ℝ := ε * n / N with hη
  have hη0 : 0 ≤ η := by positivity
  let A : ℕ × ℕ → ℝ := fun Q => ∑ s ∈ range W.len, w Q s * W.pairing (fun _ => 1) slope s
  let near : ℝ → ℕ × ℕ → ℝ := fun r Q => ∑ s ∈ range W.len, w Q s *
    ∑ x ∈ (W.block s).offDiag, (if |slope x.1 - slope x.2| < r then 1 else 0 : ℝ)
  have hA0 : ∀ Q, 0 ≤ A Q := fun Q =>
    sum_nonneg fun s _ => mul_nonneg (hw Q s) (W.pairing_slope_nonneg s)
  have hnear0 : ∀ r Q, 0 ≤ near r Q := fun r Q =>
    sum_nonneg fun s _ => mul_nonneg (hw Q s) (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have h1 : ∀ Q, ∃ θ : Fin (k + 1) → ℝ, Q ∈ T →
      ∑ p, ∑ q, W.pairSum k (w Q) p q * κ (cos (θ p - θ q))
        ≤ 8 * near (2 / k) Q + 4 * near ρ Q
          + 4 * ((k : ℝ) + 1) ^ 2 * (3 * C ^ 2 * D Q + 4 * C * η * R Q)
          + if Q ∈ bad then 8 / ρ * A Q else 0 := by
    intro Q
    have p1 := hnear0 (2 / k) Q
    have p2 := hnear0 ρ Q
    have p3 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (3 * C ^ 2 * D Q + 4 * C * η * R Q) := by
      have := hD Q
      have := hR Q
      positivity
    by_cases hQ : Q ∈ T
    · by_cases hb : Q ∈ bad
      · refine ⟨fun _ => 0, fun _ => ?_⟩
        have := W.kernel_sum_le hκ (hw Q) (fun _ : Fin (k + 1) => 0) hρ
        rw [ite_eq_left hb]
        simp only [near, A] at *
        linarith
      · obtain ⟨γ, α, β, hα, hβ, happ⟩ := hgood Q hQ hb
        have h2 := hcell (fun p => hatWeight n k p) hC1 hη0 (fun p i => abs_hatWeight_le k p i)
          (fun p i l => (abs_hatWeight_sub_le k p i l).trans
            (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (abs_nonneg _))) Q γ α β hα hβ happ
        obtain ⟨θ, hθ⟩ := W.exists_angles hk hκ hneg (hw Q) (hA0 Q) α β h2
        refine ⟨θ, fun _ => ?_⟩
        rw [ite_eq_right hb]
        simp only [near] at *
        linarith
    · exact ⟨fun _ => 0, fun h => absurd h hQ⟩
  choose θ hθ using h1
  refine ⟨w, θ, hw, hw1, (sum_le_sum fun Q hQ => hθ Q hQ).trans ?_⟩
  have s1 : ∑ Q ∈ T, near (2 / k) Q ≤ 2 * (2 / k) * (n : ℝ) ^ 2 :=
    sum_cells_near W T w hw1 (by positivity)
  have s2 : ∑ Q ∈ T, near ρ Q ≤ 2 * ρ * (n : ℝ) ^ 2 := sum_cells_near W T w hw1 hρ
  have s3 : ∑ Q ∈ T, (if Q ∈ bad then 8 / ρ * A Q else 0) ≤ 240 * ε / ρ * (n : ℝ) ^ 2 := by
    rw [sum_ite_mem, inter_eq_right.2 hbad, ← mul_sum]
    have h2 : ∑ Q ∈ bad, A Q ≤ bad.card * (30 * (n : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
      rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun Q _ => hA Q
    have h3 : bad.card * (30 * (n : ℝ) ^ 2 / (N : ℝ) ^ 2) ≤ 30 * ε * (n : ℝ) ^ 2 := by
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
      field_simp
    refine (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)).trans (le_of_eq ?_)
    ring
  have s4 : 3 * C ^ 2 * ∑ Q ∈ T, D Q + 4 * C * η * ∑ Q ∈ T, R Q
      ≤ 24 * C ^ 2 * (N * M * n) + 32 * C * ε * (n : ℝ) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left hDs (by positivity : 0 ≤ 3 * C ^ 2)
    have h3 : ∑ Q ∈ T, R Q ≤ 8 * N * n := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have := mul_le_mul_of_nonneg_right this hn'.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * C * η)
    have h5 : 4 * C * η * (8 * N * n) = 32 * C * ε * (n : ℝ) ^ 2 := by
      rw [hη]; field_simp; ring
    linarith
  have s5 := mul_le_mul_of_nonneg_left s4 (by positivity : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2)
  simp only [sum_add_distrib, ← mul_sum]
  have e1 : 8 * (2 * (2 / (k : ℝ)) * (n : ℝ) ^ 2) = 32 / k * (n : ℝ) ^ 2 := by ring
  linarith

private theorem final_arith {β δ n I e : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hδ : 0 < δ)
    (hδβ : δ ≤ β / 1000) (hn : 0 < n) (hnβ : 1 ≤ β / 1000 * n) (he : e ≤ β / 200 * n ^ 2)
    (h : (1 / 3 - β / 1000 - β / 32) * (n * (n - 1)) - (1 - β / 8) * I ≤ e) :
    (1 / 3 + δ) * n ^ 2 < I := by
  by_contra hI
  have h1 := mul_le_mul_of_nonneg_left (not_lt.1 hI) (by linarith : 0 ≤ 1 - β / 8)
  have h2 : n ≤ β / 1000 * n ^ 2 := by
    have := mul_le_mul_of_nonneg_right hnβ hn.le
    linarith
  have h3 : (1 - β / 8) * ((1 / 3 + δ) * n ^ 2) ≤ (1 / 3 - β / 24 + β / 1000) * n ^ 2 := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg n)
    have := mul_pos hβ hδ
    linarith
  have h4 : (1 / 3 - β / 1000 - β / 32) * n ≤ 1 / 3 * n :=
    mul_le_mul_of_nonneg_right (by linarith) hn.le
  have h5 : 0 < β * n ^ 2 := by positivity
  linarith

/-- The surplus above `n ^ 2 / 3` for wiring diagrams with small crossings. -/
theorem small_mult_wiring :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (n : ℕ) (W : WiringDiagram n),
      3 ≤ n → (∀ s < W.len, (W.mult s : ℝ) ≤ δ * n) →
        (1 / 3 + δ) * (n : ℝ) ^ 2 < W.incidences ∧
        ∃ i, (1 / 3 + δ) * (n : ℝ) < W.crossingsOn i ∧
          ⌈(n : ℚ) / 3⌉₊ + 1 ≤ W.crossingsOn i := by
  obtain ⟨β, κ, hβ, hβ1, hκ, hneg, hlow⟩ := exists_kernel
  obtain ⟨k, hk⟩ := exists_nat_gt (32000 / β)
  have hk' : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := by exact_mod_cast hk'
  set C : ℝ := 2 * (2 * k) + 1 with hC
  have hC0 : 0 < C := by positivity
  let ρ : ℝ := β / 8000
  have hρ : 0 < ρ := by positivity
  let ε : ℝ := min (β / (128000 * ((k : ℝ) + 1) ^ 2 * C)) (β / 1000 * ρ / 240)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_affine_cells (k + 1) (L := 2 * k) (by positivity) hε
  let δ : ℝ := min (β / 1000) (β / (96000 * ((k : ℝ) + 1) ^ 2 * C ^ 2 * (N₀ + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδβ : δ ≤ β / 1000 := min_le_left _ _
  have hδ2 : 96000 * ((k : ℝ) + 1) ^ 2 * C ^ 2 * (N₀ + 1) * δ ≤ β := by
    have := min_le_right (β / 1000) (β / (96000 * ((k : ℝ) + 1) ^ 2 * C ^ 2 * (N₀ + 1)))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  refine ⟨δ, hδ, by linarith, fun n W hn hW => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlen : 0 < W.len := Nat.pos_of_ne_zero (W.len_ne_zero (by omega))
  have hδn : 2 ≤ δ * n :=
    le_trans (by exact_mod_cast W.two_le_mult hlen) (hW 0 hlen)
  have key : (1 / 3 + δ) * (n : ℝ) ^ 2 < W.incidences := by
    obtain ⟨N, hNN, hN, bad, hbad, hcard, hgood⟩ := hN₀ W (hatWeight n k) (by omega)
      (abs_hatWeight_le k) (abs_hatWeight_sub_le k)
    let M : ℕ := ⌊δ * n⌋₊
    have hMδ : (M : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
    have hM : ∀ s < W.len, W.mult s ≤ M := fun s hs => Nat.le_floor (hW s hs)
    have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; linarith)
    have hNr : (N : ℝ) ≤ N₀ + 1 := by
      have : (N : ℝ) ≤ N₀ := by exact_mod_cast hNN
      linarith
    have hNδ : 96000 * ((k : ℝ) + 1) ^ 2 * C ^ 2 * (N * δ) ≤ β := by
      refine le_trans ?_ hδ2
      rw [mul_assoc _ ((N₀ : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNr hδ.le) (by positivity)
    have hNM : (N : ℝ) * M * n ≤ N * δ * (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hMδ (by positivity : (0 : ℝ) ≤ N * n)
      linarith
    have hbig : 1 ≤ 96000 * ((k : ℝ) + 1) ^ 2 * C ^ 2 := by
      have a1 : 1 ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have a2 : 1 ≤ C ^ 2 := one_le_pow₀ (by rw [hC]; linarith)
      have := one_le_mul_of_one_le_of_one_le a1 a2
      linarith
    have hNδ1 : N * δ ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ N * δ)
      linarith
    have hMN : M * N ≤ n := by
      have h1 := mul_le_mul_of_nonneg_left hMδ (Nat.cast_nonneg (α := ℝ) N)
      have h2 := mul_le_mul_of_nonneg_right hNδ1 hn'.le
      exact_mod_cast (by linarith : (M : ℝ) * N ≤ n)
    have hNn : N ≤ n := (Nat.le_mul_of_pos_left N hM1).trans hMN
    obtain ⟨w, θ, hw, hw1, hup⟩ := sum_kernel_le W hk0 hκ hneg hN hNn hM hMN hε hρ hbad hcard hgood
    have hlo := W.le_sum_kernel hβ hlow _ w hw hw1 θ
    refine final_arith hβ hβ1 hδ hδβ hn' ?_ ?_ (hlo.trans hup)
    · have := mul_le_mul_of_nonneg_right hδβ hn'.le
      linarith
    · have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      have e1 : 32 / (k : ℝ) ≤ β / 1000 := by
        rw [div_le_iff₀ hk']
        have := (div_lt_iff₀ hβ).1 hk
        linarith
      have e2 : 240 * ε / ρ ≤ β / 1000 := by
        rw [div_le_iff₀ hρ]
        have : ε ≤ β / 1000 * ρ / 240 := min_le_right _ _
        linarith
      have e3 : 128000 * ((k : ℝ) + 1) ^ 2 * C * ε ≤ β := by
        have := min_le_left (β / (128000 * ((k : ℝ) + 1) ^ 2 * C)) (β / 1000 * ρ / 240)
        rwa [le_div_iff₀ (by positivity), mul_comm] at this
      have f1 := mul_le_mul_of_nonneg_right e1 hn2
      have f2 := mul_le_mul_of_nonneg_right e2 hn2
      have f3 := mul_le_mul_of_nonneg_right e3 hn2
      have f4 := mul_le_mul_of_nonneg_right hNδ hn2
      have f5 := mul_le_mul_of_nonneg_left hNM
        (by positivity : 0 ≤ 96 * ((k : ℝ) + 1) ^ 2 * C ^ 2)
      have f6 : 8 * ρ = β / 1000 := by simp only [ρ]; ring
      rw [f6]
      linarith
  refine ⟨key, ?_⟩
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin n)),
      (1 / 3 + δ) * (n : ℝ) < W.crossingsOn i := by
    refine exists_lt_of_sum_lt ?_
    have : (∑ i, (W.crossingsOn i : ℝ)) = W.incidences := by exact_mod_cast W.sum_crossingsOn
    rw [this]
    refine lt_of_eq_of_lt ?_ key
    simp; ring
  refine ⟨i, hi, ?_⟩
  have h1 : (n : ℝ) / 3 + 2 < W.crossingsOn i := by linarith
  have h2 : (n : ℚ) / 3 + 2 < W.crossingsOn i := by
    refine (Rat.cast_lt (K := ℝ)).1 ?_
    push_cast
    exact h1
  have h3 := Nat.ceil_lt_add_one (by positivity : (0 : ℚ) ≤ n / 3)
  have h4 : ((⌈(n : ℚ) / 3⌉₊ + 1 : ℕ) : ℚ) < W.crossingsOn i := by push_cast; linarith
  exact (Nat.cast_lt.1 h4).le

end PseudolineNOver3LowerBou
