/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Green
import PseudolineNOver3LowerBou.Hats
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Splitting the crossings of a wiring diagram among the cells of a grid -/

public section

namespace PseudolineNOver3LowerBou.WiringDiagram

open Finset

variable {n : ℕ} (W : WiringDiagram n)

/-! ## The heights of the nodes -/

theorem abs_below_sub_le {φ : Fin n → ℝ} {A : ℝ} (hφ : ∀ i, |φ i| ≤ A) {c d : ℕ} (hcd : c ≤ d)
    (hd : d ≤ n) (s : ℕ) : |W.below φ d s - W.below φ c s| ≤ A * (d - c) := by
  induction d, hcd using Nat.le_induction with
  | base => simp
  | succ d hcd ih =>
    have h1 := ih (by omega)
    have h2 := hφ ((W.pos s).symm ⟨d, hd⟩)
    rw [← W.below_succ_eq φ hd s] at h2
    have e : W.below φ (d + 1) s - W.below φ c s
        = (W.below φ (d + 1) s - W.below φ d s) + (W.below φ d s - W.below φ c s) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
    push_cast; ring

theorem abs_slope_le (i : Fin n) : |slope i| ≤ 1 := by
  rw [abs_of_nonneg (slope_nonneg i)]; exact slope_le_one i

theorem below_slope_nonneg (c s : ℕ) : 0 ≤ W.below slope c s :=
  sum_nonneg fun i _ => by split_ifs; exacts [slope_nonneg i, le_rfl]

theorem below_slope_le {c : ℕ} (hc : c ≤ n) (s : ℕ) : W.below slope c s ≤ n := by
  have h := (abs_le.1 (W.abs_below_sub_le abs_slope_le (Nat.zero_le c) hc s)).2
  rw [below_zero] at h
  have h1 : (c : ℝ) ≤ n := by exact_mod_cast hc
  push_cast at h
  linarith

private noncomputable def rise (c s : ℕ) : ℝ := W.below slope c (s + 1) - W.below slope c s

private theorem rise_nonneg (c : ℕ) {s : ℕ} (hs : s < W.len) : 0 ≤ W.rise c s :=
  sub_nonneg.2 (W.below_mono_step slope_mono c hs)

private theorem rise_le (c : ℕ) {s : ℕ} (hs : s < W.len) : W.rise c s ≤ W.mult s :=
  (le_abs_self _).trans (W.abs_below_step_le abs_slope_le hs)

private theorem rise_zero (s : ℕ) : W.rise 0 s = 0 := by simp [rise, below_zero]

private theorem rise_top (s : ℕ) : W.rise n s = 0 := by simp [rise, below_top]

private theorem sum_rise_le {g : ℕ → ℕ} (hg : ∀ c < n, g c ≤ n) :
    ∑ s ∈ range W.len, ∑ c ∈ range n, W.rise (g c) s ≤ (n : ℝ) ^ 2 := by
  rw [sum_comm]
  have h : ∀ c ∈ range n, ∑ s ∈ range W.len, W.rise (g c) s ≤ n := by
    intro c hc
    have e := sum_range_sub (fun s => W.below slope (g c) s) W.len
    simp only [rise]
    rw [e]
    have := W.below_slope_le (hg c (mem_range.1 hc)) W.len
    have := W.below_slope_nonneg (g c) 0
    linarith
  refine (sum_le_sum h).trans (le_of_eq ?_)
  simp; ring

private theorem pairing_one_slope {s : ℕ} (hs : s < W.len) :
    W.pairing (fun _ => 1) slope s = ∑ c ∈ range n, W.rise c s := by
  rw [← W.sum_quad _ _ hs]
  have e : ∀ c ∈ range n, quad (W.below fun _ => 1) (W.below slope) c s
      = W.rise c s + (W.rise (c + 1) s - W.rise c s) / 2 := by
    intro c hc
    have hc := mem_range.1 hc
    rw [quad, W.below_one hc, W.below_one hc.le, W.below_one hc, W.below_one hc.le]
    simp only [rise]; push_cast; ring
  rw [sum_congr rfl e, sum_add_distrib, ← sum_div, sum_range_sub (fun c => W.rise c s),
    rise_top, rise_zero]
  ring

/-! ## Cutoffs -/

private noncomputable def cut (u : ℝ) (Q : ℕ × ℕ) (c s : ℕ) : ℝ :=
  tent Q (u * c) (u * W.below slope c s)

private noncomputable def edgeCost (u : ℝ) (Q : ℕ × ℕ) : ℝ :=
  ∑ c ∈ range n, (W.cut u Q c 0 + W.cut u Q c W.len)
    + ∑ s ∈ range W.len, ∑ c ∈ range n, |W.cut u Q c (s + 1) - W.cut u Q c s|
    + ∑ s ∈ range W.len, ∑ c ∈ range n, |W.cut u Q (c + 1) s - W.cut u Q c s| * W.rise (c + 1) s

private noncomputable def shiftCost (u : ℝ) (Q : ℕ × ℕ) : ℝ :=
  ∑ s ∈ range W.len, ∑ c ∈ range n,
    (if (W.lo s : ℕ) ≤ c ∧ c ≤ W.hi s then |W.cut u Q (W.lo s) s - W.cut u Q c s| else 0)
      * (W.rise c s + W.rise (c + 1) s)

section Bounds

variable {N : ℕ} {u : ℝ} (hu : 0 < u) (hun : u * n = N)

include hu hun in
private theorem scaled_le {x : ℝ} (hx : x ≤ n) : u * x ≤ N := by
  rw [← hun]; exact mul_le_mul_of_nonneg_left hx hu.le

include hu hun in
private theorem sum_cut {c : ℕ} (hc : c ≤ n) (s : ℕ) :
    ∑ Q ∈ range (N + 1) ×ˢ range (N + 1), W.cut u Q c s = 1 :=
  sum_tent (by positivity) (scaled_le hu hun (by exact_mod_cast hc))
    (mul_nonneg hu.le (W.below_slope_nonneg c s)) (scaled_le hu hun (W.below_slope_le hc s))

include hu hun in
private theorem sum_abs_cut_sub_le {c d : ℕ} (hc : c ≤ n) (hd : d ≤ n) (s t : ℕ) :
    ∑ Q ∈ range (N + 1) ×ˢ range (N + 1), |W.cut u Q c s - W.cut u Q d t|
      ≤ 2 * u * |(c : ℝ) - d| + 2 * u * |W.below slope c s - W.below slope d t| := by
  refine (sum_abs_tent_sub_le (by positivity) (scaled_le hu hun (by exact_mod_cast hd))
    (mul_nonneg hu.le (W.below_slope_nonneg c s))
    (scaled_le hu hun (W.below_slope_le hc s))).trans (le_of_eq ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hu]; ring

include hu hun in
private theorem sum_edgeCost_le :
    ∑ Q ∈ range (N + 1) ×ˢ range (N + 1), W.edgeCost u Q ≤ 2 * n + 6 * u * (n : ℝ) ^ 2 := by
  have h1 : ∑ Q ∈ range (N + 1) ×ˢ range (N + 1),
      ∑ c ∈ range n, (W.cut u Q c 0 + W.cut u Q c W.len) = 2 * n := by
    rw [sum_comm]
    have : ∀ c ∈ range n, ∑ Q ∈ range (N + 1) ×ˢ range (N + 1),
        (W.cut u Q c 0 + W.cut u Q c W.len) = 2 := by
      intro c hc
      have hc := (mem_range.1 hc).le
      rw [sum_add_distrib, W.sum_cut hu hun hc, W.sum_cut hu hun hc]; norm_num
    rw [sum_congr rfl this]; simp; ring
  have h2 : ∑ Q ∈ range (N + 1) ×ˢ range (N + 1),
      ∑ s ∈ range W.len, ∑ c ∈ range n, |W.cut u Q c (s + 1) - W.cut u Q c s|
        ≤ 2 * u * (n : ℝ) ^ 2 := by
    rw [sum_comm]
    simp only [sum_comm (s := range (N + 1) ×ˢ range (N + 1)) (t := range n)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (W.sum_rise_le (g := id) fun c hc => hc.le)
      (by positivity : 0 ≤ 2 * u))
    simp only [mul_sum]
    refine sum_le_sum fun s hs => sum_le_sum fun c hc => ?_
    refine (W.sum_abs_cut_sub_le hu hun (mem_range.1 hc).le (mem_range.1 hc).le _ _).trans ?_
    rw [sub_self, abs_zero, mul_zero, zero_add]
    have := W.rise_nonneg c (mem_range.1 hs)
    rw [rise] at this
    rw [abs_of_nonneg this]; rfl
  have h3 : ∑ Q ∈ range (N + 1) ×ˢ range (N + 1), ∑ s ∈ range W.len, ∑ c ∈ range n,
      |W.cut u Q (c + 1) s - W.cut u Q c s| * W.rise (c + 1) s ≤ 4 * u * (n : ℝ) ^ 2 := by
    rw [sum_comm]
    simp only [sum_comm (s := range (N + 1) ×ˢ range (N + 1)) (t := range n)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (W.sum_rise_le (g := fun c => c + 1)
      fun c hc => hc) (by positivity : 0 ≤ 4 * u))
    simp only [mul_sum]
    refine sum_le_sum fun s hs => sum_le_sum fun c hc => ?_
    have hc := mem_range.1 hc
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (W.rise_nonneg _ (mem_range.1 hs))
    refine (W.sum_abs_cut_sub_le hu hun hc hc.le _ _).trans ?_
    have h4 := W.abs_below_sub_le abs_slope_le (Nat.le_succ c) hc s
    have h5 : |((c + 1 : ℕ) : ℝ) - c| = 1 := by push_cast; simp
    rw [h5]
    have h6 : ((c + 1 : ℕ) : ℝ) - c = 1 := by push_cast; ring
    rw [Nat.succ_eq_add_one, h6] at h4
    nlinarith
  simp only [edgeCost]
  rw [sum_add_distrib, sum_add_distrib]
  linarith

include hu hun in
private theorem sum_shiftCost_le {M : ℕ} (hM : ∀ s < W.len, W.mult s ≤ M) :
    ∑ Q ∈ range (N + 1) ×ˢ range (N + 1), W.shiftCost u Q ≤ 8 * u * M * (n : ℝ) ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (W.sum_rise_le (g := id) fun c hc => hc.le)
      (by positivity : 0 ≤ 4 * u * M)
  have h2 := mul_le_mul_of_nonneg_left (W.sum_rise_le (g := fun c => c + 1) fun c hc => hc)
      (by positivity : 0 ≤ 4 * u * M)
  have h3 : ∑ Q ∈ range (N + 1) ×ˢ range (N + 1), W.shiftCost u Q
      ≤ ∑ s ∈ range W.len, ∑ c ∈ range n, 4 * u * M * (W.rise c s + W.rise (c + 1) s) := by
    simp only [shiftCost]
    rw [sum_comm]
    simp only [sum_comm (s := range (N + 1) ×ˢ range (N + 1)) (t := range n)]
    refine sum_le_sum fun s hs => sum_le_sum fun c hc => ?_
    have hc := mem_range.1 hc
    have hs := mem_range.1 hs
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_
      (add_nonneg (W.rise_nonneg _ hs) (W.rise_nonneg _ hs))
    split_ifs with h
    · refine (W.sum_abs_cut_sub_le hu hun (W.lo s).isLt.le hc.le _ _).trans ?_
      have h4 := W.abs_below_sub_le abs_slope_le h.1 hc.le s
      have h5 := W.hi_eq hs
      have h6 := hM s hs
      have h7 : (c : ℝ) ≤ W.lo s + M := by
        have : c ≤ W.lo s + M := by omega
        exact_mod_cast this
      have h8 : ((W.lo s : ℕ) : ℝ) ≤ c := by exact_mod_cast h.1
      rw [abs_sub_comm (W.below slope (W.lo s) s), abs_sub_comm ((W.lo s : ℕ) : ℝ),
        abs_of_nonneg (sub_nonneg.2 h8)]
      nlinarith
    · simp; positivity
  refine h3.trans ?_
  simp only [mul_add, sum_add_distrib, mul_sum, id] at h1 h2 ⊢
  linarith

include hu in
private theorem near {Q : ℕ × ℕ} {c s : ℕ} (h : W.cut u Q c s ≠ 0) :
    |u * c - Q.1| < 1 ∧ |u * W.below slope c s - Q.2| < 1 := by
  have := hu
  exact abs_sub_lt_one_of_tent_ne_zero h

end Bounds

/-! ## The size of one cell -/

theorem card_near (S : Finset ℕ) {x r : ℝ} (hr : 0 ≤ r)
    (h : ∀ c ∈ S, |(c : ℝ) - x| < r) : (S.card : ℝ) ≤ 2 * r + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp; positivity
  have h1 := h _ (S.min'_mem hS)
  have h2 := h _ (S.max'_mem hS)
  have h3 : S ⊆ Icc (S.min' hS) (S.max' hS) := fun c hc =>
    mem_Icc.2 ⟨S.min'_le c hc, S.le_max' c hc⟩
  have h4 := card_le_card h3
  have h5 := S.min'_le_max' hS
  rw [Nat.card_Icc] at h4
  have h6 : S.card + S.min' hS ≤ S.max' hS + 1 := by omega
  have h7 : (S.card : ℝ) + S.min' hS ≤ S.max' hS + 1 := by exact_mod_cast h6
  have h8 := abs_lt.1 h1
  have h9 := abs_lt.1 h2
  linarith

private theorem clip_mono (a b : ℝ) {x y : ℝ} (h : x ≤ y) :
    min b (max a x) ≤ min b (max a y) := min_le_min_left _ (max_le_max_left _ h)

private theorem cell_size_le {N : ℕ} {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    {M : ℕ} (hM : ∀ s < W.len, W.mult s ≤ M) (huM : u * M ≤ 1) (Q : ℕ × ℕ) :
    ∑ s ∈ range W.len, W.cut u Q (W.lo s) s * W.pairing (fun _ => 1) slope s ≤ 30 / u ^ 2 := by
  have _ := N
  let a : ℝ := (Q.2 - 3) / u
  let b : ℝ := (Q.2 + 3) / u
  let θ : ℝ → ℝ := fun y => min b (max a y)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hu.le
  let S := (range n).filter fun c : ℕ => |u * c - Q.1| < 2
  have key : ∀ s < W.len, ∀ c ∈ range n, W.cut u Q (W.lo s) s * W.rise c s
      ≤ if |u * c - Q.1| < 2 then θ (W.below slope c (s + 1)) - θ (W.below slope c s) else 0 := by
    intro s hs c hc
    have hc := mem_range.1 hc
    have hr := W.rise_nonneg c hs
    have hθ : 0 ≤ if |u * c - Q.1| < 2 then
        θ (W.below slope c (s + 1)) - θ (W.below slope c s) else 0 := by
      split_ifs
      · exact sub_nonneg.2 (clip_mono a b (sub_nonneg.1 hr))
      · exact le_rfl
    by_cases h0 : c ≤ W.lo s ∨ (W.hi s : ℕ) < c
    · rw [rise, W.below_step_eq_zero slope hs h0, sub_self, mul_zero]; exact
        hθ.trans_eq (by rw [W.below_step_eq_zero slope hs h0])
    push Not at h0
    by_cases h1 : W.cut u Q (W.lo s) s = 0
    · rw [h1, zero_mul]; exact hθ
    obtain ⟨h2, h3⟩ := W.near hu h1
    have h5 := W.hi_eq hs
    have h6 := hM s hs
    have h7 : (c : ℝ) - (W.lo s : ℕ) ≤ M := by
      have : c ≤ W.lo s + M := by omega
      have : (c : ℝ) ≤ (W.lo s : ℕ) + M := by exact_mod_cast this
      linarith
    have h8 : 0 ≤ (c : ℝ) - (W.lo s : ℕ) := by
      have : ((W.lo s : ℕ) : ℝ) ≤ c := by exact_mod_cast h0.1.le
      linarith
    have h9 := W.abs_below_sub_le abs_slope_le h0.1.le hc.le s
    have h10 : W.rise c s ≤ M := (W.rise_le c hs).trans (by exact_mod_cast h6)
    have hm : ∀ {x : ℝ}, x ≤ M → u * x ≤ 1 := fun h =>
      (mul_le_mul_of_nonneg_left h hu.le).trans huM
    have g1 := hm h7
    have g2 := hm h10
    have g3 := mul_nonneg hu.le h8
    have g4 := mul_nonneg hu.le hr
    have h2 := abs_lt.1 h2
    have h3 := abs_lt.1 h3
    have h9 := abs_le.1 h9
    have g5 := mul_le_mul_of_nonneg_left h9.1 hu.le
    have g6 := mul_le_mul_of_nonneg_left h9.2 hu.le
    rw [one_mul] at g5 g6
    have e : W.rise c s = W.below slope c (s + 1) - W.below slope c s := rfl
    rw [e] at g2 g4
    have in1 : |u * c - Q.1| < 2 := by rw [abs_lt]; constructor <;> nlinarith
    have fix : ∀ y : ℝ, (Q.2 : ℝ) - 3 ≤ u * y → u * y ≤ Q.2 + 3 → θ y = y := by
      intro y hy hy'
      have k1 : a ≤ y := (div_le_iff₀ hu).2 (by linarith)
      have k2 : y ≤ b := (le_div_iff₀ hu).2 (by linarith)
      simp only [θ]
      rw [max_eq_right k1, min_eq_right k2]
    rw [ite_eq_left in1, fix _ (by nlinarith) (by nlinarith), fix _ (by nlinarith) (by nlinarith), ← e]
    exact (mul_le_mul_of_nonneg_right (tent_le_one _ _ _) hr).trans (one_mul _).le
  calc ∑ s ∈ range W.len, W.cut u Q (W.lo s) s * W.pairing (fun _ => 1) slope s
      = ∑ s ∈ range W.len, ∑ c ∈ range n, W.cut u Q (W.lo s) s * W.rise c s := by
        refine sum_congr rfl fun s hs => ?_
        rw [W.pairing_one_slope (mem_range.1 hs), mul_sum]
    _ ≤ ∑ s ∈ range W.len, ∑ c ∈ range n, (if |u * c - Q.1| < 2 then
          θ (W.below slope c (s + 1)) - θ (W.below slope c s) else 0) :=
        sum_le_sum fun s hs => sum_le_sum fun c hc => key s (mem_range.1 hs) c hc
    _ = ∑ c ∈ S, (θ (W.below slope c W.len) - θ (W.below slope c 0)) := by
        rw [sum_comm, sum_filter]
        refine sum_congr rfl fun c _ => ?_
        split_ifs
        · exact sum_range_sub (fun s => θ (W.below slope c s)) _
        · simp
    _ ≤ ∑ _c ∈ S, (b - a) := sum_le_sum fun c _ => by
        have h1 : θ (W.below slope c W.len) ≤ b := min_le_left _ _
        have h2 : a ≤ θ (W.below slope c 0) := le_min hab (le_max_left _ _)
        linarith
    _ = S.card * (6 / u) := by rw [sum_const, nsmul_eq_mul]; simp only [a, b]; ring
    _ ≤ (5 / u) * (6 / u) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine (card_near S (x := (Q.1 : ℝ) / u) (r := 2 / u) (by positivity) fun c hc => ?_).trans ?_
        · have h := (mem_filter.1 hc).2
          have e : (c : ℝ) - Q.1 / u = (u * c - Q.1) / u := by field_simp
          rw [e, abs_div, abs_of_pos hu]
          exact div_lt_div_of_pos_right h hu
        · have : 1 ≤ 1 / u := by rw [le_div_iff₀ hu]; linarith
          have e : 5 / u = 2 * (2 / u) + 1 / u := by ring
          rw [e]; linarith
    _ = 30 / u ^ 2 := by ring

/-! ## The pair sums in one cell -/

private theorem abs_quad_below_le {φ ψ : Fin n → ℝ} {A : ℝ} (hφ : ∀ i, |φ i| ≤ A)
    (hψ : ∀ i, |ψ i| ≤ A) (hφ' : ∀ i l, |φ i - φ l| ≤ A * |slope i - slope l|)
    (hψ' : ∀ i l, |ψ i - ψ l| ≤ A * |slope i - slope l|) {c s : ℕ} (hc : c < n)
    (hs : s < W.len) :
    |quad (W.below φ) (W.below ψ) c s| ≤ A ^ 2 * (W.rise c s + W.rise (c + 1) s) :=
  abs_quad_le (fun t => by rw [W.below_succ_eq φ hc]; exact hφ _)
    (fun t => by rw [W.below_succ_eq ψ hc]; exact hψ _)
    (W.abs_below_step_le_slope hφ' c hs) (W.abs_below_step_le_slope hφ' (c + 1) hs)
    (W.abs_below_step_le_slope hψ' c hs) (W.abs_below_step_le_slope hψ' (c + 1) hs)

private theorem quad_eq_zero (φ ψ : Fin n → ℝ) {c s : ℕ} (hs : s < W.len)
    (h : ¬ ((W.lo s : ℕ) ≤ c ∧ c ≤ W.hi s)) : quad (W.below φ) (W.below ψ) c s = 0 := by
  have h1 : c ≤ W.lo s ∨ (W.hi s : ℕ) < c := by omega
  have h2 : c + 1 ≤ W.lo s ∨ (W.hi s : ℕ) < c + 1 := by omega
  rw [quad, W.below_step_eq_zero φ hs h1, W.below_step_eq_zero φ hs h2,
    W.below_step_eq_zero ψ hs h1, W.below_step_eq_zero ψ hs h2]
  ring

private theorem abs_weighted_sub_le {φ ψ : Fin n → ℝ} {A : ℝ} (hφ : ∀ i, |φ i| ≤ A)
    (hψ : ∀ i, |ψ i| ≤ A) (hφ' : ∀ i l, |φ i - φ l| ≤ A * |slope i - slope l|)
    (hψ' : ∀ i l, |ψ i - ψ l| ≤ A * |slope i - slope l|) (u : ℝ) (Q : ℕ × ℕ) :
    |∑ s ∈ range W.len, W.cut u Q (W.lo s) s * W.pairing φ ψ s
      - ∑ s ∈ range W.len, ∑ c ∈ range n, W.cut u Q c s * quad (W.below φ) (W.below ψ) c s|
      ≤ A ^ 2 * W.shiftCost u Q := by
  rw [← sum_sub_distrib, shiftCost, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  have hs := mem_range.1 hs
  rw [← W.sum_quad φ ψ hs, mul_sum, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
  rw [← sub_mul, abs_mul]
  split_ifs with h
  · refine (mul_le_mul_of_nonneg_left (W.abs_quad_below_le hφ hψ hφ' hψ' (mem_range.1 hc) hs)
      (abs_nonneg _)).trans (le_of_eq (by ring))
  · rw [W.quad_eq_zero φ ψ hs h]; simp

private theorem near_node {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) {M : ℕ}
    (hM : ∀ s < W.len, W.mult s ≤ M) (huM : u * M ≤ 1) {Q : ℕ × ℕ} {c s c' s' : ℕ}
    (h : W.cut u Q c s ≠ 0) (hc : c' = c ∨ c' = c + 1) (hc' : c' ≤ n)
    (hs : s' = s ∨ s' = s + 1 ∧ s < W.len) :
    |u * c' - Q.1| ≤ 3 ∧ |u * W.below slope c' s' - Q.2| ≤ 3 := by
  obtain ⟨h1, h2⟩ := W.near hu h
  have h1 := abs_lt.1 h1
  have h2 := abs_lt.1 h2
  have h3 : 0 ≤ u * ((c' : ℝ) - c) ∧ u * ((c' : ℝ) - c) ≤ 1 := by
    rcases hc with rfl | rfl
    · simp
    · push_cast
      constructor <;> nlinarith
  have h4 : |u * (W.below slope c' s - W.below slope c s)| ≤ 1 := by
    have hcc : c ≤ c' := by omega
    rw [abs_mul, abs_of_pos hu]
    refine (mul_le_mul_of_nonneg_left (W.abs_below_sub_le abs_slope_le hcc hc' s) hu.le).trans ?_
    rw [one_mul]; exact h3.2
  have h5 : |u * (W.below slope c' s' - W.below slope c' s)| ≤ 1 := by
    rcases hs with rfl | ⟨rfl, hs⟩
    · simp
    · have h6 := W.rise_nonneg c' hs
      have h7 : W.rise c' s ≤ M := (W.rise_le c' hs).trans (by exact_mod_cast hM s hs)
      change |u * W.rise c' s| ≤ 1
      rw [abs_of_nonneg (mul_nonneg hu.le h6)]
      exact (mul_le_mul_of_nonneg_left h7 hu.le).trans huM
  have h4 := abs_le.1 h4
  have h5 := abs_le.1 h5
  rw [mul_sub] at h3 h4 h5
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

private theorem abs_cut_green {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) {M : ℕ}
    (hM : ∀ s < W.len, W.mult s ≤ M) (huM : u * M ≤ 1) {Q : ℕ × ℕ} {η A : ℝ} (hη : 0 ≤ η)
    (E H : ℕ → ℕ → ℝ)
    (hE : ∀ c ≤ n, ∀ s ≤ W.len, |u * c - Q.1| ≤ 3 → |u * W.below slope c s - Q.2| ≤ 3 →
      |E c s| ≤ η)
    (h1 : ∀ c < n, ∀ s, |H (c + 1) s - H c s| ≤ A)
    (h2 : ∀ c ≤ n, ∀ s < W.len, |H c (s + 1) - H c s|
        ≤ A * (W.below slope c (s + 1) - W.below slope c s))
    (h3 : ∀ s, H 0 (s + 1) = H 0 s) (h4 : ∀ s < W.len, H n (s + 1) = H n s) :
    |∑ s ∈ range W.len, ∑ c ∈ range n, W.cut u Q c s * quad E H c s|
      ≤ η * A * W.edgeCost u Q := by
  have key : ∀ {c s c' s' : ℕ}, W.cut u Q c s ≠ 0 → (c' = c ∨ c' = c + 1) → c' ≤ n →
      (s' = s ∨ s' = s + 1 ∧ s < W.len) → s' ≤ W.len → |E c' s'| ≤ η :=
    fun h hc hc' hs hs' =>
      have g := W.near_node hu hu1 hM huM h hc hc' hs
      hE _ hc' _ hs' g.1 g.2
  exact abs_sum_cutoff_quad_le (W.cut u Q) E H (W.below slope) n W.len hη
    (fun _ _ => tent_nonneg _ _ _) h1 h2 h3 h4
    (fun c hc s hs h => ⟨key h (.inl rfl) hc.le (.inl rfl) hs, key h (.inr rfl) hc (.inl rfl) hs⟩)
    (fun c hc s hs h => ⟨key h (.inl rfl) hc.le (.inr ⟨rfl, hs⟩) hs,
      key h (.inr rfl) hc (.inr ⟨rfl, hs⟩) hs⟩)
    (fun c hc s hs h => ⟨key h (.inl rfl) hc (.inl rfl) hs.le,
      key h (.inl rfl) hc (.inr ⟨rfl, hs⟩) hs⟩)

private theorem quad_split (P R T Y : ℕ → ℕ → ℝ) (a b a' b' g g' : ℝ) (c s : ℕ) :
    quad P R c s = quad (fun c s => P c s - (g + a * T c s + b * Y c s)) R c s
      - quad (fun c s => R c s - (g' + a' * T c s + b' * Y c s))
          (fun c s => a * T c s + b * Y c s) c s
      + (a * b' - b * a') * quad T Y c s := by
  unfold quad; ring

private theorem affine_step {C a b : ℝ} (hC : 0 ≤ C) (ha : |a| ≤ C) (hb : |b| ≤ C) :
    (∀ c < n, ∀ s, |a * W.below (fun _ => 1) (c + 1) s + b * W.below slope (c + 1) s
        - (a * W.below (fun _ => 1) c s + b * W.below slope c s)| ≤ 2 * C) ∧
    (∀ c ≤ n, ∀ s < W.len, |a * W.below (fun _ => 1) c (s + 1) + b * W.below slope c (s + 1)
        - (a * W.below (fun _ => 1) c s + b * W.below slope c s)|
        ≤ 2 * C * (W.below slope c (s + 1) - W.below slope c s)) := by
  constructor
  · intro c hc s
    have h1 := W.below_succ_eq slope hc s
    have h2 := abs_slope_le ((W.pos s).symm ⟨c, hc⟩)
    rw [← h1] at h2
    rw [W.below_one hc, W.below_one hc.le]
    have e : a * ((c + 1 : ℕ) : ℝ) + b * W.below slope (c + 1) s
        - (a * c + b * W.below slope c s)
        = a + b * (W.below slope (c + 1) s - W.below slope c s) := by push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hb h2 (abs_nonneg _) hC
    linarith
  · intro c hc s hs
    have h := W.rise_nonneg c hs
    rw [W.below_one hc, W.below_one hc]
    have e : a * (c : ℝ) + b * W.below slope c (s + 1) - (a * c + b * W.below slope c s)
        = b * W.rise c s := by rw [rise]; ring
    rw [e, abs_mul, abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_right (hb.trans (by linarith)) h

private theorem cell_estimate {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) {M : ℕ}
    (hM : ∀ s < W.len, W.mult s ≤ M) (huM : u * M ≤ 1) {Q : ℕ × ℕ} {C η : ℝ} (hC : 1 ≤ C)
    (hη : 0 ≤ η) {φ ψ : Fin n → ℝ} (hφ : ∀ i, |φ i| ≤ 1) (hψ : ∀ i, |ψ i| ≤ 1)
    (hφ' : ∀ i l, |φ i - φ l| ≤ C * |slope i - slope l|)
    (hψ' : ∀ i l, |ψ i - ψ l| ≤ C * |slope i - slope l|) {a b g a' b' g' : ℝ}
    (ha : |a| ≤ C) (hb : |b| ≤ C) (ha' : |a'| ≤ C) (hb' : |b'| ≤ C)
    (h : ∀ c ≤ n, ∀ s ≤ W.len, |u * c - Q.1| ≤ 3 → |u * W.below slope c s - Q.2| ≤ 3 →
      |W.below φ c s - (g + a * c + b * W.below slope c s)| ≤ η ∧
      |W.below ψ c s - (g' + a' * c + b' * W.below slope c s)| ≤ η) :
    |∑ s ∈ range W.len, W.cut u Q (W.lo s) s * W.pairing φ ψ s
        - (a * b' - b * a') *
          ∑ s ∈ range W.len, W.cut u Q (W.lo s) s * W.pairing (fun _ => 1) slope s|
      ≤ 3 * C ^ 2 * W.shiftCost u Q + 4 * C * η * W.edgeCost u Q := by
  have hC0 : 0 ≤ C := by linarith
  have aff := W.affine_step hC0 ha hb
  have g1 := W.abs_cut_green (Q := Q) hu hu1 hM huM hη (A := 2 * C)
    (fun c s => W.below φ c s - (g + a * W.below (fun _ => 1) c s + b * W.below slope c s))
    (W.below ψ)
    (fun c hc s hs h1 h2 => by rw [W.below_one hc]; exact (h c hc s hs h1 h2).1)
    (fun c hc s => by rw [W.below_succ_eq ψ hc]; exact (hψ _).trans (by linarith))
    (fun c _ s hs => (W.abs_below_step_le_slope hψ' c hs).trans
      (mul_le_mul_of_nonneg_right (by linarith) (W.rise_nonneg c hs)))
    (fun s => by rw [below_zero, below_zero]) (fun s _ => by rw [below_top, below_top])
  have g2 := W.abs_cut_green (Q := Q) hu hu1 hM huM hη (A := 2 * C)
    (fun c s => W.below ψ c s - (g' + a' * W.below (fun _ => 1) c s + b' * W.below slope c s))
    (fun c s => a * W.below (fun _ => 1) c s + b * W.below slope c s)
    (fun c hc s hs h1 h2 => by rw [W.below_one hc]; exact (h c hc s hs h1 h2).2)
    aff.1 aff.2
    (fun s => by simp only [below_zero]) (fun s _ => by simp only [below_top])
  have total : ∑ s ∈ range W.len, ∑ c ∈ range n,
        W.cut u Q c s * quad (W.below φ) (W.below ψ) c s
      = ∑ s ∈ range W.len, ∑ c ∈ range n, W.cut u Q c s * quad (fun c s =>
          W.below φ c s - (g + a * W.below (fun _ => 1) c s + b * W.below slope c s))
          (W.below ψ) c s
        - ∑ s ∈ range W.len, ∑ c ∈ range n, W.cut u Q c s * quad (fun c s =>
          W.below ψ c s - (g' + a' * W.below (fun _ => 1) c s + b' * W.below slope c s))
          (fun c s => a * W.below (fun _ => 1) c s + b * W.below slope c s) c s
        + (a * b' - b * a') * ∑ s ∈ range W.len, ∑ c ∈ range n,
          W.cut u Q c s * quad (W.below fun _ => 1) (W.below slope) c s := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun c _ => ?_
    rw [quad_split (W.below φ) (W.below ψ) (W.below fun _ => 1) (W.below slope) a b a' b' g g']
    ring
  have w1 := W.abs_weighted_sub_le (fun i => (hφ i).trans hC) (fun i => (hψ i).trans hC)
    hφ' hψ' u Q
  have w2 := W.abs_weighted_sub_le (φ := fun _ => 1) (ψ := slope) (A := 1) (by simp) abs_slope_le
    (fun i l => by simp) (fun i l => by simp) u Q
  have hdet : |a * b' - b * a'| ≤ 2 * C ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul ha hb' (abs_nonneg _) hC0
    have a2 := mul_le_mul hb ha' (abs_nonneg _) hC0
    linarith
  have w3 := mul_le_mul hdet w2 (abs_nonneg _) (by positivity)
  rw [← abs_mul, mul_sub] at w3
  rw [total] at w1
  have w1 := abs_le.1 w1
  have w3 := abs_le.1 w3
  have g1 := abs_le.1 g1
  have g2 := abs_le.1 g2
  rw [abs_le]
  constructor <;> linarith

/-- The crossings can be split among cells indexed by `{0, …, N}²` so that, in every cell where
the sums of weights are nearly affine, the pair sums are nearly those of the affine model. -/
theorem exists_cells {N M : ℕ} (hN : 0 < N) (hNn : N ≤ n) (hM : ∀ s < W.len, W.mult s ≤ M)
    (hMN : M * N ≤ n) :
    ∃ (w : ℕ × ℕ → ℕ → ℝ) (D R : ℕ × ℕ → ℝ), (∀ Q s, 0 ≤ w Q s) ∧
      (∀ s, ∑ Q ∈ range (N + 1) ×ˢ range (N + 1), w Q s = 1) ∧
      (∀ Q, 0 ≤ D Q) ∧ (∀ Q, 0 ≤ R Q) ∧
      ∑ Q ∈ range (N + 1) ×ˢ range (N + 1), D Q ≤ 8 * N * M * n ∧
      ∑ Q ∈ range (N + 1) ×ˢ range (N + 1), R Q ≤ 2 * n + 6 * N * n ∧
      (∀ Q, ∑ s ∈ range W.len, w Q s * W.pairing (fun _ => 1) slope s
        ≤ 30 * (n : ℝ) ^ 2 / (N : ℝ) ^ 2) ∧
      ∀ {K : ℕ} (φ : Fin K → Fin n → ℝ) {C η : ℝ}, 1 ≤ C → 0 ≤ η → (∀ p i, |φ p i| ≤ 1) →
        (∀ p i l, |φ p i - φ p l| ≤ C * |slope i - slope l|) →
        ∀ (Q : ℕ × ℕ) (γ α β : Fin K → ℝ), (∀ p, |α p| ≤ C) → (∀ p, |β p| ≤ C) →
          (∀ c ≤ n, ∀ s ≤ W.len, |(c : ℝ) / n - Q.1 / N| ≤ 3 / N →
            |W.below slope c s / n - Q.2 / N| ≤ 3 / N →
            ∀ p, |W.below (φ p) c s - (γ p + α p * c + β p * W.below slope c s)| ≤ η) →
          ∀ p q, |∑ s ∈ range W.len, w Q s * W.pairing (φ p) (φ q) s
              - (α p * β q - β p * α q) *
                ∑ s ∈ range W.len, w Q s * W.pairing (fun _ => 1) slope s|
            ≤ 3 * C ^ 2 * D Q + 4 * C * η * R Q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hN.trans_le hNn
  set u : ℝ := N / n with hu'
  have hu : 0 < u := by positivity
  have hun : u * n = N := by rw [hu']; field_simp
  have hu1 : u ≤ 1 := by rw [hu', div_le_one hn']; exact_mod_cast hNn
  have huM : u * M ≤ 1 := by
    rw [hu', div_mul_eq_mul_div, div_le_one hn']
    have : (M : ℝ) * N ≤ n := by exact_mod_cast hMN
    linarith
  refine ⟨fun Q s => W.cut u Q (W.lo s) s, W.shiftCost u, W.edgeCost u,
    fun Q s => tent_nonneg _ _ _, fun s => W.sum_cut hu hun (W.lo s).isLt.le s, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro Q
    refine sum_nonneg fun s hs => sum_nonneg fun c _ => mul_nonneg ?_
      (add_nonneg (W.rise_nonneg _ (mem_range.1 hs)) (W.rise_nonneg _ (mem_range.1 hs)))
    split_ifs
    exacts [abs_nonneg _, le_rfl]
  · intro Q
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact sum_nonneg fun c _ => add_nonneg (tent_nonneg _ _ _) (tent_nonneg _ _ _)
    · exact sum_nonneg fun s _ => sum_nonneg fun c _ => abs_nonneg _
    · exact sum_nonneg fun s hs => sum_nonneg fun c _ =>
        mul_nonneg (abs_nonneg _) (W.rise_nonneg _ (mem_range.1 hs))
  · refine (W.sum_shiftCost_le hu hun hM).trans (le_of_eq ?_)
    rw [← hun]; ring
  · refine (W.sum_edgeCost_le hu hun).trans (le_of_eq ?_)
    rw [← hun]; ring
  · intro Q
    refine (W.cell_size_le (N := N) hu hu1 hM huM Q).trans (le_of_eq ?_)
    rw [hu']; field_simp
  intro K φ C η hC hη hφ hφ' Q γ α β hα hβ happ p q
  have key : ∀ x y : ℝ, |u * x - y| ≤ 3 → |x / n - y / N| ≤ 3 / N := by
    intro x y h
    have e : x / n - y / N = (u * x - y) / N := by rw [hu']; field_simp
    rw [e, abs_div, abs_of_pos hN']
    exact div_le_div_of_nonneg_right h hN'.le
  exact W.cell_estimate hu hu1 hM huM hC hη (hφ p) (hφ q) (hφ' p) (hφ' q) (hα p) (hβ p) (hα q)
    (hβ q) fun c hc s hs h1 h2 =>
      ⟨happ c hc s hs (key _ _ h1) (key _ _ h2) p, happ c hc s hs (key _ _ h1) (key _ _ h2) q⟩

end PseudolineNOver3LowerBou.WiringDiagram
