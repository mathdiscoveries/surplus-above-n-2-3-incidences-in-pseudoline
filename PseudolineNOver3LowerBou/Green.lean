/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PseudolineNOver3LowerBou.Order
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A discrete Green formula on the grid of positions and times -/

public section

namespace PseudolineNOver3LowerBou

open Finset

/-- Half the cross product of the two diagonals of the grid square with lower corner `(c, s)`,
mapped to the plane by `(E, G)`. -/
@[expose] noncomputable def quad (E G : ℕ → ℕ → ℝ) (c s : ℕ) : ℝ :=
  ((E (c + 1) (s + 1) - E c s) * (G c (s + 1) - G (c + 1) s)
    - (E c (s + 1) - E (c + 1) s) * (G (c + 1) (s + 1) - G c s)) / 2

private noncomputable def horiz (E G : ℕ → ℕ → ℝ) (c s : ℕ) : ℝ :=
  (E c s + E (c + 1) s) / 2 * (G (c + 1) s - G c s)

private noncomputable def vert (E G : ℕ → ℕ → ℝ) (c s : ℕ) : ℝ :=
  (E c s + E c (s + 1)) / 2 * (G c (s + 1) - G c s)

private theorem quad_eq (E G : ℕ → ℕ → ℝ) (c s : ℕ) :
    quad E G c s = horiz E G c s + vert E G (c + 1) s - horiz E G c (s + 1) - vert E G c s := by
  unfold quad horiz vert; ring

/-- The square is small when the two horizontal steps are at most `A` and the two vertical steps
are at most `A * a` and `A * b`. -/
theorem abs_quad_le {E G : ℕ → ℕ → ℝ} {c s : ℕ} {A a b : ℝ}
    (hE : ∀ t, |E (c + 1) t - E c t| ≤ A) (hG : ∀ t, |G (c + 1) t - G c t| ≤ A)
    (hEa : |E c (s + 1) - E c s| ≤ A * a) (hEb : |E (c + 1) (s + 1) - E (c + 1) s| ≤ A * b)
    (hGa : |G c (s + 1) - G c s| ≤ A * a) (hGb : |G (c + 1) (s + 1) - G (c + 1) s| ≤ A * b) :
    |quad E G c s| ≤ A ^ 2 * (a + b) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hE s)
  have key : ∀ {x y u v : ℝ}, |x| ≤ u → |y| ≤ v → 0 ≤ u → |x * y| ≤ u * v := by
    intro x y u v hx hy hu
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hu
  have e : quad E G c s = ((E (c + 1) s - E c s) * (G c (s + 1) - G c s)
      - (E c (s + 1) - E c s) * (G (c + 1) s - G c s)
      + (E (c + 1) (s + 1) - E c (s + 1)) * (G (c + 1) (s + 1) - G (c + 1) s)
      - (E (c + 1) (s + 1) - E (c + 1) s) * (G (c + 1) (s + 1) - G c (s + 1))) / 2 := by
    unfold quad; ring
  have h1 := abs_le.1 (key (hE s) hGa hA)
  have h2 := abs_le.1 (key (hG s) hEa hA)
  have h3 := abs_le.1 (key (hE (s + 1)) hGb hA)
  have h4 := abs_le.1 (key (hG (s + 1)) hEb hA)
  rw [e, abs_le]
  constructor <;> nlinarith

/-- Summation by parts with a cutoff `χ`. -/
theorem abs_sum_cutoff_quad_le (χ E G : ℕ → ℕ → ℝ) (Y : ℕ → ℕ → ℝ) (n m : ℕ) {η A : ℝ}
    (hη : 0 ≤ η) (hχ : ∀ c s, 0 ≤ χ c s)
    (hG : ∀ c < n, ∀ s, |G (c + 1) s - G c s| ≤ A)
    (hG' : ∀ c ≤ n, ∀ s < m, |G c (s + 1) - G c s| ≤ A * (Y c (s + 1) - Y c s))
    (h0 : ∀ s, G 0 (s + 1) = G 0 s) (hn : ∀ s < m, G n (s + 1) = G n s)
    (hE : ∀ c < n, ∀ s ≤ m, χ c s ≠ 0 → |E c s| ≤ η ∧ |E (c + 1) s| ≤ η)
    (hE' : ∀ c < n, ∀ s < m, χ c s ≠ 0 → |E c (s + 1)| ≤ η ∧ |E (c + 1) (s + 1)| ≤ η)
    (hE'' : ∀ c < n, ∀ s < m, χ (c + 1) s ≠ 0 →
      |E (c + 1) s| ≤ η ∧ |E (c + 1) (s + 1)| ≤ η) :
    |∑ s ∈ range m, ∑ c ∈ range n, χ c s * quad E G c s|
      ≤ η * A * (∑ c ∈ range n, (χ c 0 + χ c m)
        + ∑ s ∈ range m, ∑ c ∈ range n, |χ c (s + 1) - χ c s|
        + ∑ s ∈ range m, ∑ c ∈ range n,
            |χ (c + 1) s - χ c s| * (Y (c + 1) (s + 1) - Y (c + 1) s)) := by
  have hh : ∀ c < n, ∀ s, |E c s| ≤ η ∧ |E (c + 1) s| ≤ η → |horiz E G c s| ≤ η * A := by
    intro c hc s h
    rw [horiz, abs_mul]
    refine mul_le_mul ?_ (hG c hc s) (abs_nonneg _) hη
    have h1 := abs_le.1 h.1
    have h2 := abs_le.1 h.2
    rw [abs_le]; constructor <;> linarith
  have hv : ∀ c < n, ∀ s < m, |E (c + 1) s| ≤ η ∧ |E (c + 1) (s + 1)| ≤ η →
      |vert E G (c + 1) s| ≤ η * (A * (Y (c + 1) (s + 1) - Y (c + 1) s)) := by
    intro c hc s hs h
    rw [vert, abs_mul]
    refine mul_le_mul ?_ (hG' (c + 1) hc s hs) (abs_nonneg _) hη
    have h1 := abs_le.1 h.1
    have h2 := abs_le.1 h.2
    rw [abs_le]; constructor <;> linarith
  have e : ∑ s ∈ range m, ∑ c ∈ range n, χ c s * quad E G c s
      = ∑ c ∈ range n, (χ c 0 * horiz E G c 0 - χ c m * horiz E G c m)
        + ∑ s ∈ range m, ∑ c ∈ range n, (χ c (s + 1) - χ c s) * horiz E G c (s + 1)
        - ∑ s ∈ range m, ∑ c ∈ range n, (χ (c + 1) s - χ c s) * vert E G (c + 1) s := by
    have e1 : ∑ c ∈ range n, (χ c 0 * horiz E G c 0 - χ c m * horiz E G c m)
        = ∑ s ∈ range m, ∑ c ∈ range n,
          (χ c s * horiz E G c s - χ c (s + 1) * horiz E G c (s + 1)) := by
      rw [sum_comm]
      exact sum_congr rfl fun c _ => (sum_range_sub' (fun s => χ c s * horiz E G c s) m).symm
    have e2 : ∀ s ∈ range m, ∑ c ∈ range n,
        (χ (c + 1) s * vert E G (c + 1) s - χ c s * vert E G c s) = 0 := by
      intro s hs
      rw [sum_range_sub (fun c => χ c s * vert E G c s)]
      simp [vert, h0 s, hn s (mem_range.1 hs)]
    have e3 := sum_congr rfl e2
    rw [sum_const_zero] at e3
    rw [e1, ← sum_add_distrib, ← sum_sub_distrib, ← sub_eq_zero, ← sum_sub_distrib, ← e3]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [quad_eq]; ring
  have b1 : |∑ c ∈ range n, (χ c 0 * horiz E G c 0 - χ c m * horiz E G c m)|
      ≤ η * A * ∑ c ∈ range n, (χ c 0 + χ c m) := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
    have hc := mem_range.1 hc
    have key : ∀ s ≤ m, |χ c s * horiz E G c s| ≤ η * A * χ c s := by
      intro s hs
      rcases eq_or_ne (χ c s) 0 with h | h
      · simp [h]
      · rw [abs_mul, abs_of_nonneg (hχ c s), mul_comm]
        exact mul_le_mul_of_nonneg_right (hh c hc s (hE c hc s hs h)) (hχ c s)
    refine (abs_sub _ _).trans ?_
    rw [mul_add]
    exact add_le_add (key 0 (Nat.zero_le _)) (key m le_rfl)
  have b2 : |∑ s ∈ range m, ∑ c ∈ range n, (χ c (s + 1) - χ c s) * horiz E G c (s + 1)|
      ≤ η * A * ∑ s ∈ range m, ∑ c ∈ range n, |χ c (s + 1) - χ c s| := by
    simp only [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
    have hc := mem_range.1 hc
    have hs := mem_range.1 hs
    rw [abs_mul, mul_comm]
    rcases eq_or_ne (χ c s) 0 with h | h
    · rcases eq_or_ne (χ c (s + 1)) 0 with h' | h'
      · simp [h, h']
      · exact mul_le_mul_of_nonneg_right (hh c hc _ (hE c hc _ hs h')) (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_right (hh c hc _ (hE' c hc s hs h)) (abs_nonneg _)
  have b3 : |∑ s ∈ range m, ∑ c ∈ range n, (χ (c + 1) s - χ c s) * vert E G (c + 1) s|
      ≤ η * A * ∑ s ∈ range m, ∑ c ∈ range n,
            |χ (c + 1) s - χ c s| * (Y (c + 1) (s + 1) - Y (c + 1) s) := by
    simp only [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
    have hc := mem_range.1 hc
    have hs := mem_range.1 hs
    have fin : ∀ {v y : ℝ}, |v| ≤ η * (A * y) → |(χ (c + 1) s - χ c s) * v|
        ≤ η * A * (|χ (c + 1) s - χ c s| * y) := by
      intro v y h
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (le_of_eq (by ring))
    rcases eq_or_ne (χ c s) 0 with h | h
    · rcases eq_or_ne (χ (c + 1) s) 0 with h' | h'
      · simp [h, h']
      · exact fin (hv c hc s hs (hE'' c hc s hs h'))
    · exact fin (hv c hc s hs ⟨(hE c hc s hs.le h).2, (hE' c hc s hs h).2⟩)
  rw [e]
  have b1 := abs_le.1 b1
  have b2 := abs_le.1 b2
  have b3 := abs_le.1 b3
  rw [abs_le, mul_add, mul_add]
  constructor <;> linarith

namespace WiringDiagram

variable {n : ℕ} (W : WiringDiagram n)

/-- The signed sum of `φ i * ψ l` over the ordered pairs of wires at crossing `s`. -/
@[expose] noncomputable def pairing (φ ψ : Fin n → ℝ) (s : ℕ) : ℝ :=
  ∑ x ∈ (W.block s).offDiag, if x.1 < x.2 then φ x.1 * ψ x.2 else -(φ x.1 * ψ x.2)

private theorem sum_horiz (φ ψ : Fin n → ℝ) (s : ℕ) :
    ∑ c ∈ range n, horiz (W.below φ) (W.below ψ) c s
      = ∑ i, ∑ l, φ i * ψ l * ((if (W.pos s i : ℕ) < W.pos s l then 1 else 0)
          + (if (W.pos s i : ℕ) < W.pos s l + 1 then 1 else 0)) / 2 := by
  have h1 : ∀ c, horiz (W.below φ) (W.below ψ) c s
      = ∑ l, if (W.pos s l : ℕ) = c then
        ψ l * (W.below φ (W.pos s l) s + W.below φ (W.pos s l + 1) s) / 2 else 0 := by
    intro c
    rw [horiz, below_succ, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with h
    · rw [h]; ring
    · ring
  simp only [h1]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_range.2 (W.pos s l).isLt), below, below, ← sum_add_distrib, mul_sum,
    sum_div]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- The grid squares in one time step add up to the signed pair sum of the crossing. -/
theorem sum_quad (φ ψ : Fin n → ℝ) {s : ℕ} (hs : s < W.len) :
    ∑ c ∈ range n, quad (W.below φ) (W.below ψ) c s = W.pairing φ ψ s := by
  have e : ∑ c ∈ range n, quad (W.below φ) (W.below ψ) c s
      = ∑ c ∈ range n, horiz (W.below φ) (W.below ψ) c s
        - ∑ c ∈ range n, horiz (W.below φ) (W.below ψ) c (s + 1) := by
    have h := sum_range_sub (fun c => vert (W.below φ) (W.below ψ) c s) n
    have h0 : vert (W.below φ) (W.below ψ) 0 s = 0 := by simp [vert, below_zero]
    have hn : vert (W.below φ) (W.below ψ) n s = 0 := by simp [vert, below_top]
    rw [h0, hn, sub_zero] at h
    rw [← sum_sub_distrib, ← sub_eq_zero, ← sum_sub_distrib, ← h]
    refine sum_congr rfl fun c _ => ?_
    rw [quad_eq]; ring
  have hB : (W.block s).offDiag = ((univ : Finset (Fin n)) ×ˢ univ).filter
      fun x => (x.1 ∈ W.block s ∧ x.2 ∈ W.block s) ∧ x.1 ≠ x.2 := by
    ext x; simp [mem_offDiag, and_assoc]
  rw [e, sum_horiz, sum_horiz, pairing, hB, sum_filter, sum_product, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rcases lt_trichotomy i l with h | h | h
  · have h1 := W.order_step hs h
    have h2 : ∀ t, ((W.pos t i : ℕ) < W.pos t l + 1) ↔ (W.pos t i : ℕ) < W.pos t l := by
      intro t
      have := W.pos_ne t h.ne
      omega
    simp only [h2, h, ite_true, ne_eq, h.ne, not_false_eq_true, and_true]
    have h3 : (if i ∈ W.block s ∧ l ∈ W.block s then φ i * ψ l else 0)
        = φ i * ψ l * (if i ∈ W.block s ∧ l ∈ W.block s then 1 else 0) := by
      split_ifs <;> ring
    rw [h3, ← h1]; ring
  · subst h; simp
  · have h1 := W.order_step hs h
    have h2 : ∀ t, ((W.pos t i : ℕ) < W.pos t l + 1) ↔ (W.pos t i : ℕ) < W.pos t l := by
      intro t
      have := W.pos_ne t h.ne'
      omega
    have h4 : ∀ t, (if (W.pos t i : ℕ) < W.pos t l then 1 else 0 : ℝ)
        = 1 - if (W.pos t l : ℕ) < W.pos t i then 1 else 0 := by
      intro t
      rcases lt_or_gt_of_ne (W.pos_ne t h.ne') with g | g
      · simp [g, not_lt.2 g.le]
      · simp [g, not_lt.2 g.le]
    simp only [h2, not_lt.2 h.le, ite_false, ne_eq, h.ne', not_false_eq_true, and_true]
    have h3 : (if i ∈ W.block s ∧ l ∈ W.block s then -(φ i * ψ l) else 0)
        = -(φ i * ψ l) * (if l ∈ W.block s ∧ i ∈ W.block s then 1 else 0) := by
      by_cases g1 : i ∈ W.block s <;> by_cases g2 : l ∈ W.block s <;> simp [g1, g2]
    rw [h3, ← h1, h4 s, h4 (s + 1)]; ring

end WiringDiagram

end PseudolineNOver3LowerBou
