/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-! # A bounded scale at which Lipschitz maps are nearly affine on most cells -/

public section

namespace PseudolineNOver3LowerBou

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

private noncomputable def corner (N : ℕ) (Q : ℕ × ℕ) : ℝ × ℝ := ((Q.1 : ℝ) / N, (Q.2 : ℝ) / N)

private def cell (N : ℕ) (Q : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Set.Ico ((Q.1 : ℝ) / N) ((Q.1 + 1 : ℝ) / N) ×ˢ Set.Ico ((Q.2 : ℝ) / N) ((Q.2 + 1 : ℝ) / N)

private theorem volume_cell {N : ℕ} (Q : ℕ × ℕ) :
    volume (cell N Q) = ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
  rw [cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by rw [← sub_div]; simp)]
  congr 1
  ring

private theorem cell_index {N : ℕ} (hN : 0 < N) {a b : ℕ} {x : ℝ}
    (h : x ∈ Set.Ico ((a : ℝ) / N) ((a + 1 : ℝ) / N))
    (h' : x ∈ Set.Ico ((b : ℝ) / N) ((b + 1 : ℝ) / N)) : a = b := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := (div_le_iff₀ hN').1 h.1
  have h2 := (lt_div_iff₀ hN').1 h.2
  have h3 := (div_le_iff₀ hN').1 h'.1
  have h4 := (lt_div_iff₀ hN').1 h'.2
  have h5 : a < b + 1 := by exact_mod_cast h1.trans_lt h4
  have h6 : b < a + 1 := by exact_mod_cast h3.trans_lt h2
  omega

private theorem cell_disjoint {N : ℕ} (hN : 0 < N) {Q R : ℕ × ℕ} (h : Q ≠ R) :
    Disjoint (cell N Q) (cell N R) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  exact h (Prod.ext (cell_index hN hz.1 hz'.1) (cell_index hN hz.2 hz'.2))

private theorem norm_sub_corner {N : ℕ} {Q : ℕ × ℕ} {z : ℝ × ℝ} (hz : z ∈ cell N Q) :
    ‖z - corner N Q‖ ≤ 1 / N := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  rw [add_div] at h2 h4
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs, abs_le]
    change -(1 / (N : ℝ)) ≤ z.1 - Q.1 / N ∧ z.1 - Q.1 / N ≤ 1 / N
    constructor <;> linarith
  · rw [Real.norm_eq_abs, abs_le]
    change -(1 / (N : ℝ)) ≤ z.2 - Q.2 / N ∧ z.2 - Q.2 / N ≤ 1 / N
    constructor <;> linarith

private def GoodAt {K : ℕ} (F : ℝ × ℝ → Fin K → ℝ) (C ε : ℝ) (N : ℕ) : Prop :=
  0 < N ∧ ∃ bad ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
    (bad.card : ℝ) ≤ ε * (N : ℝ) ^ 2 ∧
    ∀ Q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), Q ∉ bad →
      ∃ (γ : Fin K → ℝ) (A : ℝ × ℝ →L[ℝ] (Fin K → ℝ)), ‖A‖ ≤ C ∧
        ∀ z : ℝ × ℝ, ‖z - corner N Q‖ ≤ 3 / N → ‖F z - γ - A z‖ ≤ ε / N

private theorem exists_goodAt {K : ℕ} {C : ℝ≥0} {F : ℝ × ℝ → Fin K → ℝ} (hF : LipschitzWith C F)
    {ε : ℝ} (hε : 0 < ε) : ∃ N, GoodAt F C ε N := by
  classical
  let G : ℕ → Set (ℝ × ℝ) := fun m => {z | ∀ y, ‖y - z‖ < 1 / ((m : ℝ) + 1) →
    ‖F y - F z - fderiv ℝ F z (y - z)‖ ≤ ε / 4 * ‖y - z‖}
  have hmono : Monotone G := by
    intro m k hmk z hz y hy
    refine hz y (hy.trans_le ?_)
    have : (m : ℝ) ≤ k := by exact_mod_cast hmk
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hdiff : ∀ z, DifferentiableAt ℝ F z → z ∈ ⋃ m, G m := by
    intro z hz
    have h := (hasFDerivAt_iff_isLittleO.1 hz.hasFDerivAt).def (show 0 < ε / 4 by positivity)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    refine Set.mem_iUnion.2 ⟨m, fun y hy => hball ?_⟩
    rw [dist_eq_norm]
    exact hy.trans hm
  set U : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 2 ×ˢ Set.Ico (0 : ℝ) 2 with hU
  have hUv : volume U = 4 := by
    rw [hU, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    norm_num
  let ν : Measure (ℝ × ℝ) := volume.restrict U
  have hν : ν Set.univ = 4 := by rw [Measure.restrict_apply_univ, hUv]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hae : ∀ᵐ z ∂ν, z ∈ ⋃ m, G m :=
    ae_restrict_of_ae (hF.ae_differentiableAt.mono hdiff)
  have hfull : ν (⋃ m, G m) = 4 := by
    rw [← hν]
    exact measure_congr (Filter.eventuallyEqSet_univ.2 hae)
  have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hfull] at ht
  have hlt : ENNReal.ofReal (4 - ε) < 4 := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
  obtain ⟨m, hm⟩ := (ht.eventually (lt_mem_nhds hlt)).exists
  have hm : ENNReal.ofReal (4 - ε) < ν (G m) := hm
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * ((m : ℝ) + 1))
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN1 : 0 < N := by exact_mod_cast hN0
  have hNm : 4 / (N : ℝ) < 1 / ((m : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hN0 (by positivity)]; linarith
  let grid := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  let bad := grid.filter fun Q => Disjoint (cell N Q) (G m)
  refine ⟨N, hN1, bad, Finset.filter_subset _ _, ?_, ?_⟩
  · have hcellU : ∀ Q ∈ grid, cell N Q ⊆ U := by
      intro Q hQ
      have hQ := Finset.mem_product.1 hQ
      have key : ∀ a : ℕ, a ∈ Finset.range (N + 1) →
          Set.Ico ((a : ℝ) / N) ((a + 1 : ℝ) / N) ⊆ Set.Ico 0 2 := by
        intro a ha x hx
        refine ⟨le_trans (by positivity) hx.1, hx.2.trans_le ?_⟩
        rw [div_le_iff₀ hN0]
        have h1 : (a : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        linarith
      exact Set.prod_mono (key _ hQ.1) (key _ hQ.2)
    have hmeas : ∀ Q, MeasurableSet (cell N Q) := fun Q => measurableSet_Ico.prod measurableSet_Ico
    have h1 : ν (⋃ Q ∈ bad, cell N Q) = ENNReal.ofReal (bad.card * (1 / (N : ℝ) ^ 2)) := by
      rw [measure_biUnion_finset (fun Q _ R _ h => cell_disjoint hN1 h) fun Q _ => hmeas Q]
      have : ∀ Q ∈ bad, ν (cell N Q) = ENNReal.ofReal (1 / (N : ℝ) ^ 2) := fun Q hQ => by
        rw [Measure.restrict_eq_self _ (hcellU Q (Finset.mem_filter.1 hQ).1), volume_cell]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    have hd : Disjoint (G m) (⋃ Q ∈ bad, cell N Q) := by
      simp only [Set.disjoint_iUnion_right]
      exact fun Q hQ => (Finset.mem_filter.1 hQ).2.symm
    have h2 : ν (G m) + ν (⋃ Q ∈ bad, cell N Q) ≤ 4 := by
      rw [← measure_union hd (Finset.measurableSet_biUnion _ fun Q _ => hmeas Q), ← hν]
      exact measure_mono (Set.subset_univ _)
    have h3 : ENNReal.ofReal (4 - ε + bad.card * (1 / (N : ℝ) ^ 2)) ≤ ENNReal.ofReal 4 := by
      refine ENNReal.ofReal_add_le.trans ?_
      rw [← h1]
      refine (add_le_add_left hm.le _).trans (h2.trans (le_of_eq ?_))
      norm_num
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h3
    have h5 : (bad.card : ℝ) / (N : ℝ) ^ 2 ≤ ε := by
      rw [div_eq_mul_one_div]; linarith
    exact (div_le_iff₀ (by positivity)).1 h5
  · intro Q hQ hQb
    have hnd : ¬ Disjoint (cell N Q) (G m) := fun h => hQb (Finset.mem_filter.2 ⟨hQ, h⟩)
    obtain ⟨z, hz, hzG⟩ := Set.not_disjoint_iff.1 hnd
    refine ⟨F z - fderiv ℝ F z z, fderiv ℝ F z, norm_fderiv_le_of_lipschitz ℝ hF, ?_⟩
    intro y hy
    have h1 : ‖y - z‖ ≤ 4 / N := by
      have e : y - z = (y - corner N Q) - (z - corner N Q) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add hy (norm_sub_corner hz)).trans (le_of_eq ?_))
      ring
    have h2 := hzG y (h1.trans_lt hNm)
    have e : F y - (F z - fderiv ℝ F z z) - fderiv ℝ F z y
        = F y - F z - fderiv ℝ F z (y - z) := by rw [map_sub]; abel
    rw [e]
    refine h2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_))
    ring

private theorem GoodAt.of_close {K : ℕ} {F G : ℝ × ℝ → Fin K → ℝ} {C ε : ℝ} {N : ℕ} (v : Fin K → ℝ)
    (h : GoodAt G C (ε / 2) N) (hε : 0 < ε)
    (hc : ∀ z : ℝ × ℝ, ‖z‖ ≤ 4 → ‖F z - v - G z‖ ≤ ε / 2 / N) : GoodAt F C ε N := by
  obtain ⟨hN, bad, hb, hcard, hgood⟩ := h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨hN, bad, hb, hcard.trans ?_, fun Q hQ hQb => ?_⟩
  · have : 0 ≤ (N : ℝ) ^ 2 := by positivity
    nlinarith
  · obtain ⟨γ, A, hA, hz⟩ := hgood Q hQ hQb
    refine ⟨v + γ, A, hA, fun z hzz => ?_⟩
    have h1 : ‖corner N Q‖ ≤ 1 := by
      have hQ := Finset.mem_product.1 hQ
      have key : ∀ a : ℕ, a ∈ Finset.range (N + 1) → ‖(a : ℝ) / N‖ ≤ 1 := by
        intro a ha
        rw [Real.norm_of_nonneg (by positivity), div_le_one hN0]
        exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      exact max_le (key _ hQ.1) (key _ hQ.2)
    have h2 : (3 : ℝ) / N ≤ 3 := by
      rw [div_le_iff₀ hN0]
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have h3 : ‖z‖ ≤ 4 := by
      have e : z = (z - corner N Q) + corner N Q := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    have e : F z - (v + γ) - A z = (F z - v - G z) + (G z - γ - A z) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (hc z h3) (hz z hzz)).trans (le_of_eq ?_))
    ring

private theorem exists_scale (K : ℕ) (C : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ F : ℝ × ℝ → Fin K → ℝ, LipschitzWith C F → ∃ N ≤ N₀, GoodAt F C ε N := by
  by_contra hcon
  push Not at hcon
  choose F hF hbad using hcon
  let H : ℕ → ℝ × ℝ → Fin K → ℝ := fun j z => F j z - F j 0
  let s : Set (ℝ × ℝ → Fin K → ℝ) :=
    (Set.univ.pi fun z => Metric.closedBall 0 (C * ‖z‖)) ∩ {f | ∀ x y, dist (f x) (f y) ≤ C * dist x y}
  have hs : IsCompact s := by
    refine (isCompact_univ_pi fun z => isCompact_closedBall _ _).inter_right ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const
  have hH : ∀ j, H j ∈ s := by
    intro j
    refine ⟨fun z _ => ?_, fun x y => ?_⟩
    · rw [mem_closedBall_zero_iff]
      have := (hF j).dist_le_mul z 0
      rwa [dist_eq_norm, dist_zero_right] at this
    · have := (hF j).dist_le_mul x y
      simpa [H, dist_eq_norm] using this
  obtain ⟨G, hG, hlim⟩ := hs.ultrafilter_le_nhds' ((hyperfilter ℕ).map H)
    (Ultrafilter.mem_map.2 (Filter.Eventually.of_forall hH))
  have hlim : Tendsto H (hyperfilter ℕ) (𝓝 G) := hlim
  have hpt : ∀ z, Tendsto (fun j => H j z) (hyperfilter ℕ) (𝓝 (G z)) := fun z =>
    (tendsto_pi_nhds.1 hlim) z
  have hGL : LipschitzWith C G := LipschitzWith.of_dist_le_mul hG.2
  obtain ⟨N, hN⟩ := exists_goodAt hGL (half_pos hε)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN.1
  have hC0 : (0 : ℝ) ≤ C := C.coe_nonneg
  set r : ℝ := ε / (6 * N * (C + 1)) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨t, -, htf, hcov⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 4).finite_cover_balls hr0
  have hev : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∀ x ∈ t, dist (H j x) (G x) < ε / (6 * N) := by
    rw [htf.eventually_all]
    exact fun x _ => (hpt x).eventually (Metric.ball_mem_nhds _ (by positivity))
  have hge : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), N ≤ j :=
    (Nat.hyperfilter_le_atTop) (eventually_ge_atTop N)
  obtain ⟨j, hj, hNj⟩ := (hev.and hge).exists
  refine hbad j N hNj (hN.of_close (F j 0) hε fun z hz => ?_)
  obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hz))
  have hzx : dist z x < r := hzx
  have a1 := (hH j).2 z x
  have a2 := hj x hx
  have a3 := hG.2 x z
  rw [dist_comm x z] at a3
  have a4 : C * dist z x ≤ ε / (6 * N) := by
    calc C * dist z x ≤ (C + 1) * r := by
          apply mul_le_mul _ hzx.le dist_nonneg (by linarith)
          linarith
      _ = ε / (6 * N) := by rw [hr]; field_simp
  change ‖H j z - G z‖ ≤ _
  rw [← dist_eq_norm]
  have b := dist_triangle4 (H j z) (H j x) (G x) (G z)
  have e : ε / 2 / (N : ℝ) = 3 * (ε / (6 * N)) := by field_simp; norm_num
  rw [e]
  linarith

/-- For given `K`, `C` and `ε` there is a bound `N₀` such that every `C`-Lipschitz map from the
plane to `ℝ^K` is within `ε / N` of an affine map near all but `ε N ^ 2` of the points of the
`1 / N` grid in the unit square, for some `N ≤ N₀`. -/
theorem exists_affine_scale (K : ℕ) (C : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ F : ℝ × ℝ → Fin K → ℝ, LipschitzWith C F → ∃ N ≤ N₀, 0 < N ∧
      ∃ bad ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (bad.card : ℝ) ≤ ε * (N : ℝ) ^ 2 ∧
        ∀ Q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), Q ∉ bad →
          ∃ γ α β : Fin K → ℝ, (∀ p, |α p| ≤ C) ∧ (∀ p, |β p| ≤ C) ∧
            ∀ x y : ℝ, |x - Q.1 / N| ≤ 3 / N → |y - Q.2 / N| ≤ 3 / N →
              ∀ p, |F (x, y) p - (γ p + α p * x + β p * y)| ≤ ε / N := by
  obtain ⟨N₀, h⟩ := exists_scale K C hε
  refine ⟨N₀, fun F hF => ?_⟩
  obtain ⟨N, hN, hN1, bad, hb, hcard, hgood⟩ := h F hF
  refine ⟨N, hN, hN1, bad, hb, hcard, fun Q hQ hQb => ?_⟩
  obtain ⟨γ, A, hA, hz⟩ := hgood Q hQ hQb
  have hcoef : ∀ e : ℝ × ℝ, ‖e‖ ≤ 1 → ∀ p, |A e p| ≤ C := fun e he p => by
    have h1 := A.le_opNorm e
    have h2 := norm_le_pi_norm (A e) p
    rw [Real.norm_eq_abs] at h2
    have h3 : ‖A‖ * ‖e‖ ≤ C * 1 := mul_le_mul hA he (norm_nonneg _) C.coe_nonneg
    linarith
  refine ⟨γ, A (1, 0), A (0, 1), hcoef _ (by simp [Prod.norm_def]),
    hcoef _ (by simp [Prod.norm_def]), fun x y hx hy p => ?_⟩
  have h1 := hz (x, y) (max_le hx hy)
  have h2 := (norm_le_pi_norm _ p).trans h1
  have e : A (x, y) = x • A (1, 0) + y • A (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; simp
  rw [e, Real.norm_eq_abs] at h2
  refine le_trans (le_of_eq ?_) h2
  congr 1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end PseudolineNOver3LowerBou
