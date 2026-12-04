/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Obstacle

/-- The scalar factor in the source capped penalty. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar (epsilon s : ℝ) : ℝ :=
  - min (max (-s) 0 / epsilon) 1

private theorem cappedPenaltyScalar_eq_left {epsilon s : ℝ} (he : 0 < epsilon)
    (hs : s ≤ -epsilon) : PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s = -1 := by
  have hneg : 0 ≤ -s := by linarith
  have hratio : 1 ≤ -s / epsilon := by
    apply (le_div_iff₀ he).2
    linarith
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar
  rw [max_eq_left hneg, min_eq_right hratio]

private theorem cappedPenaltyScalar_eq_middle {epsilon s : ℝ} (he : 0 < epsilon)
    (hs₀ : -epsilon ≤ s) (hs₁ : s ≤ 0) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s = s / epsilon := by
  have hneg : 0 ≤ -s := by linarith
  have hratio : -s / epsilon ≤ 1 := by
    apply (div_le_iff₀ he).2
    linarith
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar
  rw [max_eq_left hneg, min_eq_left hratio]
  ring

private theorem cappedPenaltyScalar_eq_right {epsilon s : ℝ} (_he : 0 < epsilon)
    (hs : 0 ≤ s) : PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s = 0 := by
  have hmax : max (-s) 0 = 0 := max_eq_right (by linarith)
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar
  rw [hmax]
  norm_num

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar_bounds {epsilon s : ℝ} (he : 0 < epsilon) :
    -1 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s ∧ PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s ≤ 0 := by
  rcases le_total s (-epsilon) with hs | hs
  · rw [Wiener.Resolutivity.Obstacle.cappedPenaltyScalar_eq_left he hs]
    norm_num
  · by_cases hs' : s ≤ 0
    · rw [Wiener.Resolutivity.Obstacle.cappedPenaltyScalar_eq_middle he (by linarith) hs']
      constructor
      · apply (le_div_iff₀ he).2
        linarith
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) he.le
    · rw [Wiener.Resolutivity.Obstacle.cappedPenaltyScalar_eq_right he (le_of_not_ge hs')]
      norm_num

private theorem cappedPenaltyScalar_eq_clamp {epsilon s : ℝ} (he : 0 < epsilon) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s = max (-1) (min (s / epsilon) 0) := by
  rcases le_total s (-epsilon) with hs | hs
  · rw [cappedPenaltyScalar_eq_left he hs]
    have hratio : s / epsilon ≤ -1 := by
      apply (div_le_iff₀ he).2
      linarith
    rw [min_eq_left (le_trans hratio (by norm_num)), max_eq_left hratio]
  · by_cases hs' : s ≤ 0
    · rw [cappedPenaltyScalar_eq_middle he (by linarith) hs']
      have hlow : -1 ≤ s / epsilon := by
        apply (le_div_iff₀ he).2
        linarith
      have hupp : s / epsilon ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs' he.le
      rw [min_eq_left hupp, max_eq_right hlow]
    · rw [cappedPenaltyScalar_eq_right he (le_of_not_ge hs')]
      have hratio : 0 ≤ s / epsilon := div_nonneg (le_of_not_ge hs') he.le
      rw [min_eq_right hratio]
      norm_num

private theorem abs_max_const_sub_le (c x y : ℝ) :
    |max c x - max c y| ≤ |x - y| := by
  simpa only [max_comm] using abs_max_sub_max_le_abs x y c

private theorem abs_min_const_sub_le (c x y : ℝ) :
    |min x c - min y c| ≤ |x - y| := by
  have h : LipschitzWith 1 (fun z : ℝ => min z c) := LipschitzWith.id.min_const c
  simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul] using h.norm_sub_le x y

private theorem cappedPenaltyScalar_lipschitz_bound {epsilon s t : ℝ} (he : 0 < epsilon) :
    |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s - PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon t| ≤
      (1 / epsilon) * |s - t| := by
  rw [cappedPenaltyScalar_eq_clamp he, cappedPenaltyScalar_eq_clamp he]
  calc
    |max (-1) (min (s / epsilon) 0) - max (-1) (min (t / epsilon) 0)| ≤
        |min (s / epsilon) 0 - min (t / epsilon) 0| :=
      abs_max_const_sub_le _ _ _
    _ ≤ |s / epsilon - t / epsilon| := abs_min_const_sub_le _ _ _
    _ = (1 / epsilon) * |s - t| := by
      have hdiv : s / epsilon - t / epsilon = (s - t) / epsilon := by
        field_simp [ne_of_gt he]
      rw [hdiv, abs_div, abs_of_pos he]
      ring

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_cappedPenaltyScalar (epsilon : ℝ) (he : 0 < epsilon) :
    Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon) := by
  have hEq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon =
      fun s => max (-1) (min (s / epsilon) 0) := by
    funext s
    exact Wiener.Resolutivity.Obstacle.cappedPenaltyScalar_eq_clamp he
  rw [hEq]
  fun_prop

/-- The full scalar part of the capped-penalty calculation. -/
private theorem cappedPenaltyScalar_properties (epsilon : ℝ) (he : 0 < epsilon) :
    Measurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon) ∧
      Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon) ∧
      Monotone (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon) ∧
      (∀ s, -1 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s ∧
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s ≤ 0) ∧
      (∀ s t, |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s - PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon t| ≤
        (1 / epsilon) * |s - t|) := by
  refine ⟨(PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_cappedPenaltyScalar epsilon he).measurable,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_cappedPenaltyScalar epsilon he, ?_, ?_, ?_⟩
  · intro s t hst
    unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar
    apply neg_le_neg_iff.mpr
    apply min_le_min
    · exact div_le_div_of_nonneg_right
        (max_le_max (neg_le_neg hst) le_rfl) he.le
    · exact le_rfl
  · intro s
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar_bounds he
  · intro s t
    exact cappedPenaltyScalar_lipschitz_bound he

/-- Multiplication by the nonnegative source coefficient gives the capped
penalty at a fixed space-time point. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt (epsilon h s : ℝ) : ℝ :=
  h * PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt_bounds {epsilon h s : ℝ} (he : 0 < epsilon)
    (hh : 0 ≤ h) : -h ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt epsilon h s ∧
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt epsilon h s ≤ 0 := by
  obtain ⟨hl, hu⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar_bounds he
  constructor
  · unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left hl hh
  · unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt
    exact mul_nonpos_of_nonneg_of_nonpos hh hu

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt_monotone {epsilon h : ℝ} (he : 0 < epsilon)
    (hh : 0 ≤ h) : Monotone (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt epsilon h) := by
  intro s t hst
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt]
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar
  apply mul_le_mul_of_nonneg_left _ hh
  rw [neg_le_neg_iff]
  have hm : min (max (-t) 0 / epsilon) 1 ≤ min (max (-s) 0 / epsilon) 1 := by
    apply min_le_min
    · have hneg : -t ≤ -s := neg_le_neg hst
      have hmax : max (-t) 0 ≤ max (-s) 0 := max_le_max hneg le_rfl
      exact div_le_div_of_nonneg_right hmax he.le
    · exact le_rfl
  exact hm

private theorem cappedPenaltyAt_lipschitz_bound {epsilon h s t : ℝ} (he : 0 < epsilon)
    (hh : 0 ≤ h) :
    |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt epsilon h s - PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt epsilon h t| ≤
      (h / epsilon) * |s - t| := by
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt
  rw [← mul_sub, abs_mul, abs_of_nonneg hh]
  calc
    h * |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s - PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon t| ≤
        h * ((1 / epsilon) * |s - t|) :=
      mul_le_mul_of_nonneg_left (cappedPenaltyScalar_lipschitz_bound he) hh
    _ = h / epsilon * |s - t| := by ring

/-- The source capped penalty with a fixed measurable coefficient. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta {α : Type*} (epsilon : ℝ)
    (h : α → ℝ) (x : α) (s : ℝ) : ℝ :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt epsilon (h x) s

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source {α : Type*} (epsilon : ℝ) (h : α → ℝ)
    (x : α) (s : ℝ) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s =
      -h x * min (max (-s) 0 / epsilon) 1 := by
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar
  ring

/-- Measurability and the pointwise scalar properties of the capped penalty.
This coefficient-parametric form applies to any nonnegative residual coefficient. -/
private theorem cappedPenaltyBeta_properties {α : Type*} [MeasurableSpace α]
    (epsilon : ℝ) (he : 0 < epsilon) (h : α → ℝ)
    (hhmeas : Measurable h) (hh : ∀ x, 0 ≤ h x) :
    (∀ x s, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s =
        -h x * min (max (-s) 0 / epsilon) 1) ∧
      Measurable (fun z : α × ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h z.1 z.2) ∧
      (∀ x, Monotone (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x)) ∧
      (∀ x s, -h x ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s ∧
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s ≤ 0) ∧
      (∀ x s t, |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x t| ≤ (h x / epsilon) * |s - t|) := by
  have hcoef : Measurable (fun z : α × ℝ => h z.1) := hhmeas.comp measurable_fst
  have hscalar : Measurable (fun z : α × ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon z.2) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_cappedPenaltyScalar epsilon he).measurable.comp measurable_snd
  have hjoint : Measurable (fun z : α × ℝ =>
      h z.1 * PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon z.2) := hcoef.mul hscalar
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source epsilon h
  · simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt] using hjoint
  · intro x
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt_monotone he (hh x)
  · intro x s
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt_bounds he (hh x)
  · intro x s t
    exact cappedPenaltyAt_lipschitz_bound he (hh x)

/-- The capped penalty for the measurable nonnegative residual coefficient. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenalty_step1_properties {α : Type*} [MeasurableSpace α]
    (epsilon : ℝ) (he : 0 < epsilon) (h : α → ℝ)
    (hhmeas : Measurable h) (hh : ∀ x, 0 ≤ h x) :
    (Measurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon) ∧
      Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon) ∧
      Monotone (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon) ∧
      (∀ s, -1 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s ∧
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s ≤ 0) ∧
      (∀ s t, |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s - PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon t| ≤
        (1 / epsilon) * |s - t|)) ∧
    ((∀ x s, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s =
        -h x * min (max (-s) 0 / epsilon) 1) ∧
      Measurable (fun z : α × ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h z.1 z.2) ∧
      (∀ x, Monotone (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x)) ∧
      (∀ x s, -h x ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s ∧
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s ≤ 0) ∧
      (∀ x s t, |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x t| ≤ (h x / epsilon) * |s - t|)) := by
  exact ⟨Wiener.Resolutivity.Obstacle.cappedPenaltyScalar_properties epsilon he,
    Wiener.Resolutivity.Obstacle.cappedPenaltyBeta_properties epsilon he h hhmeas hh⟩

/-- The capped penalty for the residual associated with the source data. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cappedPenalty_step1 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ h : PParabolic.Space n × ℝ → ℝ,
      Measurable h ∧ (∀ y, 0 ≤ h y) ∧
      (∀ᵐ y ∂(volume.restrict d.Q), h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        (Measurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon) ∧
          Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon) ∧
          Monotone (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon) ∧
          (∀ s, -1 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s ∧ PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s ≤ 0) ∧
          (∀ s t, |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon s - PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon t| ≤
            (1 / epsilon) * |s - t|)) ∧
        ((∀ y s, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y s =
            -h y * min (max (-s) 0 / epsilon) 1) ∧
          Measurable (fun z : (PParabolic.Space n × ℝ) × ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h z.1 z.2) ∧
          (∀ y, Monotone (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y)) ∧
          (∀ y s, -h y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y s ∧
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y s ≤ 0) ∧
          (∀ y s t, |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y s -
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y t| ≤ (h y / epsilon) * |s - t|)) := by
  have hR := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_aestronglyMeasurable d
  let r : PParabolic.Space n × ℝ → ℝ := hR.mk (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d)
  have hr : Measurable r := hR.measurable_mk
  have hRae : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d =ᵐ[volume.restrict d.Q] r := hR.ae_eq_mk
  let h : PParabolic.Space n × ℝ → ℝ := fun y => max (r y) 0
  have hm : Measurable h := hr.max measurable_const
  have hn : ∀ y, 0 ≤ h y := fun y => le_max_right _ _
  have heq : ∀ᵐ y ∂(volume.restrict d.Q), h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 := by
    filter_upwards [hRae] with y hy
    change max (r y) 0 = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0
    rw [hy]
  refine ⟨h, hm, hn, heq, ?_⟩
  intro epsilon he
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenalty_step1_properties epsilon he h hm hn

end Wiener.Resolutivity.Obstacle
end
