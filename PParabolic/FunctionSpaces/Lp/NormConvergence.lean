/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Basic limit rules for convergence in Lebesgue spaces and almost everywhere order. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace PParabolic.FunctionSpaces
/-- Almost everywhere upper bounds pass to a strong L² limit. -/
theorem ae_le_of_tendsto_L2_of_ae_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (f : ℕ → Lp ℝ 2 μ) (g : Lp ℝ 2 μ)
    (hfg : Tendsto f atTop (𝓝 g)) (w : α → EReal)
    (horder : ∀ m, ∀ᵐ x ∂μ, ((f m x : ℝ) : EReal) ≤ w x) :
    ∀ᵐ x ∂μ, ((g x : ℝ) : EReal) ≤ w x := by
  obtain ⟨ns, _hns, hlim⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  have horderSeq : ∀ᵐ x ∂μ, ∀ j, ((f (ns j) x : ℝ) : EReal) ≤ w x := by
    rw [ae_all_iff]
    intro j
    exact horder (ns j)
  filter_upwards [hlim, horderSeq] with x hxlim hxorder
  have hlimE : Tendsto (fun j => ((f (ns j) x : ℝ) : EReal)) atTop
      (𝓝 ((g x : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hxlim
  exact le_of_tendsto_of_tendsto' hlimE tendsto_const_nhds
    hxorder

/-- Almost everywhere lower bounds pass to a strong L² limit. -/
theorem ae_ge_of_tendsto_L2_of_ae_ge {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    (f : ℕ → Lp ℝ 2 μ) (g : Lp ℝ 2 μ)
    (hfg : Tendsto f atTop (𝓝 g)) (w : α → EReal)
    (horder : ∀ m, ∀ᵐ x ∂μ, w x ≤ ((f m x : ℝ) : EReal)) :
    ∀ᵐ x ∂μ, w x ≤ ((g x : ℝ) : EReal) := by
  obtain ⟨ns, _hns, hlim⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  have horderSeq : ∀ᵐ x ∂μ, ∀ j, w x ≤ ((f (ns j) x : ℝ) : EReal) := by
    rw [ae_all_iff]
    intro j
    exact horder (ns j)
  filter_upwards [hlim, horderSeq] with x hxlim hxorder
  have hlimE : Tendsto (fun j => ((f (ns j) x : ℝ) : EReal)) atTop
      (𝓝 ((g x : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hxlim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlimE hxorder

/-- Strong L² convergence implies strong L¹ convergence on a finite measure space. -/
theorem tendsto_eLpNorm_one_of_tendsto_L2 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {u : ℕ → α → ℝ} {f : α → ℝ}
    (hmem : ∀ j, MemLp (u j - f) 2 μ)
    (hlim : Tendsto (fun j => eLpNorm (u j - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (u j - f) 1 μ) atTop (𝓝 0) := by
  let C : ℝ≥0∞ := μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hC : C ≠ ∞ := by
    dsimp [C]
    apply ENNReal.rpow_ne_top_of_nonneg
    · norm_num
    · exact measure_ne_top μ Set.univ
  have hupper : Tendsto (fun j => eLpNorm (u j - f) 2 μ * C) atTop (𝓝 0) := by
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hlim (Or.inr hC)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => zero_le)
  intro j
  simpa only [C] using
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hmem j).aestronglyMeasurable)

/-- Multiplication by a uniformly bounded scalar function preserves convergence to zero in Lᵖ. -/
theorem tendsto_eLpNorm_bounded_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ≥0∞} {u : ℕ → α → ℝ} (a : α → ℝ) (C : ℝ)
    (_hC : 0 ≤ C) (ha : ∀ x, |a x| ≤ C)
    (hm : ∀ k, AEStronglyMeasurable (fun x => a x * u k x) μ)
    (hu : Tendsto (fun k => eLpNorm (u k) q μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => a x * u k x) q μ) atTop (𝓝 0) := by
  have hupper : Tendsto (fun k => ENNReal.ofReal C * eLpNorm (u k) q μ)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hu
        (Or.inr ENNReal.ofReal_ne_top))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => zero_le)
  intro k
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm k) ?_ q
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (ha x) (abs_nonneg (u k x))

/-- The sum of two sequences converging to zero in Lᵖ also converges to zero in Lᵖ. -/
theorem tendsto_eLpNorm_add {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ≥0∞} {u v : ℕ → α → ℝ}
    (hq : 1 ≤ q)
    (huMeas : ∀ k, AEStronglyMeasurable (u k) μ)
    (hvMeas : ∀ k, AEStronglyMeasurable (v k) μ)
    (hu : Tendsto (fun k => eLpNorm (u k) q μ) atTop (𝓝 0))
    (hv : Tendsto (fun k => eLpNorm (v k) q μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => u k x + v k x) q μ) atTop (𝓝 0) := by
  have hsum : Tendsto
      (fun k => eLpNorm (u k) q μ + eLpNorm (v k) q μ) atTop (𝓝 0) := by
    simpa only [add_zero] using hu.add hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le)
  intro k
  exact eLpNorm_add_le hq

/-- On a finite measure space, strong Lʳ convergence implies strong Lᵠ convergence when q ≤ r and 0 ≤ 1 / q.toReal - 1 / r.toReal. -/
theorem tendsto_eLpNorm_of_exponent_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {q r : ℝ≥0∞} (hqr : q ≤ r)
    (hexp : 0 ≤ 1 / q.toReal - 1 / r.toReal)
    {u : ℕ → α → ℝ} {f : α → ℝ}
    (hmem : ∀ i, AEStronglyMeasurable (u i - f) μ)
    (hlim : Tendsto (fun i => eLpNorm (u i - f) r μ) atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (u i - f) q μ) atTop (𝓝 0) := by
  let C : ℝ≥0∞ := μ Set.univ ^ (1 / q.toReal - 1 / r.toReal)
  have hC : C ≠ ∞ := by
    dsimp [C]
    exact ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ Set.univ)
  have hupper : Tendsto (fun i => eLpNorm (u i - f) r μ * C) atTop (𝓝 0) := by
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hlim (Or.inr hC)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => zero_le)
  intro i
  dsimp [C]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqr (hmem i)

/-- For q ≥ 1, the sum of two a.e. strongly measurable Banach-valued sequences converging to zero in Lᵠ also converges to zero in Lᵠ. -/
theorem tendsto_eLpNorm_add_of_aestronglyMeasurable {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α} {q : ℝ≥0∞}
    {u v : ℕ → α → X} (hq : 1 ≤ q)
    (huMem : ∀ i, AEStronglyMeasurable (u i) μ)
    (hvMem : ∀ i, AEStronglyMeasurable (v i) μ)
    (hu : Tendsto (fun i => eLpNorm (u i) q μ) atTop (𝓝 0))
    (hv : Tendsto (fun i => eLpNorm (v i) q μ) atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (u i + v i) q μ) atTop (𝓝 0) := by
  have hsum : Tendsto (fun i => eLpNorm (u i) q μ + eLpNorm (v i) q μ)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hu.add hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le)
  intro i
  exact eLpNorm_add_le hq

end PParabolic.FunctionSpaces
