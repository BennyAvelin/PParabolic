/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Regularity.Resolutivity.Flux.WeightedHolder
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Equation.Operator.Flux.Singular
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Analysis.Exponent
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RN196cXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN196XModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem proveRN196_density_le_weight_power {n : ℕ} (p : PParabolic.Exponent)
    (hp : p.val ≤ 2) (d : PParabolic.HilbertVec n) (S : ℝ) (hdom : ‖d‖ ≤ S) :
    PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p d S ≤ ‖S‖ ^ p.val := by
  have hS : 0 ≤ S := (norm_nonneg d).trans hdom
  by_cases hSz : S = 0
  · have hd : d = 0 := norm_eq_zero.mp (by rw [hSz] at hdom; exact le_antisymm hdom (norm_nonneg _))
    subst d
    by_cases hp2 : p.val = 2
    · rw [PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity_of_two p hp2]
      simp [hSz]
      positivity
    · have hps : p.val < 2 := lt_of_le_of_ne hp hp2
      rw [PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity_of_nonpos p hps 0 S (by rw [hSz])]
      simp [hSz]
      positivity
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hSz)
    rw [PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity_of_pos p d S hSpos]
    rw [Real.norm_of_nonneg hS]
    have hden : 0 < S ^ (2 - p.val) := Real.rpow_pos_of_pos hSpos _
    apply (div_le_iff₀ hden).2
    calc
      ‖d‖ ^ (2 : ℝ) ≤ S ^ (2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hdom (by norm_num)
      _ = S ^ p.val * S ^ (2 - p.val) := by
        rw [← Real.rpow_add hSpos]
        congr 1
        ring

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_aExtension_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MemLp d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
  have hcont : ContinuousOn d.aExtension (closure d.Q) :=
    d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
  have hsmQ : AEStronglyMeasurable d.aExtension (volume.restrict d.Q) :=
    (hcont.mono subset_closure).aestronglyMeasurable hQ.measurableSet
  have hsm : AEStronglyMeasurable d.aExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using hsmQ
  obtain ⟨C, _, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖d.aExtension y‖) hcont.norm
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict hQ.measurableSet
  apply MemLp.of_bound hsm C
  filter_upwards [hself] with y hy
  have h := hbound y (subset_closure hy)
  simpa only [Real.norm_eq_abs, abs_norm] using h

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_continuousOn_closure_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hb : ContinuousOn b (closure d.Q)) : MemLp b p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
  have hsmQ : AEStronglyMeasurable b (volume.restrict d.Q) :=
    (hb.mono subset_closure).aestronglyMeasurable hQ.measurableSet
  have hsm : AEStronglyMeasurable b (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using hsmQ
  obtain ⟨C, _, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖b y‖) hb.norm
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict hQ.measurableSet
  apply MemLp.of_bound hsm C
  filter_upwards [hself] with y hy
  have h := hbound y (subset_closure hy)
  simpa only [Real.norm_eq_abs, abs_norm] using h

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_weight_core {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2) (δ : ℝ) (hδ : 0 ≤ δ)
    (hconst : MemLp (fun _ : α => δ) p.q μ)
    (a : α → PParabolic.HilbertVec n) (ha : MemLp a p.q μ)
    (g1 g2 : α → PParabolic.HilbertVec n)
    (hg1 : MemLp g1 p.q μ) (hg2 : MemLp g2 p.q μ) :
    let S : α → ℝ := fun y => δ + ‖a y + g1 y‖ + ‖a y + g2 y‖
    let gdiff : α → PParabolic.HilbertVec n := fun y => g1 y - g2 y
    ∃ Sbar : α → ℝ,
      Measurable Sbar ∧ S =ᵐ[μ] Sbar ∧
      (∀ᵐ y ∂μ, ‖gdiff y‖ ≤ Sbar y) ∧
      MemLp S p.q μ ∧ MemLp Sbar p.q μ ∧
      eLpNorm S p.q μ = eLpNorm Sbar p.q μ ∧
      Integrable (fun y => ‖gdiff y‖ ^ p.val) μ ∧
      Integrable (fun y => ‖S y‖ ^ p.val) μ ∧
      Integrable (fun y => ‖Sbar y‖ ^ p.val) μ ∧
      Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (gdiff y) (S y)) μ ∧
      Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (gdiff y) (Sbar y)) μ ∧
      (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (gdiff y) (S y) ∂μ) =
        ∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (gdiff y) (Sbar y) ∂μ := by
  let S : α → ℝ := fun y => δ + ‖a y + g1 y‖ + ‖a y + g2 y‖
  let gdiff : α → PParabolic.HilbertVec n := fun y => g1 y - g2 y
  have hSsm : AEStronglyMeasurable S μ := by
    dsimp only [S]
    exact (aestronglyMeasurable_const.add
      (ha.aestronglyMeasurable.add hg1.aestronglyMeasurable).norm).add
      (ha.aestronglyMeasurable.add hg2.aestronglyMeasurable).norm
  have hS : MemLp S p.q μ := by
    dsimp only [S]
    exact (hconst.add (ha.add hg1).norm).add (ha.add hg2).norm
  have hdiffmem : MemLp gdiff p.q μ := by
    change MemLp (fun y => g1 y - g2 y) p.q μ
    exact hg1.sub hg2
  have hdom : ∀ᵐ y ∂μ, ‖gdiff y‖ ≤ S y := by
    filter_upwards [] with y
    dsimp only [gdiff, S]
    have hcancel : g1 y - g2 y = (a y + g1 y) - (a y + g2 y) := by abel
    rw [hcancel]
    calc
      ‖(a y + g1 y) - (a y + g2 y)‖ ≤ ‖a y + g1 y‖ + ‖a y + g2 y‖ := norm_sub_le _ _
      _ ≤ δ + (‖a y + g1 y‖ + ‖a y + g2 y‖) := le_add_of_nonneg_left hδ
      _ = (δ + ‖a y + g1 y‖) + ‖a y + g2 y‖ := by ring
  let Sbar := hSsm.mk S
  have hSmeas : Measurable Sbar := hSsm.measurable_mk
  have hSae : S =ᵐ[μ] Sbar := hSsm.ae_eq_mk
  have hSbarMem : MemLp Sbar p.q μ := hS.ae_eq hSae
  have hdombar : ∀ᵐ y ∂μ, ‖gdiff y‖ ≤ Sbar y := by
    filter_upwards [hdom, hSae] with y hy hrep
    rw [← hrep]
    exact hy
  have hDpow : Integrable (fun y => ‖gdiff y‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using hdiffmem.integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hSpow : Integrable (fun y => ‖S y‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using hS.integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hSbarpow : Integrable (fun y => ‖Sbar y‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using hSbarMem.integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hdenom : Measurable (fun y => (max (Sbar y) 0) ^ (2 - p.val)) :=
    (Real.continuous_rpow_const (sub_nonneg.mpr hp)).measurable.comp
      ((continuous_id.max continuous_const).measurable.comp hSmeas)
  have hnumerator : AEStronglyMeasurable
      (fun y => ‖gdiff y‖ ^ (2 : ℝ)) μ := by
    have hm : Measurable (fun x : ℝ => x ^ (2 : ℝ)) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).measurable
    exact (hm.comp_aemeasurable hdiffmem.aestronglyMeasurable.norm.aemeasurable)
      |>.aestronglyMeasurable
  have hbarDensitySM : AEStronglyMeasurable
      (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (gdiff y) (Sbar y)) μ := by
    change AEStronglyMeasurable
      (fun y => ‖gdiff y‖ ^ (2 : ℝ) / (max (Sbar y) 0) ^ (2 - p.val)) μ
    exact hnumerator.div₀ hdenom.aestronglyMeasurable
  have hbarDensityBound : ∀ᵐ y ∂μ,
      ‖PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (gdiff y) (Sbar y)‖ ≤
        ‖Sbar y‖ ^ p.val := by
    filter_upwards [hdombar] with y hy
    have h := Wiener.Resolutivity.Obstacle.proveRN196_density_le_weight_power p hp (gdiff y) (Sbar y) hy
    have hnonneg : 0 ≤ PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (gdiff y) (Sbar y) :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (le_max_right _ _) _)
    simpa only [Real.norm_of_nonneg hnonneg] using h
  have hbarDensity : Integrable
      (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (gdiff y) (Sbar y)) μ :=
    hSbarpow.mono' hbarDensitySM hbarDensityBound
  have hrawDensity : Integrable
      (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (gdiff y) (S y)) μ := by
    apply hbarDensity.congr
    filter_upwards [hSae] with y hy
    simp only [hy]
  have hnorm : eLpNorm S p.q μ = eLpNorm Sbar p.q μ := eLpNorm_congr_ae hSae
  have hint : (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (gdiff y) (S y) ∂μ) =
      ∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (gdiff y) (Sbar y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hSae] with y hy
    simp only [hy]
  exact ⟨Sbar, hSmeas, hSae, hdombar, hS, hSbarMem, hnorm,
    hDpow, hSpow, hSbarpow, hrawDensity, hbarDensity, hint⟩

private theorem c22_b2_pointwise {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (hn : 1 ≤ n) (δ : NNReal) (hδ : 0 < δ) (a g1 g2 : PParabolic.HilbertVec n) :
    (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) *
      PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (g1 - g2)
        ((δ : ℝ) + ‖a + g1‖ + ‖a + g2‖) ≤
      inner ℝ (PParabolic.Equation.Internal.regularizedFlux p δ (a + g1) - PParabolic.Equation.Internal.regularizedFlux p δ (a + g2))
        (g1 - g2) := by
  have h := (PParabolic.Equation.Internal.singular_weighted_monotonicity p hp hn δ (a + g1) (a + g2)).2
  have hdiff : (a + g1) - (a + g2) = g1 - g2 := by abel
  have hδreal : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hS : 0 < (δ : ℝ) + ‖a + g1‖ + ‖a + g2‖ := by positivity
  rw [hdiff] at h
  rw [PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity_of_pos p (g1 - g2) _ hS,
    Real.rpow_two]
  exact h

private theorem c22_weighted_holder_core {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (hconst : MemLp (fun _ : α => δ) p.q μ)
    (a g1 g2 : α → PParabolic.HilbertVec n) (ha : MemLp a p.q μ)
    (hg1 : MemLp g1 p.q μ) (hg2 : MemLp g2 p.q μ) :
    let D : α → PParabolic.HilbertVec n := fun y => g1 y - g2 y
    let S : α → ℝ := fun y => δ + ‖a y + g1 y‖ + ‖a y + g2 y‖
    (eLpNorm D p.q μ).toReal ^ (2 : ℝ) ≤
      (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) ∂μ) *
        (eLpNorm S p.q μ).toReal ^ (2 - p.val) := by
  let D : α → PParabolic.HilbertVec n := fun y => g1 y - g2 y
  let S : α → ℝ := fun y => δ + ‖a y + g1 y‖ + ‖a y + g2 y‖
  have hD : MemLp D p.q μ := hg1.sub hg2
  obtain ⟨Sbar, hmeas, _hae, hdom, _hS, _hbar, hnorm, hDpow, _hSpow,
      hbarpow, _hI, _hIbar, hint⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_weight_core p hp δ hδ hconst a ha g1 g2 hg1 hg2
  have hB8 := PParabolic.Regularity.Internal.Resolutivity.weighted_holder μ p hp D Sbar
    hD.aestronglyMeasurable hmeas hDpow hbarpow hdom
  change eLpNorm S p.q μ = eLpNorm Sbar p.q μ at hnorm
  change (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) ∂μ) =
    ∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (Sbar y) ∂μ at hint
  change (eLpNorm D p.q μ).toReal ^ (2 : ℝ) ≤ _
  calc
    _ ≤ (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (Sbar y) ∂μ) *
        (eLpNorm Sbar p.q μ).toReal ^ (2 - p.val) := hB8
    _ = (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) ∂μ) *
        (eLpNorm S p.q μ).toReal ^ (2 - p.val) := by rw [← hint, ← hnorm]

private theorem c22_b2_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2) (hn : 1 ≤ n)
    (δ : NNReal) (hδ : 0 < δ) (hconst : MemLp (fun _ : α => (δ : ℝ)) p.q μ)
    (a g1 g2 : α → PParabolic.HilbertVec n) (ha : MemLp a p.q μ)
    (hg1 : MemLp g1 p.q μ) (hg2 : MemLp g2 p.q μ) :
    let D : α → PParabolic.HilbertVec n := fun y => g1 y - g2 y
    let S : α → ℝ := fun y => (δ : ℝ) + ‖a y + g1 y‖ + ‖a y + g2 y‖
    (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) *
      (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) ∂μ) ≤
    ∫ y, inner ℝ
      (PParabolic.Equation.Internal.regularizedFlux p δ (a y + g1 y) - PParabolic.Equation.Internal.regularizedFlux p δ (a y + g2 y))
      (D y) ∂μ := by
  let D : α → PParabolic.HilbertVec n := fun y => g1 y - g2 y
  let S : α → ℝ := fun y => (δ : ℝ) + ‖a y + g1 y‖ + ‖a y + g2 y‖
  let cp : ℝ := (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2)
  have hδ0 : 0 ≤ (δ : ℝ) := δ.coe_nonneg
  obtain ⟨_Sbar, _hmeas, _hae, _hdom, _hS, _hbar, _hnorm, _hDpow, _hSpow,
    _hbarpow, hI, _hIbar, _hint⟩ :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_weight_core p hp (δ : ℝ) hδ0 hconst a ha g1 g2 hg1 hg2
  have hF1 := PParabolic.Existence.Internal.regularizedFlux_memLp hn p δ
    (fun h => False.elim ((not_lt_of_ge hp) h)) (ha.add hg1)
  have hF2 := PParabolic.Existence.Internal.regularizedFlux_memLp hn p δ
    (fun h => False.elim ((not_lt_of_ge hp) h)) (ha.add hg2)
  have hD : MemLp D p.q μ := hg1.sub hg2
  have hflux : Integrable (fun y => inner ℝ
      (PParabolic.Equation.Internal.regularizedFlux p δ (a y + g1 y) - PParabolic.Equation.Internal.regularizedFlux p δ (a y + g2 y))
      (D y)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p (hF1.sub hF2) hD
  change Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y)) μ at hI
  have hpoint : ∀ᵐ y ∂μ, cp * PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p
      (D y) (S y) ≤ inner ℝ
        (PParabolic.Equation.Internal.regularizedFlux p δ (a y + g1 y) - PParabolic.Equation.Internal.regularizedFlux p δ (a y + g2 y))
        (D y) := by
    filter_upwards [] with y
    exact c22_b2_pointwise p hp hn δ hδ (a y) (g1 y) (g2 y)
  have h := integral_mono_ae (hI.const_mul cp) hflux hpoint
  rw [integral_const_mul] at h
  exact h

private theorem c22_error_holder {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent)
    (E D : α → PParabolic.HilbertVec n) (hE : MemLp E p.dual.q μ)
    (hD : MemLp D p.q μ) :
    Integrable (fun y => ‖E y‖ * ‖D y‖) μ ∧
      (∫ y, ‖E y‖ * ‖D y‖ ∂μ) ≤
        (eLpNorm E p.dual.q μ).toReal * (eLpNorm D p.q μ).toReal := by
  have := p.holder_conjugate.symm
  have hi : Integrable (fun y => ‖E y‖ * ‖D y‖) μ := hE.norm.integrable_mul hD.norm
  have hh := integral_mul_norm_le_Lp_mul_Lq p.real_holder_conjugate.symm hE hD
  have hEroot : (eLpNorm E p.dual.q μ).toReal =
      (∫ y, ‖E y‖ ^ p.conjugate ∂μ) ^ (1 / p.conjugate) := by
    rw [toReal_eLpNorm hE.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (p := p.dual.q)
        (PParabolic.Exponent.q_ne_zero p.dual) p.dual.q_lt_top.ne hE.aestronglyMeasurable,
      p.dual.q_toReal, PParabolic.Exponent.dual_val, one_div]
  have hDroot : (eLpNorm D p.q μ).toReal =
      (∫ y, ‖D y‖ ^ p.val ∂μ) ^ (1 / p.val) := by
    rw [toReal_eLpNorm hD.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (p := p.q)
        (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne hD.aestronglyMeasurable,
      p.q_toReal, one_div]
  refine ⟨hi, ?_⟩
  rw [hEroot, hDroot]
  exact hh

private theorem c22_comparison_bounds {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2) (hn : 1 ≤ n)
    (δ : NNReal) (hδ : 0 < δ) (hconst : MemLp (fun _ : α => (δ : ℝ)) p.q μ)
    (a g1 g2 E : α → PParabolic.HilbertVec n) (ha : MemLp a p.q μ)
    (hg1 : MemLp g1 p.q μ) (hg2 : MemLp g2 p.q μ)
    (hE : MemLp E p.dual.q μ)
    (ν : β → Measure α) (hν : ∀ t, ν t ≤ μ) (t0 : β) (hT : ν t0 = μ)
    (H : β → ℝ)
    (hcompare : ∀ t,
      (1 / 2 : ℝ) * (H t) ^ 2 +
        (∫ y, inner ℝ
          (PParabolic.Equation.Internal.regularizedFlux p δ (a y + g1 y) - PParabolic.Equation.Internal.regularizedFlux p δ (a y + g2 y))
          (g1 y - g2 y) ∂ν t) ≤
        ∫ y, ‖E y‖ * ‖g1 y - g2 y‖ ∂ν t) :
    let D : α → PParabolic.HilbertVec n := fun y => g1 y - g2 y
    let S : α → ℝ := fun y => (δ : ℝ) + ‖a y + g1 y‖ + ‖a y + g2 y‖
    ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2)) *
      (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) ∂μ) ≤
        (eLpNorm E p.dual.q μ).toReal * (eLpNorm D p.q μ).toReal ∧
    ∀ t, (1 / 2 : ℝ) * (H t) ^ 2 ≤
        (eLpNorm E p.dual.q μ).toReal * (eLpNorm D p.q μ).toReal := by
  let D : α → PParabolic.HilbertVec n := fun y => g1 y - g2 y
  let S : α → ℝ := fun y => (δ : ℝ) + ‖a y + g1 y‖ + ‖a y + g2 y‖
  let cp : ℝ := (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2)
  have hD : MemLp D p.q μ := hg1.sub hg2
  have hHolder := c22_error_holder p E D hE hD
  have hErrMono (t : β) : (∫ y, ‖E y‖ * ‖D y‖ ∂ν t) ≤
      ∫ y, ‖E y‖ * ‖D y‖ ∂μ := by
    exact integral_mono_measure (hν t)
      (Filter.Eventually.of_forall fun y => mul_nonneg (norm_nonneg (E y)) (norm_nonneg (D y)))
      hHolder.1
  have hcp : 0 < cp := (PParabolic.Equation.Internal.singular_weighted_monotonicity p hp hn δ
    (0 : PParabolic.HilbertVec n) 0).1
  have hFluxNonneg (y : α) : 0 ≤ inner ℝ
      (PParabolic.Equation.Internal.regularizedFlux p δ (a y + g1 y) - PParabolic.Equation.Internal.regularizedFlux p δ (a y + g2 y))
      (D y) := by
    have hden : 0 ≤ PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) := by
      change 0 ≤ ‖D y‖ ^ (2 : ℝ) / (max (S y) 0) ^ (2 - p.val)
      exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (le_max_right _ _) _)
    exact (mul_nonneg hcp.le hden).trans (c22_b2_pointwise p hp hn δ hδ (a y) (g1 y) (g2 y))
  have hFluxIntegral (t : β) : 0 ≤ ∫ y, inner ℝ
      (PParabolic.Equation.Internal.regularizedFlux p δ (a y + g1 y) - PParabolic.Equation.Internal.regularizedFlux p δ (a y + g2 y))
      (D y) ∂ν t := integral_nonneg hFluxNonneg
  have hB2 := c22_b2_integral p hp hn δ hδ hconst a g1 g2 ha hg1 hg2
  have hTerminal := hcompare t0
  rw [hT] at hTerminal
  refine ⟨?_, ?_⟩
  · have htime : 0 ≤ (1 / 2 : ℝ) * (H t0) ^ 2 := by positivity
    change cp * (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) ∂μ) ≤ _ at hB2
    change cp * (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) ∂μ) ≤ _
    linarith only [hB2, hTerminal, hHolder.2, htime]
  · intro t
    have htime := hcompare t
    have hnonneg := hFluxIntegral t
    have hmono := hErrMono t
    linarith only [htime, hnonneg, hmono, hHolder.2]

private theorem c22_divide_weighted_estimates
    (cp K E D I : ℝ) (hcp : 0 < cp) (hK : 0 < K)
    (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hcoercive : cp * I ≤ E * D)
    (hholder : D ^ 2 ≤ K * I) :
    D ≤ (K / cp) * E := by
  have hstep1 : cp * D ^ 2 ≤ cp * K * I := by
    calc
      cp * D ^ 2 ≤ cp * (K * I) := mul_le_mul_of_nonneg_left hholder hcp.le
      _ = cp * K * I := by ring
  have hstep2 : cp * K * I ≤ K * (E * D) := by
    calc
      cp * K * I = K * (cp * I) := by ring
      _ ≤ K * (E * D) := mul_le_mul_of_nonneg_left hcoercive hK.le
  have hchain : cp * D ^ 2 ≤ (K * E) * D := by
    calc
      cp * D ^ 2 ≤ cp * K * I := hstep1
      _ ≤ K * (E * D) := hstep2
      _ = (K * E) * D := by ring
  by_cases hDz : D = 0
  · rw [hDz]
    exact mul_nonneg (div_nonneg hK.le hcp.le) hE
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hDz)
    have hlinear : cp * D ≤ K * E := by
      have hdiv := (div_le_div_of_nonneg_right hchain hD)
      have hleft : cp * D ^ 2 / D = cp * D := by
        field_simp [ne_of_gt hDpos]
      have hright : (K * E) * D / D = K * E := by
        field_simp [ne_of_gt hDpos]
      simpa only [hleft, hright] using hdiv
    calc
      D ≤ (K * E) / cp := (le_div_iff₀ hcp).2 (by simpa only [mul_comm] using hlinear)
      _ = (K / cp) * E := by ring

private theorem c22_final_scalar_estimate {β : Type*} (t0 : β) (H : β → ℝ)
    (cp K E D I : ℝ) (hcp : 0 < cp) (hK : 0 < K)
    (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hcoercive : cp * I ≤ E * D) (hholder : D ^ 2 ≤ K * I)
    (htime : ∀ t, (1 / 2 : ℝ) * (H t) ^ 2 ≤ E * D) :
    sSup (Set.range (fun t => (H t) ^ 2)) + D ^ 2 ≤
      (2 * (K / cp) + (K / cp) ^ 2) * E ^ 2 := by
  have hgrad := c22_divide_weighted_estimates cp K E D I hcp hK hE hD
    hcoercive hholder
  have hgradSq : D ^ 2 ≤ (K / cp) ^ 2 * E ^ 2 := by
    have hnonneg := sq_nonneg (D - (K / cp) * E)
    nlinarith [hgrad]
  have hsup : sSup (Set.range (fun t => (H t) ^ 2)) ≤ 2 * E * D := by
    apply csSup_le
    · exact ⟨(H t0) ^ 2, ⟨t0, rfl⟩⟩
    · rintro y ⟨t, rfl⟩
      have ht := htime t
      linarith only [ht]
  have htime' : 2 * E * D ≤ 2 * (K / cp) * E ^ 2 := by
    calc
      2 * E * D ≤ 2 * E * ((K / cp) * E) :=
        mul_le_mul_of_nonneg_left hgrad (mul_nonneg (by norm_num) hE)
      _ = 2 * (K / cp) * E ^ 2 := by ring
  calc
    sSup (Set.range (fun t => (H t) ^ 2)) + D ^ 2 ≤
        2 * E * D + (K / cp) ^ 2 * E ^ 2 := add_le_add hsup hgradSq
    _ ≤ 2 * (K / cp) * E ^ 2 + (K / cp) ^ 2 * E ^ 2 :=
      add_le_add_left htime' _
    _ = (2 * (K / cp) + (K / cp) ^ 2) * E ^ 2 := by ring

private theorem c22_weight_eLpNorm_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (q : ℝ≥0∞) (hq : 1 ≤ q) (δ : ℝ)
    (a g1 g2 : α → PParabolic.HilbertVec n)
    (hδ : MemLp (fun _ : α => δ) q μ)
    (ha : AEStronglyMeasurable a μ)
    (hg1 : AEStronglyMeasurable g1 μ) (hg2 : AEStronglyMeasurable g2 μ) :
    let S : α → ℝ := fun y => δ + ‖a y + g1 y‖ + ‖a y + g2 y‖
    eLpNorm S q μ ≤
      eLpNorm (fun _ : α => δ) q μ + eLpNorm a q μ + eLpNorm g1 q μ +
        eLpNorm a q μ + eLpNorm g2 q μ := by
  let f1 : α → ℝ := fun y => ‖a y + g1 y‖
  let f2 : α → ℝ := fun y => ‖a y + g2 y‖
  have hf1 : AEStronglyMeasurable f1 μ := by
    exact (ha.add hg1).norm
  have hf2 : AEStronglyMeasurable f2 μ := by
    exact (ha.add hg2).norm
  have hsum1 := eLpNorm_add_le hδ.aestronglyMeasurable hf1 hq
  have hsum2 := eLpNorm_add_le hδ.aestronglyMeasurable hf2 hq
  have hnorm1 : eLpNorm f1 q μ ≤ eLpNorm a q μ + eLpNorm g1 q μ := by
    dsimp [f1]
    rw [eLpNorm_norm]
    exact eLpNorm_add_le ha hg1 hq
  have hnorm2 : eLpNorm f2 q μ ≤ eLpNorm a q μ + eLpNorm g2 q μ := by
    dsimp [f2]
    rw [eLpNorm_norm]
    exact eLpNorm_add_le ha hg2 hq
  dsimp only [f1, f2]
  calc
    eLpNorm (fun y => δ + ‖a y + g1 y‖ + ‖a y + g2 y‖) q μ ≤
        eLpNorm (fun y => δ + ‖a y + g1 y‖) q μ +
          eLpNorm (fun y => ‖a y + g2 y‖) q μ := by
      exact eLpNorm_add_le (hδ.aestronglyMeasurable.add hf1) hf2 hq
    _ ≤ (eLpNorm (fun _ : α => δ) q μ + eLpNorm a q μ + eLpNorm g1 q μ) +
        (eLpNorm a q μ + eLpNorm g2 q μ) := by
      have hfirst : eLpNorm (fun y => δ + ‖a y + g1 y‖) q μ ≤
          eLpNorm (fun _ : α => δ) q μ + eLpNorm a q μ + eLpNorm g1 q μ := by
        calc
          _ ≤ eLpNorm (fun _ : α => δ) q μ + eLpNorm f1 q μ := hsum1
          _ ≤ eLpNorm (fun _ : α => δ) q μ +
              (eLpNorm a q μ + eLpNorm g1 q μ) :=
            add_le_add_right hnorm1 (eLpNorm (fun _ : α => δ) q μ)
          _ = _ := by ac_rfl
      have hsecond : eLpNorm (fun y => ‖a y + g2 y‖) q μ ≤
          eLpNorm a q μ + eLpNorm g2 q μ := hnorm2
      exact add_le_add hfirst hsecond
    _ = eLpNorm (fun _ : α => δ) q μ + eLpNorm a q μ + eLpNorm g1 q μ +
        eLpNorm a q μ + eLpNorm g2 q μ := by ac_rfl

private theorem c22_norm_from_moment {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (u : α → PParabolic.HilbertVec n)
    (hu : MemLp u p.q μ) (R : ℝ)
    (hR : (∫ y, ‖u y‖ ^ p.val ∂μ) ≤ R) :
    (eLpNorm u p.q μ).toReal ≤ R ^ (1 / p.val) := by
  have hnonneg : 0 ≤ ∫ y, ‖u y‖ ^ p.val ∂μ :=
    integral_nonneg (fun y => Real.rpow_nonneg (norm_nonneg _) _)
  have hroot : (eLpNorm u p.q μ).toReal =
      (∫ y, ‖u y‖ ^ p.val ∂μ) ^ (1 / p.val) := by
    rw [toReal_eLpNorm hu.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (p := p.q)
        (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne hu.aestronglyMeasurable,
      p.q_toReal, one_div]
  rw [hroot]
  exact Real.rpow_le_rpow hnonneg hR (div_nonneg zero_le_one p.pos.le)

private theorem c22_moment_eq_norm_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (u : α → PParabolic.HilbertVec n)
    (hu : MemLp u p.q μ) :
    (∫ y, ‖u y‖ ^ p.val ∂μ) = (eLpNorm u p.q μ).toReal ^ p.val := by
  have hnonneg : 0 ≤ ∫ y, ‖u y‖ ^ p.val ∂μ :=
    integral_nonneg (fun y => Real.rpow_nonneg (norm_nonneg _) _)
  have hroot : (eLpNorm u p.q μ).toReal =
      (∫ y, ‖u y‖ ^ p.val ∂μ) ^ (1 / p.val) := by
    rw [toReal_eLpNorm hu.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (p := p.q)
        (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne hu.aestronglyMeasurable,
      p.q_toReal, one_div]
  rw [hroot, ← Real.rpow_mul hnonneg]
  have he : 1 / p.val * p.val = 1 := by field_simp [p.pos.ne']
  rw [he, Real.rpow_one]

private theorem c22_constant_one_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent) :
    (eLpNorm (fun _ : α => (1 : ℝ)) p.q μ).toReal =
      (μ.real Set.univ) ^ (1 / p.val) := by
  have hmem : MemLp (fun _ : α => (1 : ℝ)) p.q μ := memLp_const 1
  rw [toReal_eLpNorm hmem.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (p := p.q)
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne hmem.aestronglyMeasurable,
    p.q_toReal, one_div]
  simp only [norm_one, Real.one_rpow, integral_const, smul_eq_mul, mul_one]

private theorem c22_path_sup_nonneg {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    0 ≤ sSup (Set.range (fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 t =>
      ‖U ⟨s.val, s.property.1, s.property.2.trans htT⟩‖ ^ 2)) := by
  let f : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 t → ℝ := fun s =>
    ‖U ⟨s.val, s.property.1, s.property.2.trans htT⟩‖ ^ 2
  have hmap : Continuous (fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 t =>
      (⟨s.val, s.property.1, s.property.2.trans htT⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T)) :=
    continuous_subtype_val.subtype_mk _
  have hf : Continuous f := (U.continuous.comp hmap).norm.pow 2
  have hbounded : BddAbove (Set.range f) := by
    simpa only [Set.image_univ] using (isCompact_univ.image hf).bddAbove
  let s0 : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 t := ⟨0, le_rfl, ht0⟩
  have hmember : f s0 ∈ Set.range f := ⟨s0, rfl⟩
  change 0 ≤ sSup (Set.range f)
  exact (sq_nonneg ‖U ⟨s0.val, s0.property.1, s0.property.2.trans htT⟩‖).trans
    (le_csSup hbounded hmember)

private theorem c22_weight_norm_from_bounds {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (δ : ℝ)
    (a g1 g2 : α → PParabolic.HilbertVec n)
    (hδ : MemLp (fun _ : α => δ) p.q μ)
    (ha : MemLp a p.q μ) (hg1 : MemLp g1 p.q μ) (hg2 : MemLp g2 p.q μ)
    (M B R : ℝ)
    (hM : (eLpNorm (fun _ : α => δ) p.q μ).toReal ≤ M)
    (hB : (eLpNorm a p.q μ).toReal ≤ B)
    (hR1 : (eLpNorm g1 p.q μ).toReal ≤ R)
    (hR2 : (eLpNorm g2 p.q μ).toReal ≤ R) :
    (eLpNorm (fun y => δ + ‖a y + g1 y‖ + ‖a y + g2 y‖) p.q μ).toReal ≤
      M + 2 * B + 2 * R := by
  have hbound := c22_weight_eLpNorm_bound p.q p.q_one_lt.le δ a g1 g2 hδ
    ha.aestronglyMeasurable hg1.aestronglyMeasurable hg2.aestronglyMeasurable
  have hδtop : eLpNorm (fun _ : α => δ) p.q μ ≠ ∞ := hδ.eLpNorm_ne_top
  have hatop : eLpNorm a p.q μ ≠ ∞ := ha.eLpNorm_ne_top
  have hg1top : eLpNorm g1 p.q μ ≠ ∞ := hg1.eLpNorm_ne_top
  have hg2top : eLpNorm g2 p.q μ ≠ ∞ := hg2.eLpNorm_ne_top
  have htop1 : eLpNorm (fun _ : α => δ) p.q μ + eLpNorm a p.q μ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hδtop, hatop⟩
  have htop2 : eLpNorm (fun _ : α => δ) p.q μ + eLpNorm a p.q μ +
      eLpNorm g1 p.q μ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨htop1, hg1top⟩
  have htop3 : eLpNorm (fun _ : α => δ) p.q μ + eLpNorm a p.q μ +
      eLpNorm g1 p.q μ + eLpNorm a p.q μ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨htop2, hatop⟩
  have hsumtop : eLpNorm (fun _ : α => δ) p.q μ + eLpNorm a p.q μ +
      eLpNorm g1 p.q μ + eLpNorm a p.q μ + eLpNorm g2 p.q μ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨htop3, hg2top⟩
  have hreal := ENNReal.toReal_mono hsumtop hbound
  have heq : (eLpNorm (fun _ : α => δ) p.q μ + eLpNorm a p.q μ +
      eLpNorm g1 p.q μ + eLpNorm a p.q μ + eLpNorm g2 p.q μ).toReal =
      (eLpNorm (fun _ : α => δ) p.q μ).toReal + (eLpNorm a p.q μ).toReal +
      (eLpNorm g1 p.q μ).toReal + (eLpNorm a p.q μ).toReal +
      (eLpNorm g2 p.q μ).toReal := by
    rw [ENNReal.toReal_add htop3 hg2top, ENNReal.toReal_add htop2 hatop,
      ENNReal.toReal_add htop1 hg1top, ENNReal.toReal_add hδtop hatop]
  rw [heq] at hreal
  linarith only [hreal, hM, hB, hR1, hR2]

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_weight_uniform_from_energy {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    (Cp T Q B : ℝ) (hCp : 0 ≤ Cp) (hT : 0 ≤ T) (hB0 : 0 ≤ B) :
    ∃ K : ℝ,
      K = 1 + (μ.real Set.univ) ^ (1 / p.val) + 2 * B +
        2 * (Cp * (B ^ p.val + μ.real Set.univ + T * Q ^ 2 * μ.real Set.univ)) ^
          (1 / p.val) ∧
      0 < K ∧ ∀ (δ σ : NNReal), δ ≤ 1 → σ ≤ 1 →
      ∀ (a b g1 g2 : α → PParabolic.HilbertVec n),
        MemLp a p.q μ → MemLp b p.q μ → MemLp g1 p.q μ → MemLp g2 p.q μ →
        (eLpNorm a p.q μ).toReal + (eLpNorm b p.q μ).toReal ≤ B →
        (∫ y, ‖g1 y‖ ^ p.val ∂μ) ≤ Cp *
          ((∫ y, ‖a y‖ ^ p.val ∂μ) + (δ : ℝ) ^ p.val * μ.real Set.univ +
            T * Q ^ 2 * μ.real Set.univ) →
        (∫ y, ‖g2 y‖ ^ p.val ∂μ) ≤ Cp *
          ((∫ y, ‖b y‖ ^ p.val ∂μ) + (σ : ℝ) ^ p.val * μ.real Set.univ +
            T * Q ^ 2 * μ.real Set.univ) →
        (eLpNorm (fun y => (δ : ℝ) + ‖a y + g1 y‖ + ‖a y + g2 y‖)
          p.q μ).toReal ≤ K := by
  let m : ℝ := μ.real Set.univ
  let R : ℝ := Cp * (B ^ p.val + m + T * Q ^ 2 * m)
  let K : ℝ := 1 + m ^ (1 / p.val) + 2 * B + 2 * R ^ (1 / p.val)
  have hm : 0 ≤ m := measureReal_nonneg
  have hR : 0 ≤ R := by
    dsimp [R]
    positivity
  have hK : 0 < K := by
    dsimp [K]
    have hmroot := Real.rpow_nonneg hm (1 / p.val)
    have hRroot := Real.rpow_nonneg hR (1 / p.val)
    linarith only [hmroot, hRroot, hB0]
  refine ⟨K, rfl, hK, ?_⟩
  intro δ σ hδ hσ a b g1 g2 ha hb hg1 hg2 hBound hEnergy1 hEnergy2
  have haN : 0 ≤ (eLpNorm a p.q μ).toReal := ENNReal.toReal_nonneg
  have hbN : 0 ≤ (eLpNorm b p.q μ).toReal := ENNReal.toReal_nonneg
  have haLe : (eLpNorm a p.q μ).toReal ≤ B := by linarith only [hBound, hbN]
  have hbLe : (eLpNorm b p.q μ).toReal ≤ B := by linarith only [hBound, haN]
  have haMoment : (∫ y, ‖a y‖ ^ p.val ∂μ) ≤ B ^ p.val := by
    rw [Wiener.Resolutivity.Obstacle.c22_moment_eq_norm_rpow p a ha]
    exact Real.rpow_le_rpow haN haLe p.pos.le
  have hbMoment : (∫ y, ‖b y‖ ^ p.val ∂μ) ≤ B ^ p.val := by
    rw [Wiener.Resolutivity.Obstacle.c22_moment_eq_norm_rpow p b hb]
    exact Real.rpow_le_rpow hbN hbLe p.pos.le
  have hδreal : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ
  have hσreal : (σ : ℝ) ≤ 1 := by exact_mod_cast hσ
  have hδpow : (δ : ℝ) ^ p.val ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow δ.coe_nonneg hδreal p.pos.le
  have hσpow : (σ : ℝ) ^ p.val ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow σ.coe_nonneg hσreal p.pos.le
  have hδm : (δ : ℝ) ^ p.val * m ≤ m := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hδpow hm
  have hσm : (σ : ℝ) ^ p.val * m ≤ m := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hσpow hm
  have hSum1 : (∫ y, ‖a y‖ ^ p.val ∂μ) + (δ : ℝ) ^ p.val * m + T * Q ^ 2 * m ≤
      B ^ p.val + m + T * Q ^ 2 * m := by linarith only [haMoment, hδm]
  have hSum2 : (∫ y, ‖b y‖ ^ p.val ∂μ) + (σ : ℝ) ^ p.val * m + T * Q ^ 2 * m ≤
      B ^ p.val + m + T * Q ^ 2 * m := by linarith only [hbMoment, hσm]
  have hR1 : (∫ y, ‖g1 y‖ ^ p.val ∂μ) ≤ R :=
    hEnergy1.trans (mul_le_mul_of_nonneg_left hSum1 hCp)
  have hR2 : (∫ y, ‖g2 y‖ ^ p.val ∂μ) ≤ R :=
    hEnergy2.trans (mul_le_mul_of_nonneg_left hSum2 hCp)
  have hg1bound := Wiener.Resolutivity.Obstacle.c22_norm_from_moment p g1 hg1 R hR1
  have hg2bound := Wiener.Resolutivity.Obstacle.c22_norm_from_moment p g2 hg2 R hR2
  have hconst : MemLp (fun _ : α => (δ : ℝ)) p.q μ := memLp_const _
  have hone : MemLp (fun _ : α => (1 : ℝ)) p.q μ := memLp_const _
  have hconstLE : eLpNorm (fun _ : α => (δ : ℝ)) p.q μ ≤
      eLpNorm (fun _ : α => (1 : ℝ)) p.q μ := by
    apply eLpNorm_mono_ae
    filter_upwards [] with y
    simpa only [Real.norm_eq_abs, abs_of_nonneg δ.coe_nonneg, abs_one] using hδreal
  have hconstReal := ENNReal.toReal_mono hone.eLpNorm_ne_top hconstLE
  rw [Wiener.Resolutivity.Obstacle.c22_constant_one_norm p] at hconstReal
  have hweight := Wiener.Resolutivity.Obstacle.c22_weight_norm_from_bounds p (δ : ℝ) a g1 g2 hconst ha hg1 hg2
    (m ^ (1 / p.val)) B (R ^ (1 / p.val)) hconstReal haLe hg1bound hg2bound
  dsimp only [K]
  linarith only [hweight]

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_stability_from_weight_and_comparison
    {α β : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≤ 2) (hn : 1 ≤ n)
    (δ : NNReal) (hδ : 0 < δ) (hconst : MemLp (fun _ : α => (δ : ℝ)) p.q μ)
    (a g1 g2 E : α → PParabolic.HilbertVec n) (ha : MemLp a p.q μ)
    (hg1 : MemLp g1 p.q μ) (hg2 : MemLp g2 p.q μ) (hE : MemLp E p.dual.q μ)
    (K : ℝ) (hK : 0 < K)
    (hWeight : (eLpNorm (fun y => (δ : ℝ) + ‖a y + g1 y‖ + ‖a y + g2 y‖)
      p.q μ).toReal ≤ K)
    (ν : β → Measure α) (hν : ∀ t, ν t ≤ μ) (t0 : β) (hT : ν t0 = μ)
    (H : β → ℝ)
    (hcompare : ∀ t, (1 / 2 : ℝ) * (H t) ^ 2 +
      (∫ y, inner ℝ
        (PParabolic.Equation.Internal.regularizedFlux p δ (a y + g1 y) - PParabolic.Equation.Internal.regularizedFlux p δ (a y + g2 y))
        (g1 y - g2 y) ∂ν t) ≤
      ∫ y, ‖E y‖ * ‖g1 y - g2 y‖ ∂ν t) :
    let D : α → PParabolic.HilbertVec n := fun y => g1 y - g2 y
    let S : α → ℝ := fun y => (δ : ℝ) + ‖a y + g1 y‖ + ‖a y + g2 y‖
    let I : ℝ := ∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) ∂μ
    let cp : ℝ := (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2)
    let e : ℝ := (eLpNorm E p.dual.q μ).toReal
    let z : ℝ := (eLpNorm D p.q μ).toReal
    0 < cp ∧ cp * I ≤ e * z ∧ z ^ 2 ≤ K ^ (2 - p.val) * I ∧
    (z = 0 → z ≤ cp⁻¹ * K ^ (2 - p.val) * e) ∧
    z ≤ cp⁻¹ * K ^ (2 - p.val) * e ∧
    (∀ t, (1 / 2 : ℝ) * (H t) ^ 2 ≤ e * z) ∧
    (p.val = 2 → K ^ (2 - p.val) = 1) ∧
    sSup (Set.range (fun t => (H t) ^ 2)) + z ^ 2 ≤
      (2 * (K ^ (2 - p.val) / cp) + (K ^ (2 - p.val) / cp) ^ 2) * e ^ 2 := by
  let D : α → PParabolic.HilbertVec n := fun y => g1 y - g2 y
  let S : α → ℝ := fun y => (δ : ℝ) + ‖a y + g1 y‖ + ‖a y + g2 y‖
  let I : ℝ := ∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) ∂μ
  let cp : ℝ := (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2)
  let e : ℝ := (eLpNorm E p.dual.q μ).toReal
  let z : ℝ := (eLpNorm D p.q μ).toReal
  let L : ℝ := K ^ (2 - p.val)
  have hcp : 0 < cp := (PParabolic.Equation.Internal.singular_weighted_monotonicity p hp hn δ
    (0 : PParabolic.HilbertVec n) 0).1
  have hL : 0 < L := Real.rpow_pos_of_pos hK _
  have he : 0 ≤ e := ENNReal.toReal_nonneg
  have hz : 0 ≤ z := ENNReal.toReal_nonneg
  have hI : 0 ≤ I := by
    apply integral_nonneg
    intro y
    change 0 ≤ ‖D y‖ ^ (2 : ℝ) / (max (S y) 0) ^ (2 - p.val)
    exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (le_max_right _ _) _)
  have hcomparison := Wiener.Resolutivity.Obstacle.c22_comparison_bounds p hp hn δ hδ hconst a g1 g2 E
    ha hg1 hg2 hE ν hν t0 hT H hcompare
  have hcoercive : cp * I ≤ e * z := hcomparison.1
  have htime : ∀ t, (1 / 2 : ℝ) * (H t) ^ 2 ≤ e * z := hcomparison.2
  have hB8 := Wiener.Resolutivity.Obstacle.c22_weighted_holder_core p hp (δ : ℝ) δ.coe_nonneg hconst
    a g1 g2 ha hg1 hg2
  have hpow : (eLpNorm S p.q μ).toReal ^ (2 - p.val) ≤ L :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hWeight (sub_nonneg.mpr hp)
  have hweighted : z ^ 2 ≤ L * I := by
    change z ^ (2 : ℝ) ≤ I * (eLpNorm S p.q μ).toReal ^ (2 - p.val) at hB8
    rw [Real.rpow_two] at hB8
    calc
      z ^ 2 ≤ I * (eLpNorm S p.q μ).toReal ^ (2 - p.val) := hB8
      _ ≤ I * L := mul_le_mul_of_nonneg_left hpow hI
      _ = L * I := mul_comm _ _
  have hgrad0 := Wiener.Resolutivity.Obstacle.c22_divide_weighted_estimates cp L e z I hcp hL he hz hcoercive hweighted
  have hgrad : z ≤ cp⁻¹ * L * e := by
    calc
      z ≤ (L / cp) * e := hgrad0
      _ = cp⁻¹ * L * e := by ring
  have hfinal := Wiener.Resolutivity.Obstacle.c22_final_scalar_estimate t0 H cp L e z I hcp hL he hz
    hcoercive hweighted htime
  refine ⟨hcp, hcoercive, hweighted, ?_, hgrad, htime, ?_, hfinal⟩
  · intro _
    exact hgrad
  · intro hp2
    rw [hp2, sub_self, Real.rpow_zero]

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_gradient_of_difference {X α : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasurableSpace α] {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent)
    (G : X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (u1 u2 : X) :
    (fun y => G u1 y - G u2 y) =ᵐ[μ] G (u1 - u2) := by
  have hmap : G (u1 - u2) = G u1 - G u2 := G.map_sub u1 u2
  have hmapAE := Lp.ext_iff.mp hmap
  filter_upwards [hmapAE, Lp.coeFn_sub (G u1) (G u2)] with y h1 h2
  exact (h1.trans h2).symm

attribute [local irreducible] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue

private theorem c22_borel_weight_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (w1 w2 : d.X)
    (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG1 : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g1 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w1.1 t) x)
    (hG2 : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g2 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w2.1 t) x) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g1 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w1.1 t) x) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g2 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w2.1 t) x) ∧
    let D := fun y => g1 y - g2 y
    let S := fun y => (d.delta : ℝ) + ‖d.aExtension y + g1 y‖ + ‖d.aExtension y + g2 y‖
    ∃ Sbar : PParabolic.Space n × ℝ → ℝ,
      Measurable Sbar ∧ S =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] Sbar ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖D y‖ ≤ Sbar y) ∧
      MemLp S p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧ MemLp Sbar p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      eLpNorm S p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = eLpNorm Sbar p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => ‖D y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => ‖S y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => ‖Sbar y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (Sbar y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (Sbar y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure]
    infer_instance
  have hconst : MemLp (fun _ : PParabolic.Space n × ℝ => (d.delta : ℝ)) p.q μ := memLp_const _
  have ha := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_aExtension_memLp d
  refine ⟨hG1, hG2, ?_⟩
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_weight_core p hp (d.delta : ℝ) d.delta.coe_nonneg hconst
    d.aExtension ha g1 g2 (Lp.memLp g1) (Lp.memLp g2)

/-- The monotonicity integral estimate for the two source joint gradients. -/
private theorem c22_b2_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (w1 w2 : d.X)
    (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG1 : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g1 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w1.1 t) x)
    (hG2 : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g2 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w2.1 t) x) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g1 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w1.1 t) x) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g2 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w2.1 t) x) ∧
    let D := fun y => g1 y - g2 y
    let S := fun y => (d.delta : ℝ) + ‖d.aExtension y + g1 y‖ + ‖d.aExtension y + g2 y‖
    0 < (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) ∧
    (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) *
      (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      ∫ y, inner ℝ
        (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + g1 y) -
          PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + g2 y)) (D y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure]
    infer_instance
  have hδ : 0 < d.delta := by
    have h := d.delta_range
    rw [if_pos hp] at h
    exact h.1
  have hconst : MemLp (fun _ : PParabolic.Space n × ℝ => (d.delta : ℝ)) p.q μ := memLp_const _
  have ha := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_aExtension_memLp d
  have hcp := (PParabolic.Equation.Internal.singular_weighted_monotonicity p hp d.dimension_pos d.delta
    (0 : PParabolic.HilbertVec n) 0).1
  have hb2 := c22_b2_integral p hp d.dimension_pos d.delta hδ hconst
    d.aExtension g1 g2 ha (Lp.memLp g1) (Lp.memLp g2)
  exact ⟨hG1, hG2, hcp, hb2⟩

/-- The singular-range gradient estimate and its quadratic endpoint for the same
source joint gradients. -/
private theorem c22_b8_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (w1 w2 : d.X)
    (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG1 : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g1 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w1.1 t) x)
    (hG2 : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g2 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w2.1 t) x) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g1 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w1.1 t) x) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g2 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w2.1 t) x) ∧
    let D := fun y => g1 y - g2 y
    let S := fun y => (d.delta : ℝ) + ‖d.aExtension y + g1 y‖ + ‖d.aExtension y + g2 y‖
    (eLpNorm D p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2 ≤
      (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) *
      (eLpNorm S p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ (2 - p.val) ∧
    (p.val = 2 → ∀ y, S y ^ (2 - p.val) = 1 ∧
      PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) = ‖D y‖ ^ 2) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure]
    infer_instance
  have hconst : MemLp (fun _ : PParabolic.Space n × ℝ => (d.delta : ℝ)) p.q μ := memLp_const _
  have ha := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_aExtension_memLp d
  have hb8 := c22_weighted_holder_core p hp (d.delta : ℝ) d.delta.coe_nonneg
    hconst d.aExtension g1 g2 ha (Lp.memLp g1) (Lp.memLp g2)
  dsimp only at hb8
  rw [Real.rpow_two] at hb8
  refine ⟨hG1, hG2, hb8, ?_⟩
  intro hp2 y
  constructor
  · rw [hp2, sub_self, Real.rpow_zero]
  · rw [PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity_of_two p hp2, Real.rpow_two]

/-- The two singular estimates for the same source gradients. -/
private theorem c22_b2_b8_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (w1 w2 : d.X)
    (g1 g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG1 : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g1 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w1.1 t) x)
    (hG2 : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g2 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w2.1 t) x) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g1 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w1.1 t) x) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g2 (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w2.1 t) x) ∧
    let D := fun y => g1 y - g2 y
    let S := fun y => (d.delta : ℝ) + ‖d.aExtension y + g1 y‖ + ‖d.aExtension y + g2 y‖
    let I := ∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    0 < (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) ∧
    (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) * I ≤
      (∫ y, inner ℝ
        (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + g1 y) -
          PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + g2 y)) (D y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (eLpNorm D p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2 ≤
      I * (eLpNorm S p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ (2 - p.val) ∧
    (p.val = 2 → ∀ y, S y ^ (2 - p.val) = 1 ∧
      PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y) = ‖D y‖ ^ 2) := by
  have hb2 := c22_b2_source d hp w1 w2 g1 g2 hG1 hG2
  have hb8 := c22_b8_source d hp w1 w2 g1 g2 hG1 hG2
  exact ⟨hG1, hG2, hb2.2.2.1, hb2.2.2.2, hb8.2.2.1, hb8.2.2.2⟩


end Wiener.Resolutivity.Obstacle

end
