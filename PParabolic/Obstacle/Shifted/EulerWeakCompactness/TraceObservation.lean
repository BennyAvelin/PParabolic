/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Analysis.LpDuality.Representation
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology

private def c11HilbertObservation
    {α H : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : PParabolic.Exponent) (g : Lp ℝ p.dual.q μ) (w : H) :
    Lp H p.q μ →L[ℝ] ℝ :=
  (PParabolic.Analysis.Internal.LpDuality.integralPairing p g).comp
    (((innerSL ℝ).flip w).compLpL p.q μ)

private theorem c11HilbertObservation_apply
    {α H : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : PParabolic.Exponent) (g : Lp ℝ p.dual.q μ) (w : H) (z : Lp H p.q μ) :
    c11HilbertObservation μ p g w z =
      ∫ t, inner ℝ (z t) w * g t ∂μ := by
  let A : H →L[ℝ] ℝ := (innerSL ℝ).flip w
  have hA : (A.compLpL p.q μ z : α → ℝ) =ᵐ[μ] fun t => A (z t) :=
    ContinuousLinearMap.coeFn_compLpL A z
  change PParabolic.Analysis.Internal.LpDuality.integralPairing p g (A.compLpL p.q μ z) = _
  rw [PParabolic.Analysis.Internal.LpDuality.integralPairing_apply]
  apply integral_congr_ae
  filter_upwards [hA] with t ht
  calc
    g t * (A.compLpL p.q μ z) t = g t * A (z t) :=
      congrArg (fun x : ℝ => g t * x) ht
    _ = inner ℝ (z t) w * g t := by
      simp only [A, ContinuousLinearMap.flip_apply, innerSL_apply_apply, mul_comm]

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_memLp_continuous
    {q : ℝ≥0∞} (T : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    MemLp f q (PParabolic.FunctionSpaces.timeMeasure T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (f := fun t : ℝ => ‖f t‖) hf.norm.continuousOn
  have hself : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, t ∈ Set.Ioo 0 T :=
    self_mem_ae_restrict measurableSet_Ioo
  have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ‖f t‖ ≤ C := by
    filter_upwards [hself] with t ht
    exact hC ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  exact MemLp.of_bound hf.measurable.aestronglyMeasurable C hbound

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Observation_XModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Observation_GraphAdd
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Observation_GraphSpace
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_source_observation
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (w : d.V)
    (g : ℝ → ℝ) (hg : MemLp g p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :
    ∃ L : StrongDual ℝ d.X, ∀ z : d.X,
      L z = ∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T z t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * g t
        ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  let J := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
  let v : d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w
  let gLp := hg.toLp g
  let A := Wiener.Resolutivity.Obstacle.c11HilbertObservation (PParabolic.FunctionSpaces.timeMeasure d.T) p gLp v
  refine ⟨A.comp J, ?_⟩
  intro z
  change A (J z) = _
  have h := Wiener.Resolutivity.Obstacle.c11HilbertObservation_apply (PParabolic.FunctionSpaces.timeMeasure d.T) p gLp v (J z)
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [hg.coeFn_toLp] with t ht
  exact congrArg (fun x : ℝ => inner ℝ (J z t) v * x) ht


end Wiener.Resolutivity.Obstacle
end
