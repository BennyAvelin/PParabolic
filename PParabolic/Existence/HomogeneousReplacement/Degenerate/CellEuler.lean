/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.AveragedEuler
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellGradient
public import PParabolic.Equation.Evolution.CellReaction
public import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! An implicit Euler step on the Dirichlet space over a normalized time cell.
The shift remains a rough space-time Lp field, and previous data is arbitrary L2.
No minimizer or shifted estimate is assumed. -/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace Wiener.Replacement

/-- Literal normalized time-cell measure. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Replacement.normalizedCellMeasure {b T : ℝ}
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (_hst : s.val < t.val) : Measure (PParabolic.FunctionSpaces.Evolution.Time b T) :=
  (ENNReal.ofReal (t.val - s.val))⁻¹ • PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t

/-- Every positive cell has total normalized time mass one. -/
private theorem normalizedCellMeasure_univ {b T : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hst : s.val < t.val) : PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst univ = 1 := by
  rw [PParabolic.Existence.Internal.Replacement.normalizedCellMeasure, Measure.smul_apply, smul_eq_mul,
    PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, Measure.restrict_apply_univ,
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_timeSlice]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hst))
    ENNReal.ofReal_ne_top

instance _root_.PParabolic.Existence.Internal.Replacement.normalizedCellMeasure_isProbabilityMeasure {b T : ℝ}
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val) :
    IsProbabilityMeasure (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) :=
  ⟨Wiener.Replacement.normalizedCellMeasure_univ s t hst⟩

section ProbabilityCell

variable {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
  {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
  {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)

/-- Actual averaged shifted V-star operator. The test map is the actual weak
gradient on the normalized space-time cell. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Replacement.cellFlux
    (a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν))
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :=
  (PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (PParabolic.Existence.Internal.Replacement.cellGradient ν z)).comp (PParabolic.Existence.Internal.Replacement.cellGradient ν).toContinuousLinearMap

/-- The continuous dual has precisely the source unaveraged-shift integrand. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.cellFlux_apply
    (a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν))
    (z v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Existence.Internal.Replacement.cellFlux ν hn p ho hb a z v =
      ∫ xt, inner ℝ (PParabolic.Equation.pFlux p (a xt + z.gradientLp xt.1) - PParabolic.Equation.pFlux p (a xt))
        (v.gradientLp xt.1) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ν := by
  change PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a (PParabolic.Existence.Internal.Replacement.cellGradient ν z) (PParabolic.Existence.Internal.Replacement.cellGradient ν v) = _
  rw [PParabolic.Existence.Internal.Replacement.lpShiftedFlux_apply]
  apply integral_congr_ae
  filter_upwards [PParabolic.Existence.Internal.Replacement.cellGradient_ae ν z, PParabolic.Existence.Internal.Replacement.cellGradient_ae ν v] with xt hz hv
  rw [hz, hv]
  rfl

variable (hp : 2 < p.val)

/-- The literal cell objective. The scalar load is positive here, so the Euler
forcing is negative. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Replacement.cellStepFunctional (h : ℝ) (q f : PParabolic.FunctionSpaces.ValueLp D)
    (a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν))
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : ℝ :=
  PParabolic.Existence.Internal.Replacement.averagedStepFunctional p (PParabolic.Existence.Internal.Replacement.cellGradient ν)
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) h q f a z

/-- The concrete normalized-cell step: actual zero-trace Sobolev minimizer,
arbitrary L2 previous datum, and every test in the actual source V. -/
private theorem exists_cellEuler_step {h : ℝ} (hh : 0 < h) (q f : PParabolic.FunctionSpaces.ValueLp D)
    (a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν)) :
    ∃ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp h q f a z ≤
          PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp h q f a w) ∧
      ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) - q)
          ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) +
          (∫ xt, inner ℝ (PParabolic.Equation.pFlux p (a xt + z.gradientLp xt.1) - PParabolic.Equation.pFlux p (a xt))
            (v.gradientLp xt.1) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ν) =
        -inner ℝ f ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) := by
  obtain ⟨z, hz, heq⟩ := PParabolic.Existence.Internal.Replacement.exists_averagedEuler_step p hp (PParabolic.Existence.Internal.Replacement.cellGradient ν)
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))
    hh q f a
  refine ⟨z, hz, fun v => ?_⟩
  rw [← PParabolic.Existence.Internal.Replacement.cellFlux_apply ν hn p ho hb a z v]
  exact heq v

end ProbabilityCell

/-- An Euler step on a time cell with normalized measure and cell length `h`.
The nonlinear shift is applied before averaging. -/
private theorem exists_timeCellEuler_step {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
    (q f : PParabolic.FunctionSpaces.ValueLp D)
    (a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst))) :
    ∃ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp (t.val - s.val) q f a z ≤
          PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp (t.val - s.val) q f a w) ∧
      ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        (t.val - s.val)⁻¹ *
          inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) - q)
            ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) +
          PParabolic.Existence.Internal.Replacement.cellFlux (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb a z v =
        -inner ℝ f ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) := by
  obtain ⟨z, hz, heq⟩ := exists_cellEuler_step (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
    (sub_pos.mpr hst) q f a
  refine ⟨z, hz, fun v => ?_⟩
  rw [PParabolic.Existence.Internal.Replacement.cellFlux_apply]
  exact heq v

end Wiener.Replacement
