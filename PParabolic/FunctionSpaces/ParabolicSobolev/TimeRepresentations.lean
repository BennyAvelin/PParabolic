/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Analysis.BidualTransfer
import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener

/-! Source mixed Sobolev and Hilbert time spaces. -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener

/-- The time inclusion applies the source spatial injection almost everywhere. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (T : ℝ) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  exact (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).coeFn_compLpL u

/-- The spatial injection sends time Lp representatives to time Lp representatives. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_memLp {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (T : ℝ) (u : ℝ → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.timeMeasure T)) :
    MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) p.q (PParabolic.FunctionSpaces.timeMeasure T) := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  exact (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).comp_memLp' hu

end Wiener
end
