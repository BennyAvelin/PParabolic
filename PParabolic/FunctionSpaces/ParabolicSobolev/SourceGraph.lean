/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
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

/-- The time-space inclusion is injective, acts by the spatial value map a.e.,
and transports every Lᵖ representative into the Hilbert-valued Lᵖ space. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_spec {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (T : ℝ) :
    Function.Injective (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T) ∧
    (∀ u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T,
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
        fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) ∧
    (∀ u : ℝ → PParabolic.MixedGraph p hD,
      MemLp u p.q (PParabolic.FunctionSpaces.timeMeasure T) →
      MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) p.q (PParabolic.FunctionSpaces.timeMeasure T)) := by
  exact ⟨PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_injective p hD T,
    PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD T, PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_memLp p hD T⟩

end Wiener
end
