/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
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

/-- Apply the actual spatial value injection to time-a.e. representatives. -/
def _root_.PParabolic.FunctionSpaces.Internal.sourceTimeInclusion {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (T : ℝ) : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T →L[ℝ] PParabolic.FunctionSpaces.Internal.sourceTimeH (D := D) p T :=
  (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).compLpL p.q (PParabolic.FunctionSpaces.timeMeasure T)

private theorem compLpL_injective_of_injective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (μ : Measure ℝ) (L : E →L[ℝ] F)
    (hL : Function.Injective L) : Function.Injective (L.compLpL q μ) := by
  intro u v huv
  apply Lp.ext
  have hclasses : ((L.compLpL q μ u : Lp F q μ) : ℝ → F) =ᵐ[μ]
      (L.compLpL q μ v : ℝ → F) := huv ▸ Filter.EventuallyEq.rfl
  filter_upwards [L.coeFn_compLpL u, L.coeFn_compLpL v, hclasses] with t hu hv he
  apply hL
  exact hu.symm.trans (he.trans hv)

/-- The induced time inclusion is injective on Lp equivalence classes. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_injective {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (T : ℝ) : Function.Injective (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T) := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  exact Wiener.compLpL_injective_of_injective p.q (PParabolic.FunctionSpaces.timeMeasure T)
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD)

end Wiener
end
