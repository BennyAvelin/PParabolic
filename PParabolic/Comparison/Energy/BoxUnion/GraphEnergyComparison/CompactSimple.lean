/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.GraphDensity
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TimeDensity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

section MixedTestDensity
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.compactSimpleGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.compactSimpleGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

/-- If a nonnegative graph path has compact time support, its simple smooth
spatial approximants can be chosen with the same time support. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_compactTime_nonnegative_smooth_simple_density (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    (a b c d : ℝ) (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x)
    (hzero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, t.val ∉ Icc c d → v t = 0) :
    ∃ s : ℕ → SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD),
      (∀ k, MemLp (s k) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      (∀ k t, s k t ∈ PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues p hD) ∧
      (∀ k t, t.val ∉ Icc c d → s k t = 0) ∧
      Tendsto (fun k => eLpNorm (fun t => s k t-v t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) := by
  have hex := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_nonnegative_smooth_simple_time_density hn p hD hDb a b v hv hpos
  let fn := Classical.choose hex
  have hs := Classical.choose_spec hex
  let A : Set (PParabolic.FunctionSpaces.Evolution.Time a b) := {t | t.val ∈ Icc c d}
  have hA : MeasurableSet A := measurableSet_Icc.preimage measurable_subtype_coe
  exact PParabolic.Comparison.Internal.Resolutivity.Dirichlet.restrict_simple_approx_preserves_convergence v (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues p hD)
    (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.zero_mem_nonnegativeSmoothGraphValues p hD) fn hs.1 hs.2.1 hs.2.2 A hA hzero

end MixedTestDensity
end Wiener.Resolutivity.Dirichlet
end
