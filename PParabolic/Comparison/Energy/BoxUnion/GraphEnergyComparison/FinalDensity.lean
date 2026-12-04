/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.CompactDensity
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
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.fullDensityGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.fullDensityGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

/-- A graph-test functional nonpositive on every nonnegative smooth tensor is
nonpositive on every nonnegative Lp time path in the source graph. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_test_density (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b)
    (L : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ)
    (htest : ∀ z ∈ PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues p hD, ∀ θ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∀ t, 0 ≤ θ t) → ∀ hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => θ t.val • z)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b), L (hm.toLp (fun t => θ t.val • z)) ≤ 0)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) : L (hv.toLp v) ≤ 0 := by
  let S : Set (PParabolic.MixedGraph p hD) := {z | ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
    0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z x}
  have hzero : (0 : PParabolic.MixedGraph p hD) ∈ S := by
    change ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD 0 x
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    simpa using le_of_eq hx.symm
  apply PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonpos_of_compactTime_exhaustion p a b hab S hzero L ?_ v hv hpos
  intro c d hc hd f hf hfpos hfzero
  exact PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_compactTime_graph_test_density p hD hn hDb a b c d hc hd L htest
    f hf hfpos hfzero
end MixedTestDensity
end Wiener.Resolutivity.Dirichlet
end
