/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.CompactSimple
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TimeComposition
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
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.compactDensityGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.compactDensityGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

/-- A continuous graph-test functional that is nonpositive on every
nonnegative smooth space-time tensor is nonpositive on every nonnegative
source graph path with compact interior time support. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_compactTime_graph_test_density (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    (a b c d : ℝ) (hac : a < c) (hdb : d < b)
    (L : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ)
    (htest : ∀ z ∈ PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues p hD, ∀ θ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∀ t, 0 ≤ θ t) → ∀ hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => θ t.val • z)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b), L (hm.toLp (fun t => θ t.val • z)) ≤ 0)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x)
    (hzero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, t.val ∉ Icc c d → v t = 0) :
    L (hv.toLp v) ≤ 0 := by
  exact PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonpos_of_compactTime_exists_approximants p a b c d hac hdb
    (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues p hD) L htest v hv
    (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_compactTime_nonnegative_smooth_simple_density p hD hn hDb a b c d v hv hpos hzero)

end MixedTestDensity
end Wiener.Resolutivity.Dirichlet
end
