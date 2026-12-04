/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.GraphDensity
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

/-- The gradient carried by a smooth graph test is its classical gradient. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_smooth_graph_gradient {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.MixedGraph p hD)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hz : z.val.fst.val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc) :
    (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      PParabolic.FunctionSpaces.smoothSpatialGradient φ := by
  rw [hz]
  simpa only [PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_snd] using
    (MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφ hc))
end Wiener.Resolutivity.Dirichlet
end
