/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TensorGradient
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

/-- Scaling a smooth graph test scales its genuine spatial gradient. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_smooth_graph_scaled_gradient {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.MixedGraph p hD)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hz : z.val.fst.val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc) (r : ℝ) :
    (((r • z).val.fst.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
      PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => r • PParabolic.FunctionSpaces.smoothSpatialGradient φ x := by
  change ((r • z.val.fst.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
  filter_upwards [Lp.coeFn_smul r z.val.fst.val.snd,
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_smooth_graph_gradient p hD z φ hφ hc hz] with x hx hz'
  rw [hx, Pi.smul_apply, hz']
end Wiener.Resolutivity.Dirichlet
end
