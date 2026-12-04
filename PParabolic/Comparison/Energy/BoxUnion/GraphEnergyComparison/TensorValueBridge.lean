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

/-- The graph value of a scaled test is the corresponding tensor value. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_tensor_graph_value {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.MixedGraph p hD)
    (φ : PParabolic.Space n → ℝ)
    (hz : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ)
    (θ : ℝ → ℝ) (t : ℝ) :
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (θ t • z) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => φ x * θ t := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (θ t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z), hz] with x hx hz'
  rw [hx, Pi.smul_apply, smul_eq_mul, hz', mul_comm]
end Wiener.Resolutivity.Dirichlet
end
