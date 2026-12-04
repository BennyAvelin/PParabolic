/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltyRepresentativeUniqueness
public import PParabolic.Regularity.Singular.Necessity.ExcessComparison
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.AuxiliaryFixedWidthResidual
public import PParabolic.Comparison.DifferenceEnergy.SourcePairing
public import PParabolic.Comparison.DifferenceEnergy.SourceL2Averages
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundHighExponentParabolic
public import PParabolic.Equation.Weak.AveragedResidual.LimitAssembly
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundSubcriticalMoment
public import PParabolic.Obstacle.LocalEnergy.Weak.AveragedResidual.BoundedSourceResidual
public import PParabolic.Obstacle.Penalty.Necessity.CompactPotentialPenaltyIdentification
public import PParabolic.Obstacle.Penalty.NecessityUniformSourceEnergy
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.AuxiliarySmoothing
public import PParabolic.Dirichlet.Comparison.OpenSetComparison
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Equation.Weak.SignedTruncationSource
public import PParabolic.Regularity.Degenerate.ForcedFlux.CapDistribution
public import PParabolic.Regularity.Degenerate.ForcedFlux.LowDistribution
public import PParabolic.Regularity.Degenerate.ReplacementFlux.SpatialCutoff
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Filter Wiener
open scoped Topology
namespace Wiener.Necessity

/-- Removing the terminal-source time enlargement from the smoothing factor. -/
theorem _root_.PParabolic.Obstacle.Internal.Necessity.removal_smoothing_time_eta_limit (n : ℕ) (p C m t t₀ : ℝ) (ht : t₀ < t) :
    Tendsto (fun η : ℝ => C*m^(p/((n:ℝ)*(p-2)+p))*
      (t-(t₀+η))^(-(n:ℝ)/((n:ℝ)*(p-2)+p))) (𝓝[>] (0:ℝ))
      (𝓝 (C*m^(p/((n:ℝ)*(p-2)+p))*
        (t-t₀)^(-(n:ℝ)/((n:ℝ)*(p-2)+p)))) := by
  have hf : ContinuousAt (fun η : ℝ => t-(t₀+η)) 0 :=
    continuousAt_const.sub (continuousAt_const.add continuousAt_id)
  have hz : (fun η : ℝ => t-(t₀+η)) 0 ≠ 0 := by simp; linarith
  have hr := hf.rpow_const (p := -(n:ℝ)/((n:ℝ)*(p-2)+p)) (Or.inl hz)
  have hc : ContinuousAt (fun _ : ℝ => C*m^(p/((n:ℝ)*(p-2)+p))) 0 := continuousAt_const
  have htend : Tendsto (fun η : ℝ => C*m^(p/((n:ℝ)*(p-2)+p))*
      (t-(t₀+η))^(-(n:ℝ)/((n:ℝ)*(p-2)+p))) (𝓝 (0:ℝ))
      (𝓝 (C*m^(p/((n:ℝ)*(p-2)+p))*
        (t-(t₀+0))^(-(n:ℝ)/((n:ℝ)*(p-2)+p)))) := (hc.mul hr).tendsto
  simpa only [add_zero] using
    (htend.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
end Wiener.Necessity
end
