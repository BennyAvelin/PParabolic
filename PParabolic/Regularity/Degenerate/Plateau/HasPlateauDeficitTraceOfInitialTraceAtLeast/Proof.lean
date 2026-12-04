/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.LocalEnergy.Degenerate.PlateauPersistence
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.FunctionSpaces.API.EnergyWitnessAndLateralAgreement
public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Supersolutions.API.HasComparisonInitialTraceAtLeast
import PParabolic.Supersolutions.LocalEnergy.Plateau.DeficitTrace

/-! Proof module for `PParabolic.has_plateau_deficit_trace_of_initial_trace_at_least`. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierB

theorem has_plateau_deficit_trace_of_initial_trace_at_least {n : ℕ}
    (p : PParabolic.Exponent) (R b s S : ℝ) (_hR : 0 < R) (_hb : 0 < b) (_hsS : s < S)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hv : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.euclideanBall R ×ˢ Ioo s S) v G)
    (_hnonneg : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S), 0 ≤ v y)
    (_htrace : PParabolic.HasInitialTraceAtLeast (0 : PParabolic.Space n) R b s S v) :
    PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v := by
  obtain ⟨v0, horder, htrace⟩ := _htrace
  have horder' : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), b ≤ v0 x := by
    intro r hr hrR
    simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      horder r hr hrR
  rcases htrace with hL2 | ⟨A, hA, hlimit⟩
  · have hL2' : ∀ r : ℝ, 0 < r → r < R →
        MemLp v0 2 (volume.restrict (PParabolic.euclideanBall (n := n) r)) ∧
        Tendsto (fun t => eLpNorm (fun x => v (x,t) - v0 x) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) r)))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
      intro r hr hrR
      simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
        hL2 r hr hrR
    exact _root_.PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace.of_l2_initial_trace p R b s S _hR _hb _hsS v G
      _hv _hnonneg v0 horder' hL2'
  · have hlimit' : ∀ r : ℝ, 0 < r → r < R →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r),
          Tendsto (fun t => v (x,t)) (𝓝[A ∩ Ioo s S] s) (𝓝 (v0 x)) := by
      intro r hr hrR
      simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
        hlimit r hr hrR
    exact PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace.of_ae_initial_trace
      p _hR _hb _hsS _hv _hnonneg A hA hlimit' horder'

end PParabolic.Internal.TierB
