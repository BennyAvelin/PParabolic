/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.EnergyEstimate
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierEnergy
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.TerminalEnergy
import PParabolic.Analysis.LpSections
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology

private theorem c28_physical_background_integral {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) g.T =
      ‖b.coefficient‖ ^ p.val := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral
  change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ).T
    (fun y => ‖(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ).aExtension y‖ ^ p.val) = _
  rw [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_terminal_slice, PParabolic.Analysis.Internal.lp_norm_rpow_integral p b.coefficient]
  change (∫ y, ‖b.field y‖ ^ p.val ∂g.μ) =
    ∫ y, ‖b.coefficient y‖ ^ p.val ∂g.μ
  apply integral_congr_ae
  filter_upwards [b.memLp.coeFn_toLp] with y hy
  exact congrArg (fun x : PParabolic.HilbertVec n => ‖x‖ ^ p.val) hy.symm

private theorem c28PhysicalScalarBound {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (C lhs : ℝ)
    (h : lhs ≤ C * (if p.val ≤ 2 then
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) g.T +
      (δ.val : ℝ) ^ p.val * (volume g.Q).toReal +
      g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
    else g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) :
    lhs ≤ C * (if p.val ≤ 2 then ‖b.coefficient‖ ^ p.val +
      (δ.val : ℝ) ^ p.val * (volume g.Q).toReal +
      g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
    else g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) := by
  rw [c28_physical_background_integral] at h
  exact h

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_energy (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
      (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
      (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)),
      (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ z t‖ ^ (2 : ℕ)) +
        ‖z.maps.G z.lim.u‖ ^ p.val ≤
      C * (if p.val ≤ 2 then ‖b.coefficient‖ ^ p.val +
        (δ.val : ℝ) ^ p.val * (volume g.Q).toReal +
        g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
      else g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) := by
  let C : ℝ := Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_carrier_energy p)
  have hC := Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_carrier_energy p)
  refine ⟨C, hC.1, ?_⟩
  intro n g data b δ z
  exact Wiener.Resolutivity.Obstacle.c28PhysicalScalarBound g data b δ C _ (hC.2 (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) z)

end Wiener.Resolutivity.Obstacle
end
