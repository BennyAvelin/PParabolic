/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PairingLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PhysicalTestPairing
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceFluxConvergence
import PParabolic.Equation.Weak.Basic.Integrability
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set Wiener Evolution
open scoped ENNReal Topology
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_flux_test_tendsto {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδ : Tendsto (fun k => (δs k).val) atTop (𝓝 0))
    (hG : Tendsto (fun k => (R.solution g data (aseq.fields k) (δs k)).maps.G
      (R.solution g data (aseq.fields k) (δs k)).lim.u) atTop
      (𝓝 ((F.limit g data a).G (F.limit g data a).u)))
    (φ : PParabolic.Analysis.smoothTestSubmodule g.Q) :
    Tendsto (fun k => ∫ y,
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y
        ((R.solution g data (aseq.fields k) (δs k)).maps.G
          (R.solution g data (aseq.fields k) (δs k)).lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) ∂g.μ) atTop
      (𝓝 (∫ y, inner ℝ (PParabolic.Obstacle.Internal.shiftedFluxLp p a
        ((F.limit g data a).G (F.limit g data a).u) y)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) ∂g.μ)) := by
  let _ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_measure_finite g
  let z := fun k => R.solution g data (aseq.fields k) (δs k)
  let Ga := fun k => (z k).maps.G (z k).lim.u
  let w := F.limit g data a
  let Z : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q g.μ := fun k =>
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (aseq.fields k) (δs k)) (Ga k)).toLp
      (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (Ga k y))
  have hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_flux_sequence_convergence p g data a aseq Ga (w.G w.u) hG δs hδ
  have hFlux := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_flux_test_pair_tendsto p Z (PParabolic.Obstacle.Internal.shiftedFluxLp p a (w.G w.u))
    hf.2.2.2.2 (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q g.μ)
  have he : (fun k => ∫ y,
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (Ga k y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) ∂g.μ) =
      (fun k => ∫ y, inner ℝ (Z k y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) ∂g.μ) := by
    apply funext
    intro k
    apply integral_congr_ae
    filter_upwards [(hf.1 k).1] with y hy
    exact congrArg (fun v : PParabolic.HilbertVec n => inner ℝ v
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)) hy.symm
  exact Eq.mpr (congrArg (fun f : ℕ → ℝ => Tendsto f atTop
    (𝓝 (∫ y, inner ℝ (PParabolic.Obstacle.Internal.shiftedFluxLp p a (w.G w.u) y)
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) ∂g.μ))) he) hFlux

end Wiener.Resolutivity.Obstacle
end
