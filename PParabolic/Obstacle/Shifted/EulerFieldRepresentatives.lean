/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerDualBudget
public import PParabolic.Existence.Rothe.EulerFieldRepresentatives
import PParabolic.Obstacle.Shifted.EulerSourceDualNorms
import PParabolic.Obstacle.Shifted.EulerTimeTransport
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerFieldGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerFieldGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d

/-- The integral estimates give source-time dual Lp representatives. -/
private theorem eulerDualRepresentatives {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (B D : ℝ)
    (hb : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B)
    (hd : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ D) :
    (∃ hf : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hf.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))‖ ≤
        B ^ (1 / p.conjugate)) ∧
    (∃ hf : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hf.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u)‖ ≤ D ^ (1 / p.conjugate)) := by
  exact ⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourcePAtBarXStarBound d epsilon he N hN u B hb,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceDStepXStarBound d N hN u D hd⟩

/-- The product-integral flux estimate yields its Lp norm estimate. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerFluxRepresentative {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (B : ℝ)
    (hf : MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1))
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hB : (∫ y, ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ B) :
    ‖hf.toLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1))‖ ≤
      B ^ (1 / p.conjugate) := by
  let dE : PParabolic.RotheData n p := ↑d
  let flux := fun y => PParabolic.RotheData.fullF dE y
    (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE
      (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt dE N hN u y.2) y.1)
  have hr : (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] flux := by
    filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.fullF_toEvolutionData_ae d] with y hy
    dsimp only [flux]
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_eq_eulerGradientMap,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt_eq_eulerBarPathExt]
    exact (hy _).symm
  have hg : MemLp flux p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (memLp_congr_ae hr).mp hf
  have hgB : (∫ y, ‖flux y‖ ^ p.conjugate ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ B := by
    have hi := integral_congr_ae (hr.mono fun _ hy =>
      congrArg (fun z : PParabolic.HilbertVec n => ‖z‖ ^ p.conjugate) hy)
    exact hi.symm.le.trans hB
  have hn := congrArg (fun f : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => ‖f‖)
    (hf.toLp_congr hg hr)
  exact hn.le.trans (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxRepresentative dE N hN u B hg hgB)

end Wiener.Resolutivity.Obstacle
end
