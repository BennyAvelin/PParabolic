/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxAndDualIntegrability
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2EquationXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2EquationXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2EquationXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2EquationXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

/-- Transport the Euler identity for one test function to the product maps,
retaining the source integral-of-a-sum form. -/
private theorem cDataC10_step2_equation_transport {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (h : PParabolic.Space n × ℝ → ℝ)
    (epsilon : ℝ) (u : d.X) (du : d.XStar) (v : d.X)
    (Ffun Vfun : d.X → PParabolic.Space n × ℝ → ℝ)
    (Gfun : d.X → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hFMem : ∀ w : d.X, MemLp (Ffun w) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hBetaMem : MemLp
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (Ffun u y - d.psiExtension y))
      ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hFluxAE :
      (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun u y)) (Gfun v y)) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y)))
    (hPenaltyAE :
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vfun u y - d.psiExtension y) * Vfun v y) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (Ffun u y - d.psiExtension y) * Ffun v y))
    (hQAE :
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * Ffun v y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => d.q y * Vfun v y))
    (hEquation :
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (Ffun u y - d.psiExtension y) * Ffun v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * Ffun v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun u y))
          (Gfun v y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vfun u y - d.psiExtension y) * Vfun v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * Vfun v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hFluxIntSource := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_flux_integrable d u v
  have hFluxIntTarget :
      Integrable (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun u y))
        (Gfun v y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hFluxIntSource.congr hFluxAE.symm
  have hPenaltyIntSource := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_penalty_integrable d h Ffun epsilon u hFMem hBetaMem v
  have hPenaltyIntTarget :
      Integrable (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vfun u y - d.psiExtension y) * Vfun v y)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hPenaltyIntSource.congr hPenaltyAE.symm
  have hAdd :
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun u y)) (Gfun v y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vfun u y - d.psiExtension y) * Vfun v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun u y)) (Gfun v y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vfun u y - d.psiExtension y) * Vfun v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := integral_add hFluxIntTarget hPenaltyIntTarget
  have hFluxIntegral :
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun u y))
        (Gfun v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := integral_congr_ae hFluxAE
  have hPenaltyIntegral :
      (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vfun u y - d.psiExtension y) * Vfun v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (Ffun u y - d.psiExtension y) * Ffun v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := integral_congr_ae hPenaltyAE
  have hQIntegral :
      (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * Ffun v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * Vfun v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := integral_congr_ae hQAE
  have hSeparatedIntegral :
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun u y))
        (Gfun v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vfun u y - d.psiExtension y) * Vfun v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      (∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (Ffun u y - d.psiExtension y) * Ffun v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    exact congrArg₂ (fun x y : ℝ => x + y) hFluxIntegral hPenaltyIntegral
  have hAtTime :
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ((∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun u y))
            (Gfun v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
          ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vfun u y - d.psiExtension y) * Vfun v y
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ((∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
          ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (Ffun u y - d.psiExtension y) * Ffun v y
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    congrArg (fun z : ℝ => (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + z)
      hSeparatedIntegral
  calc
    _ = (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ((∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun u y))
            (Gfun v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
          ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vfun u y - d.psiExtension y) * Vfun v y
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := congrArg
              (fun z : ℝ => (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + z) hAdd
    _ = (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (Ffun u y - d.psiExtension y) * Ffun v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
          exact hAtTime.trans (add_assoc _ _ _).symm
    _ = ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * Ffun v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hEquation
    _ = ∫ y, d.q y * Vfun v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hQIntegral

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_equation_family_transport {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (h : PParabolic.Space n × ℝ → ℝ)
    (epsilon : ℝ) (u : d.X) (du : d.XStar)
    (Ffun Vfun : d.X → PParabolic.Space n × ℝ → ℝ)
    (Gfun : d.X → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hFMem : ∀ w : d.X, MemLp (Ffun w) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hBetaMem : MemLp
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (Ffun u y - d.psiExtension y))
      ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hFluxAE : ∀ v : d.X,
      (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun u y))
        (Gfun v y)) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y)))
    (hPenaltyAE : ∀ v : d.X,
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vfun u y - d.psiExtension y) * Vfun v y) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (Ffun u y - d.psiExtension y) * Ffun v y))
    (hQAE : ∀ v : d.X,
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * Ffun v y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => d.q y * Vfun v y))
    (hEquation : ∀ v : d.X,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (Ffun u y - d.psiExtension y) * Ffun v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * Ffun v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    ∀ v : d.X,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun u y))
          (Gfun v y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vfun u y - d.psiExtension y) * Vfun v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * Vfun v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  intro v
  exact Wiener.Resolutivity.Obstacle.cDataC10_step2_equation_transport d h epsilon u du v Ffun Vfun Gfun
    hFMem hBetaMem (hFluxAE v) (hPenaltyAE v) (hQAE v) (hEquation v)

end Wiener.Resolutivity.Obstacle
end
