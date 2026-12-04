/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.Output
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ReactionDualConstruction
import PParabolic.Obstacle.Shifted.MixedGraphTruncation
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import PParabolic.Analysis.LpDuality.Representation
import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Time-dependent estimates for the obstacle equation. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9GraphNormedAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9GraphNormedSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9DualNormedAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9DualNormedSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance


private theorem c9_abstract_dual_sub {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α)
    (f g h : α → StrongDual ℝ E) (v : α → E)
    (hf : f =ᵐ[μ] g - h) :
    (fun t => f t (v t)) =ᵐ[μ] (fun t => g t (v t) - h t (v t)) := by
  filter_upwards [hf] with t ht
  rw [ht]
  rfl

private theorem c9_timeDual_test_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (G : d.XStar) (w : d.X) :
    Integrable (fun t => G.1 t (w.1 t)) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _ : NormedAddCommGroup d.V := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9GraphNormedAdd p hD
  let _ : NormedSpace ℝ d.V := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9GraphNormedSpace p hD
  let _ : CompleteSpace d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD
  let _ : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  exact (PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
    (PParabolic.FunctionSpaces.timeMeasure d.T)
    p.q p.dual.q w G).1

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_dualTime_subtract {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G du : d.XStar) (w : d.X) :
    (∫ s, (G-du).1 s (w.1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (∫ s, G.1 s (w.1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
      (∫ s, du.1 s (w.1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  have hiG : Integrable (fun s => G.1 s (w.1 s)) (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    Wiener.Resolutivity.Obstacle.c9_timeDual_test_integrable d G w
  have hiD : Integrable (fun s => du.1 s (w.1 s)) (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    Wiener.Resolutivity.Obstacle.c9_timeDual_test_integrable d du w
  have hpoint : (fun s => (G-du).1 s (w.1 s)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun s => G.1 s (w.1 s) - du.1 s (w.1 s)) := by
    let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
    let _ : NormedAddCommGroup d.V := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9GraphNormedAdd p hD
    let _ : NormedSpace ℝ d.V := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9GraphNormedSpace p hD
    exact @Wiener.Resolutivity.Obstacle.c9_abstract_dual_sub ℝ d.V _ _ _ (PParabolic.FunctionSpaces.timeMeasure d.T)
      (G-du).1 G.1 du.1 w.1 (Lp.coeFn_sub G du)
  calc
    _ = ∫ s, (G.1 s (w.1 s) - du.1 s (w.1 s)) ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
      integral_congr_ae hpoint
    _ = _ := integral_sub hiG hiD

end Wiener.Resolutivity.Obstacle
end
