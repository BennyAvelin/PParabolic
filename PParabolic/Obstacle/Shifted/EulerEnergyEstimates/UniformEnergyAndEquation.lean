/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualDifferenceLinearity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxDual
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Reaction
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ReactionCore
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.DualDecomposition
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.PairInjective
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxPairing
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.QPairing
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxUniform
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.EnergyCaseEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.EnergyControl
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.UniformDualBound
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.DivergencePairing
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2WrapperHolder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2WrapperDualFact {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2WrapperDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2WrapperDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2WrapperCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2WrapperXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2WrapperXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2WrapperTimeFinite (T : ℝ) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2WrapperSpatialFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2WrapperProductFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    : let h : PParabolic.Space n × ℝ → ℝ := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d);
      let F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
        Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2;
      let sourceDivPairing :
          Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → d.X → Prop :=
        fun flux v =>
          (∫ t, -(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux t (v.val t))
            ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
            -∫ y, inner ℝ (flux y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y)
              ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d;
      ∃ C : ℝ, 0 ≤ C ∧
      (∃ Cdiv : ℝ, 0 ≤ Cdiv ∧
        ∀ flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux‖ ≤ Cdiv * ‖flux‖) ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 →
        ∀ u : d.X, ∀ du : d.XStar,
          ∀ U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T,
          U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 →
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u :
            ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
            (fun t => if ht : t ∈ Set.Ioo (0 : ℝ) d.T then
              U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0) →
          PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du →
          (∀ v : d.X,
            (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
              ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
                (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
              ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
                ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
              ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
          ∃ mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          ∃ reaction : d.XStar,
            ((mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
              fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
                (F u y - d.psiExtension y)) ∧
            (∀ v : d.X,
              (∫ t, reaction.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
                ∫ y, mu y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
            ‖mu‖ ≤ ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ ∧
            ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y =>
                PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y)) ∧
            du = (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) : d.XStar) +
              reaction - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u) ∧
            ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u‖ ≤ C ∧
            ‖mu‖ ≤ C ∧
            ‖reaction‖ ≤ C ∧
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)‖ ≤ C ∧
            ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u)‖ ≤ C ∧
            ‖du‖ ≤ C ∧
            ∀ v : d.X, sourceDivPairing (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u) v := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_base d

end Wiener.Resolutivity.Obstacle
end
